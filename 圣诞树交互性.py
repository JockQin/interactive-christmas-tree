#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
交互式圣诞树（tkinter + 摄像头手势识别）

两种控制方式，可以同时用，也可以只用鼠标键盘：

【鼠标 / 键盘】
    左键点击树身   ：挂上一颗装饰彩球（点在树外则只放一小簇星光）
    右键点击彩球   ：摘下该彩球
    鼠标移动       ：靠近鼠标的彩灯变亮变大，雪花被轻轻推散
    空格           ：切换彩灯"闪烁 / 呼吸"
    C              ：清空所有装饰球
    ↑ / ↓（+ / -） ：加快 / 减慢动画速度
    R              ：把树的大小复位
    G              ：开 / 关摄像头手势模式
    Esc 或 Q       ：退出

【手势（需要摄像头）】
    挥手（张开手掌左右摆动） ：切换彩灯闪烁
    拇指与食指捏合 / 张开    ：缩小 / 放大整棵树
    食指单独指向树身         ：在指的位置挂一颗彩球

依赖：Python 3.9 ~ 3.12
    标准库 tkinter（Windows 官方安装包自带）
    pip install opencv-python mediapipe

没有摄像头、没有装 OpenCV / MediaPipe 时，程序会自动退化成鼠标键盘模式，
不会报错退出。

运行：python christmas_tree.py            （带手势）
     python christmas_tree.py --no-camera（只要鼠标键盘）
     python christmas_tree.py --camera-index 1（有多路摄像头时换一个）
"""

import argparse
import math
import queue
import random
import sys
import threading
import time

try:                                   # 缺 tkinter 时给出友好提示，而不是一段报错堆栈
    import tkinter as tk
    from tkinter import font as tkfont
except ImportError:
    print("当前 Python 缺少 tkinter，请安装官方 Python（Windows 安装包默认自带），"
          "或在 Linux 上执行：sudo apt install python3-tk")
    sys.exit(1)

# ---------------------------------------------------------------- 基础参数
WIDTH, HEIGHT = 900, 760           # 主窗口尺寸
CX = WIDTH // 2                    # 树的水平中线

TREE_TOP = 180                     # 树尖 y 坐标
TREE_BOTTOM = 660                  # 树底 y 坐标（彩灯分布 / 挂球判定的下限）
MAX_HALF = 226                     # 最底层树枝的半宽
TRUNK_TOP, TRUNK_BOTTOM = 596, 726
GROUND_Y = 706                     # 雪地地平线

STAR_POS = (CX, TREE_TOP - 40)     # 树顶星星的位置

MIN_SCALE, MAX_SCALE = 0.62, 1.12  # 树被缩放的上下限（手势控制）

SKY_TOP = "#05070f"                # 夜空渐变（上）
SKY_BOTTOM = "#111f38"             # 夜空渐变（下）
SNOW_COLOR = "#dbe6f5"             # 雪地

# 四层树枝由浅到深，做出层次感
LAYER_COLORS = ["#1f8a55", "#1a7a4a", "#156b40", "#115c36"]

# 彩灯与装饰球共用的配色
BULB_COLORS = [
    "#ff4d6d", "#ffd166", "#4cc9f0", "#a0e548",
    "#ff9f1c", "#c77dff", "#f72585", "#00f5d4",
]

HINT_MOUSE = "左键挂球　右键摘球　空格 闪烁　C 清空　↑↓ 调速　R 复位　G 手势　Esc 退出"
HINT_GESTURE = "手势：挥手 = 切换彩灯　捏合 / 张开 = 缩放整棵树　食指指向 = 挂彩球（识别结果见摄像头小窗）"
TITLE_TEXT = "Merry Christmas"

CAMERA_WIDTH, CAMERA_HEIGHT = 640, 480


# ---------------------------------------------------------------- 颜色工具
def blend(color_a, color_b, t):
    """把颜色 a 向颜色 b 混合 t（0~1），返回 #rrggbb 字符串。

    tkinter 的 Canvas 不支持透明度，所以这里用"和背景色混合"的方式
    模拟出半透明的光晕效果。
    """
    t = 0.0 if t < 0 else (1.0 if t > 1 else t)
    ar, ag, ab = int(color_a[1:3], 16), int(color_a[3:5], 16), int(color_a[5:7], 16)
    br, bg, bb = int(color_b[1:3], 16), int(color_b[3:5], 16), int(color_b[5:7], 16)
    r = int(ar + (br - ar) * t)
    g = int(ag + (bg - ag) * t)
    b = int(ab + (bb - ab) * t)
    return "#%02x%02x%02x" % (r, g, b)


def clamp(value, low, high):
    """把数值限制在 [low, high] 区间内。"""
    return low if value < low else (high if value > high else value)


def pick_font_family(root):
    """挑一个系统中存在的、能显示中文的字体，避免中文变成方块。"""
    try:
        available = set(tkfont.families(root))
    except tk.TclError:
        return "TkDefaultFont"
    for name in (
        "Microsoft YaHei UI", "Microsoft YaHei", "PingFang SC",
        "Hiragino Sans GB", "Noto Sans CJK SC", "Source Han Sans SC",
        "WenQuanYi Micro Hei", "SimHei",
    ):
        if name in available:
            return name
    return "TkDefaultFont"


# ================================================================ 手势识别
class GestureWorker(threading.Thread):
    """后台线程：用 OpenCV 读摄像头、用 MediaPipe 识别手部关键点。

    设计要点：
      1. 本线程只和主线程通过 queue + 锁交换数据，绝不去碰 tkinter 控件，
         否则 Tk 在非主线程被调用会直接崩溃；
      2. 摄像头打不开、缺依赖、读帧失败等异常都会被捕获并通过事件队列上报，
         主界面只是把"手势"标记成关闭，不会退出；
      3. 检测不到手时只把状态标成"未检测到手"，其余逻辑全部照常运行。
    """

    WINDOW_TITLE = "Gesture Camera - 手势识别"
    EN_LABEL = {
        "张开": "OPEN", "捏合": "PINCH", "指向": "POINT",
        "握拳": "FIST", "手": "HAND", "未检测到手": "NO HAND",
    }

    def __init__(self, events, shared, lock, camera_index=0):
        super().__init__(daemon=True, name="GestureWorker")
        self.events = events          # 向主线程发离散事件（挥手 / 指向 / 错误）
        self.shared = shared          # 和主线程共享的连续状态
        self.lock = lock
        self.camera_index = camera_index

        self._stop_event = threading.Event()
        self._preview = True          # 摄像头小窗是否还能正常显示
        self._prev_wrist_x = None     # 上一帧手腕 x（用于挥手检测）
        self._wave_dir = 0            # 当前横向移动方向
        self._wave_flips = []         # 最近几次反向的时刻
        self._last_point_time = 0.0
        self._miss_count = 0

    # ------------------------------------------------------------ 生命周期
    def stop(self):
        self._stop_event.set()

    # ------------------------------------------------------------ 主循环
    def run(self):
        try:
            import cv2
        except ImportError:
            self._fail("没有安装 OpenCV，手势模式已跳过（pip install opencv-python）")
            return
        try:
            import mediapipe as mp
        except ImportError:
            self._fail("没有安装 MediaPipe，手势模式已跳过（pip install mediapipe）")
            return

        try:
            hands_mod = mp.solutions.hands
            drawing = mp.solutions.drawing_utils
        except AttributeError:
            self._fail("当前 MediaPipe 版本不含 solutions 接口，请安装 mediapipe==0.10.14")
            return

        cap = self._open_camera(cv2)
        if cap is None:
            self._fail("打不开摄像头：检查是否被其他程序占用，并确认系统已允许 Python 使用摄像头")
            return

        try:
            with hands_mod.Hands(
                model_complexity=0,
                max_num_hands=1,
                min_detection_confidence=0.6,
                min_tracking_confidence=0.5,
            ) as hands:
                self._publish_hand(False, "", None, None)
                self._loop_capture(cv2, drawing, hands, cap)
        except Exception as exc:                      # 兜底：任何异常都不能让主界面崩掉
            self._fail("手势识别异常退出：%s" % exc)
        finally:
            try:
                cap.release()
                cv2.destroyAllWindows()
            except Exception:
                pass

    def _loop_capture(self, cv2, drawing, hands, cap):
        """一帧一帧地读图、识别、画预览。"""
        while not self._stop_event.is_set():
            ok, frame = cap.read()
            if not ok:
                self._miss_count += 1
                if self._miss_count > 45:
                    self._fail("摄像头读不到画面，请检查摄像头是否被占用")
                    return
                time.sleep(0.02)
                continue
            self._miss_count = 0

            frame = cv2.flip(frame, 1)                # 左右镜像，自己看自己更自然
            if frame.shape[1] != CAMERA_WIDTH or frame.shape[0] != CAMERA_HEIGHT:
                frame = cv2.resize(frame, (CAMERA_WIDTH, CAMERA_HEIGHT))

            rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
            rgb.flags.writeable = False
            result = hands.process(rgb)

            label, info = self._analyze(result)
            self._detect_wave(label, info)
            self._pub_point(label, info)
            self._publish_hand(info["hand"], label, info["scale"], info["point"])
            self._draw_overlay(cv2, drawing, frame, result, label, info)

            if self._preview and not self._show_preview(cv2, frame):
                self.events.put(("stop",))
                return

    def _open_camera(self, cv2):
        """依次尝试几种后端 / 设备号，找到能出图的摄像头。"""
        for index in (self.camera_index, 0, 1):
            for backend in (getattr(cv2, "CAP_DSHOW", 0), getattr(cv2, "CAP_ANY", 0)):
                cap = cv2.VideoCapture(index, backend)
                if not cap.isOpened():
                    cap.release()
                    continue
                cap.set(cv2.CAP_PROP_FRAME_WIDTH, CAMERA_WIDTH)
                cap.set(cv2.CAP_PROP_FRAME_HEIGHT, CAMERA_HEIGHT)
                cap.set(cv2.CAP_PROP_BUFFERSIZE, 1)
                ok, _ = cap.read()
                if ok:
                    return cap
                cap.release()
        return None

    def _show_preview(self, cv2, frame):
        """显示摄像头小窗；用户按 q / Esc 或点关闭时返回 False。"""
        try:
            cv2.imshow(self.WINDOW_TITLE, frame)
            key = cv2.waitKey(1) & 0xFF
            if key in (27, ord("q"), ord("Q")):
                return False
            if cv2.getWindowProperty(self.WINDOW_TITLE, cv2.WND_PROP_VISIBLE) < 1:
                return False
        except cv2.error:
            self._preview = False      # 某些环境不支持 imshow，那就只做识别不显示
        return True

    # ------------------------------------------------------------ 手势判定
    def _analyze(self, result):
        """把 MediaPipe 的关键点翻译成"手势 + 连续量"，没有手时返回"未检测到手"。"""
        info = {"hand": False, "fingers": 0, "scale": None, "point": None,
                "wrist_x": None, "pinch": None}
        if not result or not result.multi_hand_landmarks:
            return "未检测到手", info

        lm = result.multi_hand_landmarks[0].landmark
        info["hand"] = True
        info["wrist_x"] = lm[0].x

        def dist(a, b):
            return math.hypot(lm[a].x - lm[b].x, lm[a].y - lm[b].y)

        # 指尖离手腕比指节离手腕更远 => 这根手指是伸直的
        ext = [dist(tip, 0) > dist(pip, 0) * 1.12 for tip, pip in
               ((8, 6), (12, 10), (16, 14), (20, 18))]
        index_ext, middle_ext, ring_ext, pinky_ext = ext
        thumb_ext = dist(4, 0) > dist(2, 0) * 1.15
        info["fingers"] = int(thumb_ext) + sum(ext)

        palm_ref = max(dist(0, 9), 1e-6)          # 手腕到中指根，用来做尺度归一化
        pinch = dist(4, 8) / palm_ref             # 拇指尖到食指尖的相对距离
        info["pinch"] = pinch

        # 连续量：捏合=缩小，张开=放大
        info["scale"] = clamp(
            MIN_SCALE + (pinch - 0.35) / (1.75 - 0.35) * (MAX_SCALE - MIN_SCALE),
            MIN_SCALE, MAX_SCALE,
        )
        info["point"] = (lm[8].x, lm[8].y)       # 食指指尖在画面中的归一化位置

        # 先判捏合：捏合时食指也是"伸直"的，所以必须排在"指向"前面
        if pinch < 0.5 and not (middle_ext and ring_ext and pinky_ext):
            return "捏合", info
        if index_ext and not (middle_ext or ring_ext or pinky_ext):
            return "指向", info
        if info["fingers"] >= 4:
            return "张开", info
        if info["fingers"] == 0:
            return "握拳", info
        return "手", info

    def _detect_wave(self, label, info):
        """挥手：张开手掌并左右快速来回摆动两次以上，发一次切换事件。"""
        if label != "张开" or info["wrist_x"] is None:
            self._prev_wrist_x = None
            self._wave_dir = 0
            self._wave_flips.clear()
            return

        x = info["wrist_x"]
        now = time.time()
        if self._prev_wrist_x is not None:
            dx = x - self._prev_wrist_x
            if abs(dx) > 0.015:                    # 有足够快的横向移动才算
                direction = 1 if dx > 0 else -1
                if self._wave_dir and direction != self._wave_dir:
                    self._wave_flips.append(now)
                self._wave_dir = direction
        self._prev_wrist_x = x

        self._wave_flips = [t for t in self._wave_flips if now - t < 1.5]
        if len(self._wave_flips) >= 2:
            self._wave_flips.clear()
            self.events.put(("wave",))

    def _pub_point(self, label, info):
        """食指指向时，把指尖位置发给主线程（带节流，避免疯狂挂球）。"""
        if label != "指向" or not info["point"]:
            return
        now = time.time()
        if now - self._last_point_time >= 0.7:
            self._last_point_time = now
            self.events.put(("point", info["point"][0], info["point"][1]))

    # ------------------------------------------------------------ 数据与画面
    def _publish_hand(self, hand, label, scale, point):
        with self.lock:
            self.shared["hand"] = hand
            self.shared["gesture"] = label
            self.shared["scale"] = scale
            self.shared["point"] = point

    def _fail(self, message):
        """出问题时只上报，不抛异常。"""
        with self.lock:
            self.shared["hand"] = False
            self.shared["gesture"] = ""
            self.shared["scale"] = None
        self.events.put(("fail", message))

    def _draw_overlay(self, cv2, drawing, frame, result, label, info):
        """在摄像头小窗上画关键点和识别结果。"""
        if result and result.multi_hand_landmarks:
            for hand_landmarks in result.multi_hand_landmarks[:1]:
                try:
                    drawing.draw_landmarks(
                        frame, hand_landmarks,
                        landmark_drawing_spec=drawing.DrawingSpec(
                            color=(0, 255, 180), thickness=1, circle_radius=1),
                        connection_drawing_spec=drawing.DrawingSpec(
                            color=(255, 160, 60), thickness=1),
                    )
                except Exception:
                    pass

        en = self.EN_LABEL.get(label, "HAND")
        bar = frame[:36, :].copy()
        cv2.rectangle(bar, (0, 0), (CAMERA_WIDTH, 36), (24, 24, 32), -1)
        frame[:36, :] = bar
        text = "GESTURE: %s   fingers:%d" % (en, info["fingers"])
        if info["pinch"] is not None:
            text += "   pinch:%.2f" % info["pinch"]
        cv2.putText(frame, text, (10, 25), cv2.FONT_HERSHEY_SIMPLEX, 0.62,
                    (120, 230, 255), 1, cv2.LINE_AA)
        cv2.putText(frame, "wave=lights  pinch=scale  point=ornament",
                    (10, CAMERA_HEIGHT - 12), cv2.FONT_HERSHEY_SIMPLEX, 0.5,
                    (200, 200, 210), 1, cv2.LINE_AA)


# ================================================================ 主程序
class ChristmasTree:
    """把整棵圣诞树的绘制、动画、鼠标键盘和手势交互都封装在这个类里。"""

    def __init__(self, root, camera_enabled=True, camera_index=0):
        self.root = root
        self.root.title("交互式圣诞树")
        self.root.geometry("%dx%d" % (WIDTH, HEIGHT))
        self.root.resizable(False, False)

        self.canvas = tk.Canvas(
            root, width=WIDTH, height=HEIGHT, bg=SKY_TOP,
            highlightthickness=0,
        )
        self.canvas.pack()

        # ---- 运行状态 ----
        self.t = 0.0              # 动画时间（受速度倍率影响）
        self.speed = 1.0          # 动画速度倍率
        self.blink = True         # True=快速闪烁，False=缓慢呼吸
        self.mouse = None         # 鼠标位置（屏幕坐标），None 表示不在窗口里
        self.running = True
        self.after_id = None
        self.last_time = time.perf_counter()

        self.scale = 1.0          # 当前树的大小
        self.target_scale = 1.0   # 手势给的目标大小（平滑逼近）

        self.color_cache = {}     # 颜色混合结果缓存，减少重复计算
        self.font_family = pick_font_family(root)

        # ---- 手势相关 ----
        self.gesture_worker = None
        self.gesture_enabled = False
        self.gesture_error = ""
        self.camera_enabled = camera_enabled
        self.camera_index = camera_index
        self.gesture_events = queue.Queue()
        self.shared = {"hand": False, "gesture": "", "scale": None, "point": None}
        self.shared_lock = threading.Lock()
        self.gesture_label = ""
        self.gesture_hand = False
        self.gesture_point_screen = None
        self._last_gesture_ornament = 0.0

        # ---- 各类元素的数据容器 ----
        self.sky_stars = []       # 夜空中的小星星
        self.lights = []          # 树上彩灯
        self.ornaments = []       # 用户挂上的彩球
        self.snowflakes = []      # 雪花
        self.sparkles = []        # 点击时迸发的小星光
        self.cursor_sparks = []   # 跟随鼠标的小星光
        self.star_glow = []       # 树顶星星的光晕
        self.star_rays = []       # 树顶星星的光芒线
        self.tree_polys = []      # 树枝多边形（id + 模型坐标），缩放时重算
        self._sky_cursor = 0      # 夜空星星轮换更新的游标

        self._draw_background()
        self._draw_tree()
        self._build_lights()
        self._build_star()
        self._build_snow()
        self._build_cursor_sparks()
        self._draw_hud()
        self._bind_events()

    # ------------------------------------------------------------ 坐标变换
    # 树的模型坐标以"树底中心"为锚点，缩放时锚点不动，看起来像整棵树变大变小
    def _sx(self, x):
        return CX + (x - CX) * self.scale

    def _sy(self, y):
        return GROUND_Y + (y - GROUND_Y) * self.scale

    def _to_model(self, x, y):
        """把屏幕坐标换算回模型坐标（用于点击判定）。"""
        return (CX + (x - CX) / self.scale, GROUND_Y + (y - GROUND_Y) / self.scale)

    # ------------------------------------------------------------ 绘制静态元素
    def _draw_background(self):
        """用一条条横线拼出夜空渐变，再撒上一层会闪的小星星。"""
        step = 4
        for y in range(0, HEIGHT, step):
            color = blend(SKY_TOP, SKY_BOTTOM, y / HEIGHT)
            self.canvas.create_rectangle(
                0, y, WIDTH, y + step, fill=color, outline=color,
            )

        rng = random.Random(20241225)          # 固定种子，每次打开星星位置一致
        for _ in range(80):
            x = rng.uniform(10, WIDTH - 10)
            y = rng.uniform(70, GROUND_Y - 20)
            r = rng.choice([1, 1, 1, 2])
            item = self.canvas.create_oval(
                x - r, y - r, x + r, y + r,
                fill=blend("#ffffff", SKY_BOTTOM, 0.55), outline="",
            )
            self.sky_stars.append({"item": item,
                                   "phase": rng.uniform(0, math.tau),
                                   "bright": False})

    def _tree_half_width(self, y):
        """求某一高度处树冠的半宽（四层树枝的并集），用来判断点是否在树上。"""
        best = 0.0
        for apex_y, base_y, half in self.layer_geo:
            if apex_y <= y <= base_y:
                w = half * (y - apex_y) / (base_y - apex_y)
                if w > best:
                    best = w
        return best

    def _draw_tree(self):
        """画树干、四层锯齿状树枝和雪地；同时把模型坐标存下来，方便缩放重算。"""
        self.trunk_item = self.canvas.create_rectangle(
            CX - 20, TRUNK_TOP, CX + 20, TRUNK_BOTTOM,
            fill="#4a2f22", outline="#33200f",
        )
        self.trunk_model = (CX - 20, TRUNK_TOP, CX + 20, TRUNK_BOTTOM)

        self.layer_geo = []
        for i in range(4):
            apex_y = TREE_TOP + i * 95
            base_y = apex_y + 215
            half = MAX_HALF * (0.40 + 0.20 * i)
            self.layer_geo.append((apex_y, base_y, half))

            pts = [CX, apex_y]
            # 右边缘向下（轻微锯齿，模拟枝条）
            for k in range(1, 7):
                f = k / 6
                pts += [CX + half * f + (7 if k % 2 else -4), apex_y + 215 * f]
            # 底边从右往左的锯齿
            for k in range(6, -1, -1):
                f = k / 6
                pts += [CX + half * f, base_y - (16 if k % 2 else 0)]
            # 左边缘向上回到顶点
            for k in range(6, 0, -1):
                f = k / 6
                pts += [CX - half * f - (7 if k % 2 else -4), apex_y + 215 * f]

            color = LAYER_COLORS[i]
            item = self.canvas.create_polygon(
                pts, fill=color, outline=blend(color, "#02120a", 0.55),
            )
            self.tree_polys.append((item, pts))

        # 雪地：上边缘做成柔和的波浪
        ground = [0, HEIGHT, 0, GROUND_Y + 4]
        for k in range(13):
            ground += [WIDTH * k / 12, GROUND_Y + math.sin(k * 1.3) * 5]
        ground += [WIDTH, GROUND_Y + 4, WIDTH, HEIGHT]
        self.canvas.create_polygon(ground, fill=SNOW_COLOR, outline="")

        # 树下的一小片阴影
        self.canvas.create_oval(
            CX - 140, GROUND_Y - 4, CX + 140, GROUND_Y + 32,
            fill="#cfdcee", outline="",
        )

    def _build_lights(self):
        """沿树身螺旋排布彩灯，每颗灯由"光晕 + 灯芯"两圈组成。"""
        rng = random.Random(777)
        count = 64
        for k in range(count):
            f = k / (count - 1)
            y = TREE_TOP + 42 + f * (TREE_BOTTOM - TREE_TOP - 42)
            half = self._tree_half_width(y) * 0.86
            x = CX + math.sin(f * math.pi * 2 * 4) * half
            color = BULB_COLORS[k % len(BULB_COLORS)]
            r = rng.uniform(4.0, 5.6)

            halo = self.canvas.create_oval(
                0, 0, 0, 0, fill=blend(color, "#0b1a12", 0.62), outline="",
            )
            core = self.canvas.create_oval(0, 0, 0, 0, fill=color, outline="")
            self.lights.append({
                "x": x, "y": y, "r": r, "color": color,
                "phase": rng.uniform(0, math.tau),
                "halo": halo, "core": core,
                "last_fill": None,          # 缓存上一次颜色，没变化就不用重设
            })

    def _build_star(self):
        """树顶八角星：3 层光晕 + 1 个旋转星形 + 8 条光芒线。"""
        self.star_pos = STAR_POS
        self.star_radius = 34

        # 光晕由大到小叠三层，颜色按该处的天色混合，边缘才不会有生硬的圆环
        for scale, fade in ((2.9, 0.96), (2.0, 0.86), (1.45, 0.68)):
            item = self.canvas.create_oval(
                0, 0, 0, 0, fill=blend("#ffd76a", "#0a1220", fade), outline="",
            )
            self.star_glow.append({"item": item, "scale": scale,
                                   "fade": fade, "sky": None})

        for _ in range(8):
            item = self.canvas.create_line(
                0, 0, 0, 0, fill=blend("#ffe9a3", "#0a1220", 0.35), width=2,
            )
            self.star_rays.append(item)

        self.star_item = self.canvas.create_polygon(
            [0] * 32, fill="#ffe9a3", outline="#fff6d5",
        )

    def _build_snow(self):
        """初始化雪花粒子。"""
        rng = random.Random(1234)
        for _ in range(95):
            x = rng.uniform(0, WIDTH)
            y = rng.uniform(-HEIGHT, HEIGHT)
            r = rng.uniform(1.2, 2.8)
            color = blend("#ffffff", SKY_BOTTOM, rng.uniform(0.0, 0.5))
            item = self.canvas.create_oval(x - r, y - r, x + r, y + r,
                                           fill=color, outline="")
            self.snowflakes.append({
                "x": x, "y": y, "r": r, "item": item,
                "vy": rng.uniform(26, 68),          # 下落速度（像素/秒）
                "drift": rng.uniform(8, 26),        # 左右飘动幅度
                "phase": rng.uniform(0, math.tau),
            })

    def _build_cursor_sparks(self):
        """跟随鼠标的 4 个小星光。"""
        for _ in range(4):
            item = self.canvas.create_oval(-60, -60, -56, -56,
                                           fill="#fff3c4", outline="")
            self.cursor_sparks.append({"id": item})

        # 手势"指向"时的定位圈
        self.point_marker = self.canvas.create_oval(
            -60, -60, -56, -56, outline="#7ef9c0", width=2,
        )

    def _draw_hud(self):
        """标题、操作提示、状态文字。"""
        family = self.font_family
        # 标题放左上角，把上方中间留给树顶的星星
        self.canvas.create_text(24, 18, text=TITLE_TEXT, anchor="nw",
                                fill="#7a5a1f", font=(family, 25, "bold"))
        self.canvas.create_text(22, 16, text=TITLE_TEXT, anchor="nw",
                                fill="#ffd166", font=(family, 25, "bold"))
        # 两行提示放在雪地上，深蓝色配白雪，不挡树
        self.canvas.create_text(20, HEIGHT - 30, text=HINT_MOUSE, anchor="sw",
                                fill="#3f5f8a", font=(family, 11))
        self.canvas.create_text(20, HEIGHT - 8, text=HINT_GESTURE, anchor="sw",
                                fill="#5d7ba3", font=(family, 11))
        self.status_item = self.canvas.create_text(WIDTH - 20, HEIGHT - 30, text="",
                                                   anchor="se",
                                                   fill="#b1442f", font=(family, 11, "bold"))
        # 手势出问题时的提示（没有摄像头、缺依赖等），平时是空的
        self.notice_item = self.canvas.create_text(22, 58, text="", anchor="nw",
                                                   fill="#ffb703", font=(family, 11, "bold"))
        self._refresh_status()

    def _refresh_status(self):
        """刷新右下角状态：彩灯模式、速度、手势状态。"""
        if not self.gesture_enabled:
            gesture = "手势关闭"
        elif self.gesture_hand:
            gesture = "手势 %s" % (self.gesture_label or "识别中")
        else:
            gesture = "手势 未检测到手"
        text = "%s · x%.2f · %s" % (
            "彩灯闪烁" if self.blink else "彩灯呼吸", self.speed, gesture,
        )
        self.canvas.itemconfig(self.status_item, text=text)
        self.canvas.itemconfig(self.notice_item,
                               text=("手势提示：" + self.gesture_error) if self.gesture_error else "")

    # ------------------------------------------------------------ 事件绑定
    def _bind_events(self):
        self.canvas.bind("<Button-1>", self._on_click)
        self.canvas.bind("<Button-3>", self._on_right_click)
        self.canvas.bind("<Motion>", self._on_motion)
        self.canvas.bind("<Leave>", self._on_leave)

        self.root.bind("<space>", self._toggle_blink)
        for key in ("c", "C"):
            self.root.bind("<KeyPress-%s>" % key, self._clear_ornaments)
        for key in ("plus", "equal", "KP_Add", "Up"):
            self.root.bind("<KeyPress-%s>" % key, lambda e: self._change_speed(0.25))
        for key in ("minus", "underscore", "KP_Subtract", "Down"):
            self.root.bind("<KeyPress-%s>" % key, lambda e: self._change_speed(-0.25))
        for key in ("r", "R"):
            self.root.bind("<KeyPress-%s>" % key, self._reset_scale)
        for key in ("g", "G"):
            self.root.bind("<KeyPress-%s>" % key, self._toggle_gesture)
        for key in ("Escape", "q", "Q"):
            self.root.bind("<KeyPress-%s>" % key, self._quit)

        self.canvas.focus_set()
        self.root.protocol("WM_DELETE_WINDOW", self._quit)

    def _on_click(self, event):
        """左键：在树身上挂一颗彩球，并在点击处放一簇星光。"""
        mx, my = self._to_model(event.x, event.y)
        on_tree = TREE_TOP < my < TREE_BOTTOM and abs(mx - CX) < self._tree_half_width(my) - 6
        if on_tree:
            self._add_ornament(mx, my)
        self._spawn_sparkles(event.x, event.y, 12 if on_tree else 6)

    def _on_right_click(self, event):
        """右键：摘下离鼠标最近的彩球。"""
        if not self.ornaments:
            return
        target = (event.x, event.y)
        nearest = min(
            self.ornaments,
            key=lambda o: (self._sx(o["x"]) - target[0]) ** 2 + (self._sy(o["y"]) - target[1]) ** 2,
        )
        dx = self._sx(nearest["x"]) - target[0]
        dy = self._sy(nearest["y"]) - target[1]
        if dx * dx + dy * dy <= 34 ** 2:
            self._remove_ornament(nearest)
            self._spawn_sparkles(self._sx(nearest["x"]), self._sy(nearest["y"]), 8)

    def _on_motion(self, event):
        self.mouse = (event.x, event.y)
        mx, my = self._to_model(event.x, event.y)
        on_tree = TREE_TOP < my < TREE_BOTTOM and abs(mx - CX) < self._tree_half_width(my)
        self.canvas.config(cursor="hand2" if on_tree else "")

    def _on_leave(self, _event):
        self.mouse = None

    def _toggle_blink(self, _event=None):
        self.blink = not self.blink
        self._refresh_status()

    def _clear_ornaments(self, _event=None):
        for orn in list(self.ornaments):
            self._remove_ornament(orn)

    def _change_speed(self, delta):
        self.speed = clamp(self.speed + delta, 0.25, 3.0)
        self._refresh_status()

    def _reset_scale(self, _event=None):
        self.target_scale = 1.0
        self.scale = 1.0
        self._apply_scale()

    def _quit(self, _event=None):
        self.running = False
        self.stop_gesture()
        if self.after_id is not None:
            self.root.after_cancel(self.after_id)
            self.after_id = None
        self.root.destroy()

    # ------------------------------------------------------------ 手势模式开关
    def _toggle_gesture(self, _event=None):
        if self.gesture_enabled:
            self.stop_gesture("手势模式已关闭")
        else:
            self.start_gesture()

    def start_gesture(self):
        """启动摄像头线程；失败也不影响主界面，只弹一行提示。"""
        if self.gesture_enabled:
            return
        self.gesture_error = ""
        try:
            worker = GestureWorker(self.gesture_events, self.shared,
                                   self.shared_lock, self.camera_index)
            worker.start()
        except Exception as exc:
            self.gesture_error = "手势模式启动失败：%s" % exc
            self.gesture_enabled = False
            self._refresh_status()
            return
        self.gesture_worker = worker
        self.gesture_enabled = True
        self._refresh_status()
        print("[手势] 摄像头线程已启动")

    def stop_gesture(self, message=""):
        if self.gesture_worker is not None:
            self.gesture_worker.stop()
            self.gesture_worker.join(timeout=1.5)
            self.gesture_worker = None
        self.gesture_enabled = False
        self.gesture_hand = False
        self.gesture_label = ""
        self.gesture_point_screen = None
        with self.shared_lock:
            self.shared["hand"] = False
            self.shared["gesture"] = ""
            self.shared["scale"] = None
            self.shared["point"] = None
        if message:
            self.gesture_error = message
            print("[手势] %s" % message)
        self._refresh_status()

    def _poll_gestures(self):
        """在主线程里消费手势事件，并同步连续量（缩放、指向位置）。"""
        while True:
            try:
                event = self.gesture_events.get_nowait()
            except queue.Empty:
                break
            kind = event[0]
            if kind == "wave":
                self._toggle_blink()
            elif kind == "point":
                self._place_ornament_by_point(event[1], event[2])
            elif kind == "fail":
                self.gesture_error = event[1]
                self.stop_gesture(event[1])
            elif kind == "stop":
                self.stop_gesture("手势模式已关闭")

        with self.shared_lock:
            hand = self.shared["hand"]
            label = self.shared["gesture"]
            scale_hint = self.shared["scale"]
            point = self.shared["point"]

        if hand != self.gesture_hand or label != self.gesture_label:
            self.gesture_hand = hand
            self.gesture_label = label
            self._refresh_status()

        if hand and scale_hint is not None:
            self.target_scale = clamp(scale_hint, MIN_SCALE, MAX_SCALE)

        self.gesture_point_screen = (
            (point[0] * WIDTH, point[1] * HEIGHT)
            if (hand and label == "指向" and point) else None
        )

    def _place_ornament_by_point(self, fx, fy):
        """手势指向的位置换算到树坐标系，落在树上就挂一颗球。"""
        now = time.time()
        if now - self._last_gesture_ornament < 0.5:
            return
        screen = (fx * WIDTH, fy * HEIGHT)
        mx, my = self._to_model(*screen)
        if TREE_TOP < my < TREE_BOTTOM and abs(mx - CX) < self._tree_half_width(my) - 6:
            self._last_gesture_ornament = now
            self._add_ornament(mx, my)
            self._spawn_sparkles(screen[0], screen[1], 10)

    # ------------------------------------------------------------ 缩放
    def _apply_scale(self):
        """按当前 scale 重算树枝和树干的坐标（彩灯、彩球、星星在每帧里变换）。"""
        for item, pts in self.tree_polys:
            scaled = []
            for i in range(0, len(pts), 2):
                scaled.append(self._sx(pts[i]))
                scaled.append(self._sy(pts[i + 1]))
            self.canvas.coords(item, *scaled)
        x0, y0, x1, y1 = self.trunk_model
        self.canvas.coords(self.trunk_item, self._sx(x0), self._sy(y0),
                           self._sx(x1), self._sy(y1))

    # ------------------------------------------------------------ 彩球操作
    def _add_ornament(self, x, y):
        """在模型坐标 (x, y) 处挂一颗彩球：细线 + 球体 + 高光。"""
        if len(self.ornaments) >= 36:
            self._remove_ornament(self.ornaments[0])

        r = random.uniform(8.0, 12.5)
        color = random.choice(BULB_COLORS)
        string = self.canvas.create_line(
            0, 0, 0, 0, fill=blend("#ffffff", SKY_BOTTOM, 0.55), width=1,
        )
        body = self.canvas.create_oval(
            0, 0, 0, 0, fill=color, outline=blend(color, "#000000", 0.35),
        )
        shine = self.canvas.create_oval(
            0, 0, 0, 0, fill=blend(color, "#ffffff", 0.85), outline="",
        )
        self.ornaments.append({
            "x": x, "y": y, "r": r, "phase": random.uniform(0, math.tau),
            "string": string, "body": body, "shine": shine,
        })

    def _remove_ornament(self, orn):
        for key in ("string", "body", "shine"):
            self.canvas.delete(orn[key])
        if orn in self.ornaments:
            self.ornaments.remove(orn)

    # ------------------------------------------------------------ 星光粒子
    def _spawn_sparkles(self, x, y, count):
        """点击时迸发的小星光，向外扩散并逐渐变暗。"""
        for _ in range(count):
            angle = random.uniform(0, math.tau)
            speed = random.uniform(40, 170)
            r = random.uniform(1.5, 3.2)
            color = random.choice(["#fff6d5", "#ffd166", "#ffffff"])
            item = self.canvas.create_oval(x - r, y - r, x + r, y + r,
                                           fill=color, outline="")
            self.sparkles.append({
                "x": x, "y": y, "r": r,
                "vx": math.cos(angle) * speed,
                "vy": math.sin(angle) * speed,
                "life": 1.0,
                "decay": random.uniform(1.1, 1.9),
                "item": item,
            })

    # ------------------------------------------------------------ 动画循环
    def _loop(self):
        """每帧由 after 调用一次，驱动全部动画。"""
        if not self.running:
            return
        now = time.perf_counter()
        dt = clamp(now - self.last_time, 0.0, 0.05)   # 限制单帧步长，避免卡顿后跳帧
        self.last_time = now

        self._update(dt)

        self.after_id = self.root.after(33, self._loop)   # 约 30 帧/秒

    def _update(self, dt):
        """推进一帧（独立成方法，方便在没有 after 的环境里测试）。"""
        self.t += dt * self.speed

        self._poll_gestures()
        if abs(self.scale - self.target_scale) > 0.001:
            step = (self.target_scale - self.scale) * min(1.0, dt * 9.0)
            self.scale += step
            self._apply_scale()

        self._update_lights()
        self._update_star()
        self._update_snow(dt)
        self._update_ornaments()
        self._update_sparkles(dt)
        self._update_cursor_sparks()
        self._update_point_marker()
        self._update_sky_stars()

    def _update_lights(self):
        """彩灯呼吸/闪烁 + 靠近鼠标时变亮变大。"""
        mx, my = self.mouse if self.mouse else (-9999, -9999)
        scale = self.scale
        for light in self.lights:
            if self.blink:
                b = 0.18 + 0.82 * (0.5 + 0.5 * math.sin(self.t * 3.4 - light["phase"] * 2.2))
            else:
                b = 0.45 + 0.32 * (0.5 + 0.5 * math.sin(self.t * 0.9 - light["phase"]))

            x, y = self._sx(light["x"]), self._sy(light["y"])
            d = math.hypot(x - mx, y - my)
            boost = (1.0 - d / 130.0) ** 1.5 if d < 130 else 0.0
            b = min(1.0, b + boost * 0.75)

            # 颜色量化后走缓存，避免每帧大量字符串运算
            key = int(b * 12)
            cache_key = (light["color"], key)
            fill = self.color_cache.get(cache_key)
            if fill is None:
                fill = blend(light["color"], "#ffffff", 0.12 + 0.78 * key / 12.0)
                self.color_cache[cache_key] = fill
            if fill != light["last_fill"]:
                self.canvas.itemconfig(light["core"], fill=fill)
                light["last_fill"] = fill

            r = light["r"] * (0.7 + 0.6 * key / 12.0 + boost * 0.5) * scale
            hr = r * 2.8
            self.canvas.coords(light["core"], x - r, y - r, x + r, y + r)
            self.canvas.coords(light["halo"], x - hr, y - hr, x + hr, y + hr)

    def _update_star(self):
        """树顶星星：缓慢旋转 + 呼吸式光晕。"""
        sx, sy = self._sx(self.star_pos[0]), self._sy(self.star_pos[1])
        radius = self.star_radius * self.scale
        pulse = 0.5 + 0.5 * math.sin(self.t * 2.2)
        rot = self.t * 0.35

        pts = []
        for k in range(16):
            angle = rot + k * math.pi / 8
            rr = radius if k % 2 == 0 else radius * 0.42
            pts += [sx + math.cos(angle) * rr, sy + math.sin(angle) * rr]
        self.canvas.coords(self.star_item, *pts)
        self.canvas.itemconfig(self.star_item,
                               fill=blend("#ffd76a", "#fffdf2", 0.35 + 0.45 * pulse))

        # 光晕要和该处的天色混合，才不会出现生硬的圆盘边缘
        sky = blend(SKY_TOP, SKY_BOTTOM, clamp(sy / HEIGHT, 0.0, 1.0))
        for glow in self.star_glow:
            if glow["sky"] != sky:
                glow["sky"] = sky
                self.canvas.itemconfig(glow["item"],
                                       fill=blend("#ffd76a", sky, glow["fade"]))
            rr = radius * glow["scale"] * (0.94 + 0.10 * pulse)
            self.canvas.coords(glow["item"], sx - rr, sy - rr, sx + rr, sy + rr)

        for i, item in enumerate(self.star_rays):
            angle = rot * 0.6 + i * math.tau / 8
            inner = radius * 1.15
            outer = radius * (1.3 + 0.3 * pulse)
            self.canvas.coords(
                item,
                sx + math.cos(angle) * inner, sy + math.sin(angle) * inner,
                sx + math.cos(angle) * outer, sy + math.sin(angle) * outer,
            )

    def _update_snow(self, dt):
        """雪花下落、左右飘动，并躲开鼠标。"""
        mx, my = self.mouse if self.mouse else (-9999, -9999)
        for flake in self.snowflakes:
            flake["y"] += flake["vy"] * dt
            flake["x"] += math.sin(self.t * 1.6 + flake["phase"]) * flake["drift"] * dt

            dx, dy = flake["x"] - mx, flake["y"] - my
            dist2 = dx * dx + dy * dy
            if 1 < dist2 < 6400:                 # 鼠标 80 像素以内把雪花推开
                dist = math.sqrt(dist2)
                push = (80 - dist) / 80 * 260 * dt
                flake["x"] += dx / dist * push
                flake["y"] += dy / dist * push * 0.35

            if flake["y"] > HEIGHT + 6:          # 落到底部就回到顶部
                flake["y"] = -8
                flake["x"] = random.uniform(0, WIDTH)
            if flake["x"] < -10:
                flake["x"] = WIDTH + 8
            elif flake["x"] > WIDTH + 10:
                flake["x"] = -8

            r = flake["r"]
            self.canvas.coords(flake["item"], flake["x"] - r, flake["y"] - r,
                               flake["x"] + r, flake["y"] + r)

    def _update_ornaments(self):
        """彩球跟着树枝轻轻摇摆。"""
        scale = self.scale
        for orn in self.ornaments:
            swing = math.sin(self.t * 1.5 + orn["phase"]) * 3.0
            r = orn["r"] * scale
            x = self._sx(orn["x"] + swing)
            y = self._sy(orn["y"] + abs(swing) * 0.18)

            self.canvas.coords(orn["string"], x, y - r - 16 * scale, x, y - r)
            self.canvas.coords(orn["body"], x - r, y - r, x + r, y + r)
            self.canvas.coords(orn["shine"], x - r * 0.5, y - r * 0.62,
                               x - r * 0.06, y - r * 0.2)

    def _update_sparkles(self, dt):
        """星光向外扩散、变暗，生命结束后删除。"""
        alive = []
        for sp in self.sparkles:
            sp["life"] -= sp["decay"] * dt
            if sp["life"] <= 0:
                self.canvas.delete(sp["item"])
                continue
            sp["x"] += sp["vx"] * dt
            sp["y"] += sp["vy"] * dt
            sp["vy"] += 120 * dt          # 一点重力，看起来更自然
            r = sp["r"] * sp["life"]
            self.canvas.coords(sp["item"], sp["x"] - r, sp["y"] - r,
                               sp["x"] + r, sp["y"] + r)
            alive.append(sp)
        self.sparkles = alive

    def _update_cursor_sparks(self):
        """4 个小星光绕鼠标缓慢旋转；鼠标不在窗口时移到屏幕外。"""
        if not self.mouse:
            for spark in self.cursor_sparks:
                self.canvas.coords(spark["id"], -60, -60, -56, -56)
            return
        mx, my = self.mouse
        for i, spark in enumerate(self.cursor_sparks):
            angle = self.t * 2.2 + i * math.tau / 4
            rr = 9 + 3 * math.sin(self.t * 3 + i)
            x = mx + math.cos(angle) * rr
            y = my + math.sin(angle) * rr
            self.canvas.coords(spark["id"], x - 1.8, y - 1.8, x + 1.8, y + 1.8)

    def _update_point_marker(self):
        """食指指向时，在指的位置画一个绿色小圈做反馈。"""
        pos = self.gesture_point_screen
        if not pos:
            self.canvas.coords(self.point_marker, -60, -60, -56, -56)
            return
        x, y = pos
        r = 14 + 3 * math.sin(self.t * 6)
        self.canvas.coords(self.point_marker, x - r, y - r, x + r, y + r)

    def _update_sky_stars(self):
        """夜空星星缓慢闪烁（每帧只更新一小批，节省开销）。"""
        total = len(self.sky_stars)
        if not total:
            return
        for i in range(14):
            star = self.sky_stars[(self._sky_cursor + i) % total]
            bright = math.sin(self.t * 1.4 + star["phase"]) > 0.75
            if bright != star["bright"]:
                star["bright"] = bright
                self.canvas.itemconfig(
                    star["item"],
                    fill="#ffffff" if bright else blend("#ffffff", SKY_BOTTOM, 0.55),
                )
        self._sky_cursor = (self._sky_cursor + 14) % total

    # ------------------------------------------------------------ 启动
    def run(self):
        self.canvas.focus_set()
        if self.camera_enabled:
            self.start_gesture()
        self._loop()
        self.root.mainloop()


def main():
    parser = argparse.ArgumentParser(description="交互式圣诞树")
    parser.add_argument("--no-camera", action="store_true", help="不启用摄像头手势模式")
    parser.add_argument("--camera-index", type=int, default=0, help="摄像头编号，默认 0")
    args = parser.parse_args()

    try:
        root = tk.Tk()
    except tk.TclError as exc:
        print("无法创建窗口：%s" % exc)
        print("如果是远程/无桌面环境，请在本地电脑上运行本程序。")
        return 1

    app = ChristmasTree(root, camera_enabled=not args.no_camera,
                        camera_index=args.camera_index)
    app.run()
    return 0


if __name__ == "__main__":
    sys.exit(main())
