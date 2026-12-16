# 五点完全单调势众包项目

本项目用 Lean 形式化单位球面上五个互异点在完全单调势下的极小构型分类及其相图。

## 球面五点能量问题

在单位球面上放置五个点 $x_0,\ldots,x_4$。用直线连接两个点，所得线段的长度 $r_{ij}=\lVert x_i-x_j\rVert$ 称为弦长。给定一个以平方弦长为输入的势函数 $V$，把十个点对的势能相加。

```math
E_V(x_0,\ldots,x_4)=\sum_{0\le i\lt j\le4}V(r_{ij}^2).
```

例如取 $V(u)=u^{-1/2}$，每对点的能量就是 $1/r_{ij}$，这给出五点的 Thomson 问题。完全单调要求 $V$ 及其各阶导数交替满足符号条件，即 $(-1)^n V^{(n)}(u)\ge 0$。特别地，缩短弦长会使点对能量上升或保持原值。球面上平方弦长的实际范围是 $(0,4]$。有限区间定理在区间内部使用上述导数条件，并要求 $V$ 在 $4$ 处连续。旋转、反射或重新编号得到的点集视为同一构型。

### 正交两深度族

把一个点放在北极。另外四点分为两对。每对点位于同一水平圆的一条直径两端。两条直径在水平面上的方向互相垂直。参数 $a,b$ 是这两对点从赤道向南沿球轴量出的深度，取 $0\le a\le b\le 1/2$，所得构型记为 $D(a,b)$。

| 极小构型的形状 | 对应深度 | 几何描述 |
| --- | --- | --- |
| 正三角双锥 | $a=0,\ b=1/2$ | 两个相对的顶点和与其轴垂直的等边三角形 |
| 正四棱锥 | $0\lt a=b\lt 1/2$ | 四个底点处于同一高度，组成正方形 |
| 两深度不同的构型 | $0\lt a\lt b\lt 1/2$ | 四个底点分布在两个高度，每个高度有一对点 |

在这个族内，五点的总能量只依赖 $a,b$。因此给定势以后，只需在一个闭三角形参数域上最小化二元函数。公开进度页首页可拖动两个参数查看构型。 [交互构型](https://phat-137.github.io/Schwartz-5PointEnergyDLC/) · [数学定义与族内能量公式](docs/五点完全单调势_数学论文_修订版.md)

## 三个 Lean 主定理

第一阶段的 63 项分类任务已通过 Lean 验收，得到以下三个定理。 [分类验收记录](docs/结项说明.md)

### M-1 有限区间上的全局分类

对在平方弦长区间 $(0,4]$ 上完全单调的势，令 $t$ 为两个单位向量的内积。由 $r^2=2-2t$，定理证明 $V(2-2t)$ 可展开为关于 $1+t$ 的非负系数幂级数。用 $c_n$ 表示第 $n$ 阶系数，全部全局极小构型按下表分类。

| 势的类型 | 判据 | 所有全局极小构型 |
| --- | --- | --- |
| 常数势 | 一阶及以上系数均为零 | 任意五个互异点 |
| 非常数一次势 | $c_1>0$，二阶及以上系数均为零 | 五点的质心恰在球心 |
| 二至六阶的非仿射多项式势 | 七阶及以上系数均为零，二至六阶至少一个系数为正 | 正三角双锥及其全等构型 |
| 含高阶项的势 | 七阶及以上至少一个系数为正 | 在 $D(a,b)$ 中取到最低能量的全部构型及其全等构型 |

[Lean 证明 `m1`](FivePointMonotone/Solutions/Main/M1.lean)

### M-2 正半轴上的完全单调势

如果 $V$ 在整个正半轴上完全单调且非常数，其展开的各正阶系数都严格为正。因此这类势总落入 M-1 的最后一类。全局最低能量可在两深度族中取得，**所有**全局极小构型也都由其中的最优深度对给出。库仑势、正指数 Riesz 势及正权反幂混合势都属于这一情形。不同势可以给出不同的最优深度。 [Lean 证明 `m2`](FivePointMonotone/Solutions/Main/M2.lean)

### M-3 高阶势的两深度归约

只要已经给出非负系数的展开，且七阶或以上有一个严格正的系数，就能使用这个归约定理。族内最优深度对一定存在，相应形状是三角双锥、正四棱锥或两深度不同的构型。一个构型全局极小当且仅当它与某个族内极小构型全等。证明先处理有对称性的构型，再对其余可能的极小构型比较十个内积的相对次序，允许内积相等。通过初筛的 15850 个候选次序由 Lean 核验的整数证书逐一排除。这个归约是 M-1 的高阶分支和 M-2 共用的结论。 [Lean 证明 `m3`](FivePointMonotone/Solutions/Main/M3.lean) · [弦序全覆盖证明](FivePointMonotone/Solutions/Orders/B06.lean)

论文定理 1 专门处理反幂势的相变。正指数势 $r^{-s}$ 有唯一临界值 $s_*\approx15.048$。低于临界值时，唯一极小形状是正三角双锥。高于临界值时，唯一极小形状是随指数变化的正四棱锥。临界点两者并列。论文也处理 $-2\lt s\lt 0$ 的有符号 Riesz 势和对数势，两者的极小形状都是正三角双锥。论文定理 2 在具有非恒等正交对称性的构型中求极小值，得到两深度归约。论文定理 3 给出有限区间上的全局分类，对应 M-1。 [修订版数学论文](docs/五点完全单调势_数学论文_修订版.md) · [正指数相变的 Lean 任务](Tasks/Riesz/RZ-8.md) · [三个主声明与验收记录](docs/结项说明.md)

## 相图扩展的主要结论

M-2 把正半轴非恒定完全单调势的五点极小构型归约到有序两深度族。相图扩展以这一定理为基础，研究同一种势可以产生多少种极小构型，以及随势变化，哪些深度参数可以实现为极小构型。

两个相图主定理均已通过 Lean 完整验收。55 项相图任务全部完成。 [Lean 证明](FivePointMonotone/Solutions/PhaseDiagram/Main.lean) · [最终验收日志](https://github.com/Phat-137/Schwartz-5PointEnergyDLC/actions/runs/48718314095/job/149788018952)

### 任意有限相共存

对每个固定势，全局极小构型的全等类非空且有限。反过来，对任意正整数 $k$，都能构造平方弦长变量上的有限个正权衰减指数之和，使极小构型恰有 $k$ 个全等类。论文还证明，可以在给定的分离参数矩形内联合指定这些构型。在共存权重附近，要求指定的 $j$ 相共同最低给出 $j-1$ 个独立等能条件，其余相须具有严格更高的能量。 [多相共存论文](docs/phase-diagram/papers/N相论文_统一尺度简化与Lean拆解.md) · [形式化指南](docs/phase-diagram/N相形式化指南.md)

### 精确可实现域

将可实现域记为 $\mathcal R$，其中的每个参数对都对应某个此类势的球面全局极小构型。论文把它分成三角双锥、正四棱锥和两块不等深区域。

~~~math
\begin{aligned}
\mathcal R={}&\{(0,1/2)\}\cup\{(s,s):0\lt s\le s_\ast\}\\
&{}\cup\{(a,b):0\lt a\lt b\le s_\dagger\}\\
&{}\cup\{(a,b):s_\dagger\lt b\lt 1/2,\quad 0\lt a\lt A(b)\}.
\end{aligned}
~~~

两个深度端点分别为

~~~math
s_\ast\approx 0.15096,\qquad s_\dagger\approx 0.14367.
~~~

边界函数 $A(b)$ 由 Gaussian 势的等能方程和固定乘积驻点方程确定。[可实现域论文](docs/phase-diagram/papers/可行域边界论文_重写与Lean拆解.md) · [形式化指南](docs/phase-diagram/可行域形式化指南.md)

[![五点极小构型的可实现域、对角线放大图与能量竞争](docs/assets/five-point-realizable-domain.svg)](https://raw.githubusercontent.com/Phat-137/Schwartz-5PointEnergyDLC/main/docs/assets/five-point-realizable-domain.svg)

[中文大图（SVG）](https://raw.githubusercontent.com/Phat-137/Schwartz-5PointEnergyDLC/main/docs/assets/five-point-realizable-domain.svg) · [View in English (SVG)](https://raw.githubusercontent.com/Phat-137/Schwartz-5PointEnergyDLC/main/docs/assets/five-point-realizable-domain.en.svg)

**可实现域的形状有一处特别之处。** 不等深区域在对角线上的闭包只延伸到 $(s_\dagger,s_\dagger)$，正四棱锥却还能沿对角线继续延伸到 $(s_\ast,s_\ast)$。左下图用橙色标出这段线段，右图展示对称性破缺与三角双锥的能量竞争。

## 认领与实现

**主定理众包已结束。** 63 项分类任务均已通过 Lean 验收。 [主定理任务记录](TASKS.md)

**相图研究众包已完成。** 相图扩展共 55 项，均已验收。 [相图任务清单](docs/phase-diagram/任务与依赖.md) · [公开进度页](https://phat-137.github.io/Schwartz-5PointEnergyDLC/)

1. 从任务清单打开对应 Issue，查看认领留言和相关 PR。任务空闲时，按下方模板留言登记。最早仍有效的登记优先，登记后即可开工。 [相图任务清单](docs/phase-diagram/任务与依赖.md)
2. 按任务卡的固定 Lean 命题实现，从当前 `main` 开始工作。直接依赖以命题参数列出，各任务独立验收。认领数值任务时，先读形式化指南里的选参、证书压缩策略和复核方法，再用随仓库提供的数据。 [相图实现指南](docs/phase-diagram/README.md) · [数值参考与复核](docs/phase-diagram/数值参考.md)
3. 提交前运行任务卡上的本地验收命令，再提交 PR，附认领留言和通过的验收结果。GitHub Actions 自动核对登记声明的类型和传递公理。 [认领与验收细则](CONTRIBUTING.md)

**给协助完成任务的大模型**　打开对应论文、任务卡和实现指南，核对原 Issue 的认领状态。按下列模板填写本次实际使用的模型版本与思考强度。

~~~text
认领 <任务编号及范围>
模型精确版本或 API 模型 ID =
实际思考强度或推理预算 =
~~~

## 文献背景

- **Thomson 问题与早期相变实验。** 经典问题是在球面上排布电荷，使库仑能量最小。Melnyk、Knop 和 Smith 于 1977 年用数值实验研究反幂势，观察到指数增大时，五点的最优形状从三角双锥变为正四棱锥。 [Melnyk、Knop 和 Smith，1977](https://doi.org/10.1139/v77-246)
- **若干特殊势的严格证明。** Dragnev、Legg 和 Townsend 证明正三角双锥是五点对数能量的唯一极小构型。Tumanov 分析了五点双二次势。Schwartz 用计算机辅助证明解决了五点在 $r^{-1}$ 和 $r^{-2}$ 两种势下的极小化，再对 Riesz 势给出相变证明。第一个众包工程形式化 Schwartz 分布式证明中给出的指数区间。 [对数势](https://msp.org/pjm/2002/207-2/pjm-v207-n2-p04-s.pdf) · [双二次势](https://arxiv.org/abs/1208.5044) · [五电子问题](https://arxiv.org/abs/1001.3702) · [Riesz 相变专著](https://arxiv.org/abs/1610.03303) · [Schwartz 的分布式证明](https://arxiv.org/abs/2301.05090v4) · [原众包工程](https://github.com/Phat-137/Schwartz-5PointEnergy)
- **从反幂势到一般完全单调势。** Cohn 和 Kumar 建立了球面点集普适最优性的理论，研究一个点集在整类完全单调势下同时取到最小值的条件。对球面五点，Ballinger 等人的实验和 Cohn 的猜想 3.1 提出了三角双锥与正四棱锥这两类候选。Qiwei Zhang 的 2026 年预印本给出一种反幂混合势，其中不同深度的构型能量低于这两类。本项目的全局归约将第三类形状也纳入统一分类。 [Cohn 与 Kumar](https://arxiv.org/abs/math/0607446) · [Ballinger 等人的实验](https://arxiv.org/abs/math/0611451) · [Cohn 的猜想 3.1](https://arxiv.org/abs/1003.3053) · [Zhang 的预印本](https://hexagonmath.org/2612.00111v1)

## 项目入口

- [相图扩展认领入口](docs/phase-diagram/任务与依赖.md)
- [第一阶段分类定理验收记录](docs/结项说明.md)
- [修订版数学论文](docs/五点完全单调势_数学论文_修订版.md)
- [自包含形式化说明](docs/自包含形式化说明.md)与[证明节对应表](docs/证明节与任务对应.md)
- [独立重放验证](#独立重放验证)
- [GitHub Actions 验证实测记录](docs/独立验证实测记录.md)
- [任务清单与任务卡](TASKS.md)
- [GitHub 当前开放的众包任务](https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues?q=is%3Aissue+is%3Aopen+label%3A%E4%BC%97%E5%8C%85%E4%BB%BB%E5%8A%A1)
- [原 50 项工作量复核与拆分依据](docs/任务工作量复核.md)
- [认领、模型登记和验收](CONTRIBUTING.md)
- [本地进度页](site/index.html)
- [公开进度页](https://phat-137.github.io/Schwartz-5PointEnergyDLC/)
- [数值实现与复核](reference/numerics/README.md)
- [F-1 本地认领验收](F-1本地认领验收.md)
- [弦序基准与分包依据](本地弦序重放与分包.md)

每张任务卡提供命题的真实 Lean 文件、目标声明、直接依赖、数学输入输出、形式化指南和验收命令。Riesz 临界区间保持 RZ-6 一个任务。既有整数见证和 Riesz 包围均可本地复用。

## 独立重放验证

第一阶段分类的独立重放验收三个闭合的 Lean 声明 `m3`、`m1`、`m2`。数值部分使用随源码发布的 14 包整数证书，对 15850 条弦序建立 B02 的接受定理与 B06 的覆盖定理。系统从这些证书重新构造 Lean 证明，验证者无需重新搜索证书。 [分类定理验收记录及完整类型](docs/结项说明.md)

### 本机验证

安装 Git、Python 3.9 或更新版本以及 Lean 的 Elan 工具链管理器。使用新的检出目录。`lean-toolchain` 指定 Lean 4.36.0，`lake-manifest.json` 锁定 Mathlib 和其他依赖。命令中的 `python` 可按系统替换为 `python3`。 [Elan 安装说明](https://lean-lang.org/install/)

先把 `LEAN_NUM_THREADS` 设为 `1`。Linux、macOS 或 WSL 的 Bash 使用 `export LEAN_NUM_THREADS=1`，Windows PowerShell 使用 `$env:LEAN_NUM_THREADS = "1"`。随后在同一终端执行下面的命令。固定提交包含统一重放实现，便于记录和复核所用版本。

~~~sh
git clone https://github.com/Phat-137/Schwartz-5PointEnergyDLC.git
cd Schwartz-5PointEnergyDLC
git checkout --detach 1768f358abda9f80e2e53729275e7fa3d5044e60
git rev-parse HEAD
lean --version
lake exe cache get
python scripts/verify_task.py --input-integrity
python scripts/verify_task.py M-3 --closed
python scripts/verify_task.py M-1 --closed
python scripts/verify_task.py M-2 --closed
~~~

- `lake exe cache get` 下载锁定版本的 Mathlib 编译缓存。首次验收 M-3 会构建项目内的 B02、B06 及其他依赖。按顺序运行后两条命令可复用同一目录中的产物。
- `--input-integrity` 核对候选表和 14 包原始字节。`--closed` 构建闭合定理、核对完整类型并检查传递公理。三条命令均需成功退出，并分别为 `FivePointMonotone.Solutions.Main.m3`、`.m1`、`.m2` 输出 `Verified task type and transitive axioms for …`。允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。 [验收脚本](scripts/verify_task.py) · [Lean 审计命令](FivePointMonotone/Verification/TaskAudit.lean)
- 单独核对数值证明时，可运行 `python scripts/verify_task.py B02 --closed` 和 `python scripts/verify_task.py B06 --closed`。`python scripts/verify_task.py B02 --data --batch 1` 可用作一个包的原生数据复核，完整定理验收由前面的 `--closed` 命令完成。

### GitHub Actions 验证

1. 将本仓库 fork 到自己的 GitHub 账号。打开 fork 的 **Actions**，按页面提示启用工作流。
2. 选择 **Independent DLC verification**，点击 **Run workflow**，选择 fork 的 `main`。`parallel_jobs` 默认是 `7`，可选 `1`、`2`、`4`、`7`、`14`，表示最多同时使用的证书包 Runner 数。工作流按手动触发时选定的提交构建。 [独立验证工作流](.github/workflows/dlc-independent-verification.yml) · [GitHub 手动运行指南](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/manually-run-a-workflow)
3. 先核对证书字节和编译公共模块，再把 14 个包分派给独立 Runner。单个包在自己的 Runner 上顺序重放，使用一个 Lean 线程。汇总作业下载**本次运行**生成的产物，验证 B02、B06、三个分类定理和两个相图定理。独立验证依赖源码、仓库内的证书和 Mathlib 标准缓存。
4. 运行完成后检查 **Verify packet 01** 至 **Verify packet 14**，以及 **Audit B02, B06, classification and phase-diagram theorems**。最终作业应记录七个声明的类型与传递公理均通过。若只有部分作业失败，可用 **Re-run failed jobs** 保留通过的作业产物。 [GitHub 重跑作业指南](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/re-run-workflows-and-jobs)

### 耗时、内存和并行设置

| 口径 | 参考数据 |
| --- | --- |
| 本机完整冷验收 | 为首次构建预留数小时。统一优化前的一次干净云端复现完整通过三项主定理，总用时约 4 小时 57 分钟，可供估算。 [历史冷复现](https://github.com/Phat-137/Schwartz-5PointEnergyDLC/actions/runs/47870797595) |
| 统一版数值重放 | 共享依赖已编译时，14 包的单线程候选重放及包验收分别约 13–21 分钟，逐包耗时相加约 4 小时 16 分钟。这项统计包含 98 个几何模块和包入口。 [统一版计时产物](https://github.com/Phat-137/Schwartz-5PointEnergyDLC/actions/runs/48231608838/artifacts/16255068409) |
| 云端并行参考 | 上述基准以 7 个包并行，总计约 1 小时 43 分钟，含历史归档恢复、额外同机对照和 B02、B06 汇总。本页的新工作流还会从源码构建公共依赖和三个主定理，实际总用时以当次运行日志为准。 [统一版工作流记录](https://github.com/Phat-137/Schwartz-5PointEnergyDLC/actions/runs/48231608838) |
| 内存 | 统一版 98 个几何模块的单进程最高峰值 RSS 为 8.04 GiB，同机对照的最高值为 8.09 GiB。本机宜配备至少 16 GiB 内存，为操作系统、Lean 依赖与解包留出空间。公开 fork 使用的标准 `ubuntu-latest` Runner 配有 4 个 CPU 和 16 GB 内存。 [内存实测](https://github.com/Phat-137/Schwartz-5PointEnergyDLC/actions/runs/48231608838/artifacts/16255068409) · [GitHub Runner 规格](https://docs.github.com/en/actions/reference/runners/github-hosted-runners#standard-github-hosted-runners-for-public-repositories) |

并行优先分派到不同 Runner。同一台 16 GB Runner 每次只重放一个重型 Lean 模块。`parallel_jobs` 只控制并发 Runner 数，实际启动数量取决于账号并发额度和 GitHub 的排队情况。跑完后用构建日志里的 GNU `time` 记录核对各模块耗时和峰值 RSS。解包、下载和排队的时间另外看作业时间线。

## 项目归属

本项目是[超理论坛](https://chaoli.club/) **Lean Learning Meow 大语言模型众包形式化企划**的一部分。

<p>
  <img src="docs/assets/lean-learning-meow.png" alt="Lean Learning Meow" width="165">
  <a href="https://chaoli.club/"><img src="docs/assets/chaoli.png" alt="超理论坛" width="235"></a>
</p>
