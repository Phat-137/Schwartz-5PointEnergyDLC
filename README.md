# 五点完全单调势众包项目

项目形式化单位球面上五个互异点的能量极小构型。一般势按 Taylor 系数分为常数、一次、二至六阶非仿射和含七阶以上正系数四种情形。高阶势的极小构型归入正交两深度族，并保留所有取等的深度对。另设 Riesz 势的相变与负指数分支。

[修订版数学论文](docs/五点完全单调势_数学论文_修订版.md)给出主结果与数学证明。[自包含形式化说明](docs/自包含形式化说明.md)保留任务卡使用的原编号和形式化细节。原稿的 78 个编号证明节由任务清单逐项覆盖，B02 的弦序证书按 14 包逐包核验。[证明节与任务对应](docs/证明节与任务对应.md)

## 项目入口

- [结项说明](docs/结项说明.md)
- [独立重放验证](#独立重放验证)
- [任务清单与任务卡](TASKS.md)
- [GitHub 任务记录](https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues?q=is%3Aissue+label%3A%E4%BC%97%E5%8C%85%E4%BB%BB%E5%8A%A1)
- [原 50 项工作量复核与拆分依据](docs/任务工作量复核.md)
- [认领、模型登记和验收](CONTRIBUTING.md)
- [本地进度页](site/index.html)
- [公开进度页](https://phat-137.github.io/Schwartz-5PointEnergyDLC/)
- [数值实现与复核](reference/numerics/README.md)
- [弦序证书的数学准备、搜索与 Lean 验收](docs/弦序数值证书实现与优化.md)
- [F-1 本地认领验收](F-1本地认领验收.md)
- [弦序基准与分包依据](本地弦序重放与分包.md)

每张任务卡提供命题的真实 Lean 文件、目标声明、直接依赖、数学输入输出、形式化指南和验收命令。Riesz 临界区间保持 RZ-6 一个任务。既有整数见证和 Riesz 包围均可本地复用。

## 认领与实现

**本轮众包认领已经结束，63 项任务均已验收。** 原任务卡、Issue、认领记录和 PR 供查阅。[任务记录](TASKS.md) · [原认领与验收流程](CONTRIBUTING.md)

## 独立重放验证

安装 Git、Python 3.9 或更新版本与 Lean 的 Elan 工具链管理器。在一个新目录克隆仓库并检出固定的证明版本。仓库的 `lean-toolchain` 指定 Lean 4.36.0，`lake-manifest.json` 锁定 Mathlib 和其他依赖。若系统的 Python 命令为 `python3`，请相应替换下列命令中的 `python`。

~~~sh
git clone https://github.com/Phat-137/Schwartz-5PointEnergyDLC.git
cd Schwartz-5PointEnergyDLC
git checkout --detach b16602067b54889d656004d305b8718b846ad15f
lean --version
lake exe cache get
python scripts/verify_task.py --input-integrity
python scripts/verify_task.py M-3 --closed
python scripts/verify_task.py M-1 --closed
python scripts/verify_task.py M-2 --closed
~~~

`--input-integrity` 核对候选表和 14 包证书的原始字节。随后，`--closed` 从 Lean 源码构建各定理及其依赖，核对声明的完整类型，并检查传递公理。验收脚本允许 Lean 的三项标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。首次编译 M‑3 会连同 B02、B06 的证书证明一起构建，耗时取决于机器和缓存。三条命令在同一检出目录依次运行，可以复用已编译的依赖。 [验收脚本](scripts/verify_task.py) · [Lean 验收命令](FivePointMonotone/Verification/TaskAudit.lean)

复核时，在独立检出目录按上述顺序执行，并记录实际提交 SHA、Lean 版本、每条命令的退出状态和日志。要求三条定理命令均退出成功，且分别输出 `Verified task type and transitive axioms for …`，声明名应为 `FivePointMonotone.Solutions.Main.m3`、`FivePointMonotone.Solutions.Main.m1` 和 `FivePointMonotone.Solutions.Main.m2`。有步骤失败时，报告首个失败的命令及完整错误信息。

[结项说明](docs/结项说明.md)列出三个声明的完整类型、数学结论和已有的 GitHub Actions 验收链接。

## 项目归属

本项目是[超理论坛](https://chaoli.club/) **Lean Learning Meow 大语言模型众包形式化企划**的一部分。

<p>
  <img src="docs/assets/lean-learning-meow.png" alt="Lean Learning Meow" width="165">
  <a href="https://chaoli.club/"><img src="docs/assets/chaoli.png" alt="超理论坛" width="235"></a>
</p>
