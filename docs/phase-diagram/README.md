# 五点球面能量相图

本阶段有两个独立的后继结果，研究正半轴上的非恒定完全单调势。参数 \`a,b\` 沿用 DLC 的有序两深度定义，平方弦长势通过 \`pullbackPotential V\` 转换成内积势。

| 后继结果 | 数学结论 | 入口 |
| --- | --- | --- |
| 任意有限相共存 | 每个势的全等极小类有限且非空。任意正整数都能由显式的正权 Gaussian 和实现为相数。指定的分离矩形还支持多点联合实现，共存附近的相对能量给出局部坐标。 | [论文](papers/N相论文_统一尺度简化与Lean拆解.md) · [形式化指南](N相形式化指南.md) |
| 精确可实现域 | 给出两深度参数的精确实现条件、边界方程和端点刚性。可实现的非对角内部由双 Gaussian 唯一实现。删除区域的两个推论沿同一可行域路线继续证明。 | [论文](papers/可行域边界论文_重写与Lean拆解.md) · [形式化指南](可行域形式化指南.md) |

[任务索引与依赖](任务与依赖.md) · [本地进度页](../../site/index.html) · [参考论文与接口](接口核对.md)

## 独立验收

已有预设是 \`FivePointMonotone.Solutions.Main.m2 : FivePointMonotone.Main.PositiveHalfLineClassification\`。公共题面直接使用已有的 \`depthConfig\`、\`DepthDomain\`、\`IsMinimizer\`、\`Congruent\` 和 \`Foundation.depthEnergy\`。\`PhaseDiagram.Classification\` 是原类型的缩写。各个后继结果在各自的装配层代入 M-2。需要族内能量与球面能量的转换时，任务接口使用已有构型公式。 [分类接口](接口核对.md)

每个任务以登记的 Lean 类型独立验收。下游使用的数学结论写成命题参数，参与者可以从题面和指南直接开始。维护者验收时核对本任务声明的完整类型与传递公理，通过即登记。最终组装用已验收声明逐项填入这些参数。

\`\`\`sh
lake exe cache get
python scripts/verify_task.py --all-statements
python scripts/verify_task.py N01 --statement
python scripts/verify_task.py N01
python site/build_progress.py
\`\`\`

前三条检查工具链和题面。交付 N01 后，第四条验收它的数学证明。其他任务以自己的编号替换 N01。最后一条更新本地进度快照。

## 两个闭合定理

[Lean 入口](../../FivePointMonotone/Solutions/PhaseDiagram/Main.lean)中的 `arbitraryFinitePhases` 证明任意有限相共存的主结论，`exactRealizableDomain` 证明精确可实现域。两个声明分别具有原题面中的 `Phases.MainResult` 和 `Domain.ExactRealizableDomain` 类型，均直接接入已验收的分类定理 `m2`。

GitHub Actions 的 [Independent DLC verification](../../.github/workflows/dlc-independent-verification.yml) 从源码编译定理及其依赖，并核对这两个声明的完整类型与传递公理。

## 数值验证

任意有限相共存使用统一解析尺度估计，有限数值搜索集中在可行域结果。可行域的根包围、符号、有限区间比较与面积包围各以数学命题登记。搜索参数、区间细分、泰勒展开和证书数据列在实现指南与数值参考资料中，Lean 检查结论所需的见证。两个删除区域结论的数值任务单独登记。 [数值预研](数值参考.md)

## 开放认领

从任务卡进入原 Issue，核对认领后登记范围、模型精确版本和思考强度。登记后即可开工。按卡完成本地验收，再提交 PR 触发自动核验。维护者按开审时最新提交已通过的名单审阅，并在该轮结束时同步任务清单与网页。 [认领规则](../../CONTRIBUTING.md)

相图共 55 项，均已验收。 [任务及认领入口](任务与依赖.md)
