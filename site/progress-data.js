window.MONOTONE_PROGRESS = {
  "stamp": "2026-12-09T23:15+08:00",
  "groups": [
    {
      "id": "F",
      "title": "公共基础"
    },
    {
      "id": "RZ",
      "title": "Riesz 势"
    },
    {
      "id": "G",
      "title": "几何归约"
    },
    {
      "id": "B",
      "title": "弦序认证"
    },
    {
      "id": "M",
      "title": "主定理"
    },
    {
      "id": "PC",
      "title": "相图公共接口"
    },
    {
      "id": "NP",
      "title": "任意有限相共存"
    },
    {
      "id": "DN",
      "title": "可行域数值验证"
    },
    {
      "id": "DP",
      "title": "可行域解析与装配"
    }
  ],
  "tasks": [
    {
      "id": "F-1",
      "title": "公共构型、十条弦与两深度能量",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.CoreIdentities",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-1.md",
      "deps": [],
      "status": "complete"
    },
    {
      "id": "F-2",
      "title": "非负幂级数的严格性与逐矩能量比较",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.TaylorAndComparison",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-2.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 1,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/1"
    },
    {
      "id": "F-3",
      "title": "二至四阶矩的锐下界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.LowMomentBounds",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-3.md",
      "deps": [
        "F-11"
      ],
      "status": "complete",
      "issue": 2,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/2"
    },
    {
      "id": "F-4",
      "title": "五阶矩的锐下界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.FifthMomentBound",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-4.md",
      "deps": [
        "F-11"
      ],
      "status": "complete",
      "issue": 3,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/3"
    },
    {
      "id": "F-5",
      "title": "逐矩接触界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.ContactBounds",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-5.md",
      "deps": [
        "F-1",
        "F-2",
        "F-3"
      ],
      "status": "complete",
      "issue": 4,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/4"
    },
    {
      "id": "F-6",
      "title": "标准族、镜面类与全空间的极小值取得",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.MinimumAttainment",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-6.md",
      "deps": [
        "F-1",
        "F-2",
        "F-5"
      ],
      "status": "complete",
      "issue": 5,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/5"
    },
    {
      "id": "F-7",
      "title": "Gram 矩阵与全等",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.GramCongruence",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-7.md",
      "deps": [],
      "status": "complete",
      "issue": 6,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/6"
    },
    {
      "id": "F-8",
      "title": "对跖构型的锐能量比较",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.AntipodalMinimum",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-8.md",
      "deps": [
        "F-1",
        "F-7"
      ],
      "status": "complete",
      "issue": 7,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/7"
    },
    {
      "id": "F-9",
      "title": "绝对单调函数的 Taylor 展开",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.FiniteTaylorExpansion",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-9.md",
      "deps": [],
      "status": "complete",
      "issue": 8,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/8"
    },
    {
      "id": "F-10",
      "title": "正半轴完全单调势的严格 Taylor 系数",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.HalflineStrictTaylor",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-10.md",
      "deps": [
        "F-9"
      ],
      "status": "complete",
      "issue": 9,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/9"
    },
    {
      "id": "F-11",
      "title": "Gram 平方和证书的正确性与唯一等号",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.GramSOSSoundness",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-11.md",
      "deps": [
        "F-1",
        "F-7"
      ],
      "status": "complete",
      "issue": 10,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/10"
    },
    {
      "id": "F-12",
      "title": "负 Riesz 专用混合四次势",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.MixedKernelBound",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-12.md",
      "deps": [
        "F-11"
      ],
      "status": "complete",
      "issue": 11,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/11"
    },
    {
      "id": "F-13",
      "title": "六阶矩的锐下界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.SixthMomentBound",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-13.md",
      "deps": [
        "F-11"
      ],
      "status": "complete",
      "issue": 12,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/12"
    },
    {
      "id": "F-14",
      "title": "大圆上的五点接触界",
      "group": "F",
      "statement": "FivePointMonotone.Foundation.GreatCircleContact",
      "module": "FivePointMonotone.TaskStatements.Foundation",
      "card": "Tasks/Foundation/F-14.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 13,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/13"
    },
    {
      "id": "RZ-1",
      "title": "正指数极小构型的镜面对称",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.MirrorReduction",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-1.md",
      "deps": [
        "G-1",
        "G-2",
        "G-13"
      ],
      "status": "complete",
      "issue": 14,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/14"
    },
    {
      "id": "RZ-2",
      "title": "正指数存在性与两深度归约",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.PlanarReduction",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-2.md",
      "deps": [
        "F-1",
        "RZ-1",
        "G-2",
        "G-5"
      ],
      "status": "complete",
      "issue": 15,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/15"
    },
    {
      "id": "RZ-3",
      "title": "最优对角纬深与最优能量导数",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.OptimalDiagonal",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-3.md",
      "deps": [
        "RZ-10"
      ],
      "status": "complete",
      "issue": 16,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/16"
    },
    {
      "id": "RZ-4",
      "title": "小指数区间的严格极小比较",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.SmallExponents",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-4.md",
      "deps": [
        "F-1",
        "RZ-2",
        "RZ-3",
        "RZ-10",
        "RZ-11"
      ],
      "status": "complete",
      "issue": 17,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/17"
    },
    {
      "id": "RZ-5",
      "title": "临界区间的 Bernstein 比较与取等分类",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.CriticalComparison",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-5.md",
      "deps": [
        "RZ-3",
        "RZ-10",
        "RZ-13",
        "RZ-14"
      ],
      "status": "complete",
      "issue": 18,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/18"
    },
    {
      "id": "RZ-6",
      "title": "临界区间五个 Bernstein 系数的统一认证",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.CriticalBernsteinPositive",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-6.md",
      "deps": [],
      "status": "complete",
      "issue": 19,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/19"
    },
    {
      "id": "RZ-7",
      "title": "大指数的剩余区域下界与极小分类",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.LargeExponents",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-7.md",
      "deps": [
        "F-1",
        "RZ-2",
        "RZ-3",
        "RZ-10",
        "RZ-15"
      ],
      "status": "complete",
      "issue": 20,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/20"
    },
    {
      "id": "RZ-8",
      "title": "正指数相变与临界点并列构型",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.PositivePhaseTransition",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-8.md",
      "deps": [
        "F-1",
        "RZ-2",
        "RZ-3",
        "RZ-4",
        "RZ-5",
        "RZ-6",
        "RZ-7",
        "RZ-16"
      ],
      "status": "complete",
      "issue": 21,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/21"
    },
    {
      "id": "RZ-9",
      "title": "负指数势的积分表示与严格极小性",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.NegativePhaseTransition",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-9.md",
      "deps": [
        "F-1",
        "RZ-17"
      ],
      "status": "complete",
      "issue": 22,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/22"
    },
    {
      "id": "RZ-10",
      "title": "两深度能量的偏导与固定差值的强凸性",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.DepthDifferentialBounds",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-10.md",
      "deps": [],
      "status": "complete",
      "issue": 23,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/23"
    },
    {
      "id": "RZ-11",
      "title": "小指数差商的曲率估计与严格比较",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.SmallDividedDifference",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-11.md",
      "deps": [],
      "status": "complete",
      "issue": 24,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/24"
    },
    {
      "id": "RZ-12",
      "title": "重复节点 Hermite 递推与实余项",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.HermiteRemainderOn",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-12.md",
      "deps": [],
      "status": "complete",
      "issue": 25,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/25"
    },
    {
      "id": "RZ-13",
      "title": "临界参考曲线的能量下插值",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.CriticalReferenceEnergy",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-13.md",
      "deps": [
        "RZ-3",
        "RZ-10",
        "RZ-12"
      ],
      "status": "complete",
      "issue": 26,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/26"
    },
    {
      "id": "RZ-14",
      "title": "临界参考曲线的均值梯度双侧包围",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.CriticalReferenceGradient",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-14.md",
      "deps": [
        "RZ-3",
        "RZ-10",
        "RZ-12",
        "RZ-13"
      ],
      "status": "complete",
      "issue": 27,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/27"
    },
    {
      "id": "RZ-15",
      "title": "大指数窄条带的驻点排除",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.LargeStripStationaryExclusion",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-15.md",
      "deps": [
        "RZ-10"
      ],
      "status": "complete",
      "issue": 28,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/28"
    },
    {
      "id": "RZ-16",
      "title": "相变指数两端的有理幂证书",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.PhaseEndpointSigns",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-16.md",
      "deps": [
        "RZ-3"
      ],
      "status": "complete",
      "issue": 29,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/29"
    },
    {
      "id": "RZ-17",
      "title": "有理核的唯一极小构型",
      "group": "RZ",
      "statement": "FivePointMonotone.Riesz.RationalKernelMinimum",
      "module": "FivePointMonotone.TaskStatements.Riesz",
      "card": "Tasks/Riesz/RZ-17.md",
      "deps": [
        "F-1",
        "F-3",
        "F-12"
      ],
      "status": "complete",
      "issue": 30,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/30"
    },
    {
      "id": "G-1",
      "title": "驻点应力的负方向与三维满张成",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.StationaryRank",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-1.md",
      "deps": [
        "F-1",
        "G-13"
      ],
      "status": "complete",
      "issue": 31,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/31"
    },
    {
      "id": "G-2",
      "title": "正重心与秩二应力分解",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.StressDecomposition",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-2.md",
      "deps": [
        "F-1",
        "G-1",
        "G-13"
      ],
      "status": "complete",
      "issue": 32,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/32"
    },
    {
      "id": "G-3",
      "title": "居中三角形的正重心与三次参数恒等式",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CenteredTriangleParameters",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-3.md",
      "deps": [],
      "status": "complete",
      "issue": 33,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/33"
    },
    {
      "id": "G-4",
      "title": "三条固定边的等腰能量比较",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.TriangleEdgeComparison",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-4.md",
      "deps": [
        "F-7",
        "G-3",
        "G-15",
        "G-16"
      ],
      "status": "complete",
      "issue": 34,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/34"
    },
    {
      "id": "G-5",
      "title": "圆心位于三角形内或边界时的镜像归约",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CenteredTriangleReduction",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-5.md",
      "deps": [
        "F-1",
        "F-8",
        "G-3",
        "G-4",
        "G-14",
        "G-17"
      ],
      "status": "complete",
      "issue": 35,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/35"
    },
    {
      "id": "G-6",
      "title": "一固定点镜面的正四棱锥归约",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.OneFixedReduction",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-6.md",
      "deps": [
        "F-1",
        "F-2"
      ],
      "status": "complete",
      "issue": 36,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/36"
    },
    {
      "id": "G-7",
      "title": "开半圆坐标和偏离弧中点时的排除",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.OpenSemicircleExclusion",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-7.md",
      "deps": [
        "F-1",
        "G-14",
        "G-18"
      ],
      "status": "complete",
      "issue": 37,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/37"
    },
    {
      "id": "G-8",
      "title": "镜面与全部正交对称构型分类",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.SymmetricClassification",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-8.md",
      "deps": [
        "F-1",
        "F-2",
        "F-3",
        "F-5",
        "F-6",
        "F-8",
        "F-14",
        "G-5",
        "G-6",
        "G-7",
        "G-19"
      ],
      "status": "complete",
      "issue": 38,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/38"
    },
    {
      "id": "G-9",
      "title": "三点平面的镜面对称能量比较",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.ThreePointPlaneComparison",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-9.md",
      "deps": [
        "F-1",
        "F-2",
        "G-8"
      ],
      "status": "complete",
      "issue": 39,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/39"
    },
    {
      "id": "G-10",
      "title": "Gale 比值排序与二十条严格内积关系",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.GaleOrdering",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-10.md",
      "deps": [
        "F-1",
        "F-2",
        "F-8",
        "G-1",
        "G-2",
        "G-9",
        "G-13",
        "G-20",
        "G-21",
        "G-12"
      ],
      "status": "complete",
      "issue": 40,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/40"
    },
    {
      "id": "G-11",
      "title": "Gale 平面行和应力列方程",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.GaleLinearIdentities",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-11.md",
      "deps": [
        "G-9"
      ],
      "status": "complete",
      "issue": 41,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/41"
    },
    {
      "id": "G-12",
      "title": "等长邻边筛选与 Gram 自同构排除",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.EqualNeighborScreen",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-12.md",
      "deps": [
        "F-1",
        "F-2",
        "F-6",
        "F-7",
        "G-8",
        "G-20"
      ],
      "status": "complete",
      "issue": 42,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/42"
    },
    {
      "id": "G-13",
      "title": "球面切向驻点方程与应力列核",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.SphereStationarity",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-13.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 43,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/43"
    },
    {
      "id": "G-14",
      "title": "三固定点镜面的中点严格凸性",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.MirrorMidpointAnalysis",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-14.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 44,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/44"
    },
    {
      "id": "G-15",
      "title": "固定三角形参数区间与连续三次根分支",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CenteredTriangleBranches",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-15.md",
      "deps": [
        "G-3"
      ],
      "status": "complete",
      "issue": 45,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/45"
    },
    {
      "id": "G-16",
      "title": "三次根和的导数与严格单调性",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CubicRootSumComparison",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-16.md",
      "deps": [],
      "status": "complete",
      "issue": 46,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/46"
    },
    {
      "id": "G-17",
      "title": "等腰最优中点与七条镜像边下界",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.MirrorPairComparison",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-17.md",
      "deps": [
        "G-3",
        "G-14",
        "G-15",
        "G-16"
      ],
      "status": "complete",
      "issue": 47,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/47"
    },
    {
      "id": "G-18",
      "title": "弧中点三固定点情形的两种严格降能变换",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.CenteredOpenArcDescent",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-18.md",
      "deps": [
        "F-1",
        "G-14"
      ],
      "status": "complete",
      "issue": 48,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/48"
    },
    {
      "id": "G-19",
      "title": "五点正交稳定子的镜面与半转归约",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.OrthogonalStabilizerReduction",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-19.md",
      "deps": [
        "F-1"
      ],
      "status": "complete",
      "issue": 49,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/49"
    },
    {
      "id": "G-20",
      "title": "垂直平分大圆的两侧条件",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.BisectorSeparation",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-20.md",
      "deps": [
        "F-1",
        "F-2",
        "G-8"
      ],
      "status": "complete",
      "issue": 50,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/50"
    },
    {
      "id": "G-21",
      "title": "正 Plücker 坐标与互补行列式",
      "group": "G",
      "statement": "FivePointMonotone.Geometry.GaleCofactorIdentities",
      "module": "FivePointMonotone.TaskStatements.Geometry",
      "card": "Tasks/Geometry/G-21.md",
      "deps": [],
      "status": "complete",
      "issue": 51,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/51"
    },
    {
      "id": "B01",
      "title": "完备枚举与规范弦序表",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.EnumerationComplete",
      "module": "FivePointMonotone.TaskStatements.Orders",
      "card": "Tasks/Orders/B01.md",
      "deps": [],
      "status": "complete",
      "issue": 52,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/52"
    },
    {
      "id": "B02",
      "title": "全部固定弦序证书的接受定理",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.AllBatchesAccepted",
      "module": "FivePointMonotone.TaskStatements.Coverage",
      "card": "Tasks/Orders/B02.md",
      "deps": [],
      "status": "complete",
      "numeric": {
        "witnesses": 1731,
        "claims": 15850
      },
      "issue": 53,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/53",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/53#issuecomment-7466898315"
    },
    {
      "id": "B03",
      "title": "族外极小者产生保留弦序",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.GeometricAdmissibility",
      "module": "FivePointMonotone.TaskStatements.Lifts",
      "card": "Tasks/Orders/B03.md",
      "deps": [
        "F-1",
        "F-2",
        "F-8",
        "G-10",
        "G-12",
        "G-13"
      ],
      "status": "complete",
      "issue": 54,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/54"
    },
    {
      "id": "B04",
      "title": "二因子约束由真实构型满足",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.TwoFactorLift",
      "module": "FivePointMonotone.TaskStatements.Lifts",
      "card": "Tasks/Orders/B04.md",
      "deps": [
        "F-1",
        "F-4",
        "F-5",
        "F-13",
        "G-11"
      ],
      "status": "complete",
      "issue": 55,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/55"
    },
    {
      "id": "B07",
      "title": "弦序的距离与边力增量展开",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.PrefixExpansion",
      "module": "FivePointMonotone.TaskStatements.Lifts",
      "card": "Tasks/Orders/B07.md",
      "deps": [],
      "status": "complete",
      "issue": 56,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/56"
    },
    {
      "id": "B08",
      "title": "三因子约束及强化行由真实构型满足",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.ThreeFactorLift",
      "module": "FivePointMonotone.TaskStatements.Lifts",
      "card": "Tasks/Orders/B08.md",
      "deps": [
        "F-1",
        "F-2",
        "F-4",
        "F-5",
        "F-13",
        "G-11",
        "G-12"
      ],
      "status": "complete",
      "issue": 57,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/57"
    },
    {
      "id": "B05",
      "title": "整数重放的通用正确性",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.ReplaySound",
      "module": "FivePointMonotone.TaskStatements.Orders",
      "card": "Tasks/Orders/B05.md",
      "deps": [],
      "status": "complete",
      "issue": 58,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/58"
    },
    {
      "id": "B06",
      "title": "合并证书与全弦序覆盖",
      "group": "B",
      "statement": "FivePointMonotone.OrderCertificate.CoverageComplete",
      "module": "FivePointMonotone.TaskStatements.Coverage",
      "card": "Tasks/Orders/B06.md",
      "deps": [
        "B01",
        "B02"
      ],
      "status": "complete",
      "issue": 59,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/59",
      "claimedBy": "qq290637843",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/59#issuecomment-7466562169"
    },
    {
      "id": "M-1",
      "title": "有限区间完全单调势主定理",
      "group": "M",
      "statement": "FivePointMonotone.Main.FiniteIntervalClassification",
      "module": "FivePointMonotone.TaskStatements.Main",
      "card": "Tasks/Main/M-1.md",
      "deps": [
        "F-1",
        "F-2",
        "F-3",
        "F-4",
        "F-13",
        "F-9",
        "M-3"
      ],
      "status": "complete",
      "issue": 60,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/60",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/60#issuecomment-7465623888"
    },
    {
      "id": "M-2",
      "title": "整个正半轴上的完全单调势推论",
      "group": "M",
      "statement": "FivePointMonotone.Main.PositiveHalfLineClassification",
      "module": "FivePointMonotone.TaskStatements.Main",
      "card": "Tasks/Main/M-2.md",
      "deps": [
        "F-10",
        "M-3"
      ],
      "status": "complete",
      "issue": 61,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/61",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/61#issuecomment-7465675459"
    },
    {
      "id": "M-3",
      "title": "高阶势的族外排除与全部极小构型",
      "group": "M",
      "statement": "FivePointMonotone.Main.HighMinimumReduction",
      "module": "FivePointMonotone.TaskStatements.Main",
      "card": "Tasks/Main/M-3.md",
      "deps": [
        "F-1",
        "F-2",
        "F-4",
        "F-6",
        "F-8",
        "F-13",
        "G-8",
        "B03",
        "B04",
        "B05",
        "B06",
        "B07",
        "B08"
      ],
      "status": "complete",
      "issue": 62,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/62",
      "claimedBy": "dtq1997",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/62#issuecomment-7465560016"
    },
    {
      "id": "N01",
      "title": "两深度参数的全等辨识",
      "group": "PC",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n01Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N01.md",
      "deps": [],
      "status": "complete",
      "issue": 134,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/134"
    },
    {
      "id": "N02",
      "title": "半轴完全单调势的解析性",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n02Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N02.md",
      "deps": [
        "F-9",
        "F-10"
      ],
      "status": "complete",
      "issue": 135,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/135"
    },
    {
      "id": "N03",
      "title": "逐坐标极小曲线",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n03Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N03.md",
      "deps": [
        "N02"
      ],
      "status": "complete",
      "issue": 136,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/136"
    },
    {
      "id": "N04",
      "title": "极小曲线的解析延拓",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n04Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N04.md",
      "deps": [
        "N02",
        "N03"
      ],
      "status": "statement",
      "issue": 137,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/137"
    },
    {
      "id": "N05",
      "title": "固定势的极小全等类有限",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n05Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N05.md",
      "deps": [
        "N01",
        "N02",
        "N03",
        "N04",
        "M-2"
      ],
      "status": "complete",
      "issue": 138,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/138"
    },
    {
      "id": "N06",
      "title": "统一尺度与指数估计",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n06Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N06.md",
      "deps": [],
      "status": "claimed",
      "issue": 139,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/139",
      "claimedBy": "hermione-evans",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/139#issuecomment-7555276914"
    },
    {
      "id": "N07",
      "title": "分离区域上的能量比较",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n07Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N07.md",
      "deps": [
        "N06"
      ],
      "status": "statement",
      "issue": 140,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/140"
    },
    {
      "id": "N08",
      "title": "受限极小点的缩放定位",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n08Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N08.md",
      "deps": [
        "N06",
        "N07"
      ],
      "status": "statement",
      "issue": 141,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/141"
    },
    {
      "id": "N09",
      "title": "各区域唯一非退化极小点",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n09Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N09.md",
      "deps": [
        "N06",
        "N07",
        "N08"
      ],
      "status": "statement",
      "issue": 142,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/142"
    },
    {
      "id": "N10",
      "title": "相邻能量差的有限增量估计",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n10Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N10.md",
      "deps": [
        "N06",
        "N09"
      ],
      "status": "statement",
      "issue": 143,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/143"
    },
    {
      "id": "N11",
      "title": "唯一调平权重与迭代收敛",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n11Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N11.md",
      "deps": [
        "N06",
        "N07",
        "N09",
        "N10"
      ],
      "status": "complete",
      "issue": 144,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/144"
    },
    {
      "id": "N12",
      "title": "任意有限相数的精确构造",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n12Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N12.md",
      "deps": [
        "N01",
        "N06",
        "N07",
        "N08",
        "N09",
        "N10",
        "N11",
        "M-2"
      ],
      "status": "complete",
      "issue": 145,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/145"
    },
    {
      "id": "N13T",
      "title": "有限维闭盒的端面零点定理",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n13tSpec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N13T.md",
      "deps": [],
      "status": "statement",
      "issue": 146,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/146"
    },
    {
      "id": "N13",
      "title": "目标深度的精确联合实现",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n13Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N13.md",
      "deps": [
        "N06",
        "N07",
        "N08",
        "N09",
        "N10",
        "N11",
        "N12",
        "N13T"
      ],
      "status": "claimed",
      "issue": 147,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/147",
      "claimedBy": "hermione-evans",
      "claimUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/147#issuecomment-7555300147"
    },
    {
      "id": "N14",
      "title": "相对能量的解析坐标与余维",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.n14Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/N14.md",
      "deps": [
        "N06",
        "N07",
        "N08",
        "N09",
        "N10",
        "N11"
      ],
      "status": "statement",
      "issue": 148,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/148"
    },
    {
      "id": "NA",
      "title": "多相后续主定理组装",
      "group": "NP",
      "statement": "FivePointMonotone.PhaseDiagram.Phases.assembleSpec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Phases",
      "card": "Tasks/PhaseDiagram/NA.md",
      "deps": [
        "N01",
        "N02",
        "N03",
        "N04",
        "N05",
        "N06",
        "N07",
        "N08",
        "N09",
        "N10",
        "N11",
        "N12",
        "N13T",
        "N13",
        "N14",
        "M-2"
      ],
      "status": "complete"
    },
    {
      "id": "PD-A01",
      "title": "球面分类与有序参数",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a01Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A01.md",
      "deps": [
        "N01",
        "F-1",
        "M-2"
      ],
      "status": "complete",
      "issue": 149,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/149"
    },
    {
      "id": "PD-A02",
      "title": "完全单调势的 Gaussian 谱",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a02Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A02.md",
      "deps": [],
      "status": "statement",
      "issue": 150,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/150"
    },
    {
      "id": "PD-A03",
      "title": "几何驻点与谱消项",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a03Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A03.md",
      "deps": [
        "PD-A02"
      ],
      "status": "statement",
      "issue": 151,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/151"
    },
    {
      "id": "PD-A04",
      "title": "幂级数与指数多项式的零点",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a04Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A04.md",
      "deps": [],
      "status": "statement",
      "issue": 152,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/152"
    },
    {
      "id": "PD-A05",
      "title": "低阶矩与混合谱的系数约束",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a05Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A05.md",
      "deps": [
        "PD-A02"
      ],
      "status": "statement",
      "issue": 153,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/153"
    },
    {
      "id": "PD-A06",
      "title": "移位矩差商与展开",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a06Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A06.md",
      "deps": [],
      "status": "complete",
      "issue": 154,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/154"
    },
    {
      "id": "PD-A07",
      "title": "临界支撑与不等深矩形排除",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a07Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A07.md",
      "deps": [
        "PD-A04",
        "PD-A06",
        "PD-N01",
        "PD-N03"
      ],
      "status": "statement",
      "issue": 155,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/155"
    },
    {
      "id": "PD-A08",
      "title": "最大浅层深度与乘积界",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a08Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A08.md",
      "deps": [
        "PD-A02",
        "PD-A03",
        "PD-A05",
        "PD-A07",
        "PD-N02"
      ],
      "status": "statement",
      "issue": 156,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/156"
    },
    {
      "id": "PD-A09",
      "title": "固定乘积唯一极小与软指数",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a09Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A09.md",
      "deps": [
        "PD-A04"
      ],
      "status": "statement",
      "issue": 157,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/157"
    },
    {
      "id": "PD-A10",
      "title": "连续边界根弧与外侧支撑",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a10Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A10.md",
      "deps": [
        "PD-A04",
        "PD-A05",
        "PD-A06",
        "PD-A07",
        "PD-A09",
        "PD-N04",
        "PD-N05",
        "PD-N06",
        "PD-N07"
      ],
      "status": "statement",
      "issue": 158,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/158"
    },
    {
      "id": "PD-A11",
      "title": "乘积约束内的唯一全局极小",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a11Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A11.md",
      "deps": [
        "PD-A09",
        "PD-A10"
      ],
      "status": "statement",
      "issue": 159,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/159"
    },
    {
      "id": "PD-A12",
      "title": "紧闭域的双 Gaussian 构造",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a12Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A12.md",
      "deps": [],
      "status": "statement",
      "issue": 160,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/160"
    },
    {
      "id": "PD-A13",
      "title": "单 Gaussian 相变与内部实现",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a13Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A13.md",
      "deps": [
        "PD-A01",
        "PD-A02",
        "PD-A03",
        "PD-A08",
        "PD-A09",
        "PD-A10",
        "PD-A11",
        "PD-A12",
        "PD-N01"
      ],
      "status": "statement",
      "issue": 161,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/161"
    },
    {
      "id": "PD-A14",
      "title": "精确可实现域",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a14Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A14.md",
      "deps": [
        "PD-A01",
        "PD-A08",
        "PD-A09",
        "PD-A10",
        "PD-A11",
        "PD-A13",
        "PD-N01",
        "PD-N03"
      ],
      "status": "complete",
      "issue": 162,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/162"
    },
    {
      "id": "PD-A15",
      "title": "正方锥稳定性上界",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a15Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A15.md",
      "deps": [
        "PD-A02",
        "PD-A03",
        "PD-N08"
      ],
      "status": "statement",
      "issue": 163,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/163"
    },
    {
      "id": "PD-A16",
      "title": "删除区域严格嵌套",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a16Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A16.md",
      "deps": [
        "PD-A03",
        "PD-A15",
        "PD-N09",
        "PD-N10"
      ],
      "status": "statement",
      "issue": 164,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/164"
    },
    {
      "id": "PD-A17",
      "title": "闭域内部正方锥及非对角逼近",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a17Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A17.md",
      "deps": [
        "PD-A09",
        "PD-A12",
        "PD-A14",
        "PD-A16",
        "PD-A15"
      ],
      "status": "statement",
      "issue": 165,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/165"
    },
    {
      "id": "PD-A18",
      "title": "谱紧性与极限比较",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a18Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A18.md",
      "deps": [
        "PD-A02"
      ],
      "status": "statement",
      "issue": 166,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/166"
    },
    {
      "id": "PD-A19",
      "title": "五个符号块的积分零点数",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a19Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A19.md",
      "deps": [],
      "status": "statement",
      "issue": 167,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/167"
    },
    {
      "id": "PD-A20",
      "title": "次水平集的等能比较传递",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a20Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A20.md",
      "deps": [],
      "status": "complete",
      "issue": 168,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/168"
    },
    {
      "id": "PD-A21",
      "title": "两个必要删除集",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a21Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A21.md",
      "deps": [
        "PD-A03",
        "PD-A04",
        "PD-A09",
        "PD-A18",
        "PD-A19",
        "PD-A20",
        "PD-N11",
        "PD-N12",
        "PD-N13",
        "PD-N14"
      ],
      "status": "statement",
      "issue": 169,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/169"
    },
    {
      "id": "PD-A22",
      "title": "自然删除的集合最小性",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a22Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A22.md",
      "deps": [
        "PD-A03",
        "PD-A09",
        "PD-A13",
        "PD-A14",
        "PD-A15",
        "PD-A17",
        "PD-A21",
        "PD-N08"
      ],
      "status": "statement",
      "issue": 170,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/170"
    },
    {
      "id": "PD-A23",
      "title": "固定外端点的面积下确界",
      "group": "DP",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.a23Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-A23.md",
      "deps": [
        "PD-A13",
        "PD-A14",
        "PD-A16",
        "PD-A17",
        "PD-A21",
        "PD-A22",
        "PD-A15"
      ],
      "status": "statement",
      "issue": 171,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/171"
    },
    {
      "id": "PD-N01",
      "title": "正方锥临界根与有限支撑符号",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n01Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N01.md",
      "deps": [],
      "status": "statement",
      "issue": 172,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/172"
    },
    {
      "id": "PD-N02",
      "title": "薄域上的十二个矩不等式",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n02Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N02.md",
      "deps": [],
      "status": "complete",
      "issue": 173,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/173"
    },
    {
      "id": "PD-N03",
      "title": "对角临界根与有限偏导正性",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n03Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N03.md",
      "deps": [],
      "status": "statement",
      "issue": 174,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/174"
    },
    {
      "id": "PD-N04",
      "title": "对角端的边界根弧",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n04Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N04.md",
      "deps": [
        "PD-N03"
      ],
      "status": "statement",
      "issue": 175,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/175"
    },
    {
      "id": "PD-N05",
      "title": "中段的边界根弧",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n05Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N05.md",
      "deps": [
        "PD-N03"
      ],
      "status": "statement",
      "issue": 176,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/176"
    },
    {
      "id": "PD-N06",
      "title": "上段的边界根弧",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n06Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N06.md",
      "deps": [
        "PD-N03"
      ],
      "status": "statement",
      "issue": 177,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/177"
    },
    {
      "id": "PD-N07",
      "title": "三角双锥端的边界根弧",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n07Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N07.md",
      "deps": [
        "PD-N03"
      ],
      "status": "statement",
      "issue": 178,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/178"
    },
    {
      "id": "PD-N08",
      "title": "稳定临界根与支撑符号",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n08Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N08.md",
      "deps": [],
      "status": "statement",
      "issue": 179,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/179"
    },
    {
      "id": "PD-N09",
      "title": "对角邻域的嵌套导数",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n09Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N09.md",
      "deps": [
        "PD-N03",
        "PD-A15"
      ],
      "status": "statement",
      "issue": 180,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/180"
    },
    {
      "id": "PD-N10",
      "title": "余域的嵌套导数",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n10Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N10.md",
      "deps": [
        "PD-N03",
        "PD-A15"
      ],
      "status": "statement",
      "issue": 181,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/181"
    },
    {
      "id": "PD-N11",
      "title": "外端点精确窄包围",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n11Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N11.md",
      "deps": [
        "PD-N01",
        "PD-A15"
      ],
      "status": "statement",
      "issue": 182,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/182"
    },
    {
      "id": "PD-N12",
      "title": "对角邻域的径向等能三符号",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n12Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N12.md",
      "deps": [
        "PD-N01",
        "PD-A15"
      ],
      "status": "statement",
      "issue": 183,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/183"
    },
    {
      "id": "PD-N13",
      "title": "余域的径向等能三符号",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n13Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N13.md",
      "deps": [
        "PD-N01",
        "PD-N08"
      ],
      "status": "statement",
      "issue": 184,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/184"
    },
    {
      "id": "PD-N14",
      "title": "原最大深度软势的有限支撑符号",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n14Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N14.md",
      "deps": [
        "PD-N01",
        "PD-A15"
      ],
      "status": "statement",
      "issue": 185,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/185"
    },
    {
      "id": "PD-N15",
      "title": "自然删除面积有理包围",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n15Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N15.md",
      "deps": [
        "PD-N08"
      ],
      "status": "statement",
      "issue": 186,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/186"
    },
    {
      "id": "PD-N16",
      "title": "外端点删除面积有理包围",
      "group": "DN",
      "statement": "FivePointMonotone.PhaseDiagram.Domain.n16Spec",
      "module": "FivePointMonotone.TaskStatements.PhaseDiagram.Domain",
      "card": "Tasks/PhaseDiagram/PD-N16.md",
      "deps": [
        "PD-N01",
        "PD-A15"
      ],
      "status": "statement",
      "issue": 187,
      "issueUrl": "https://github.com/Phat-137/Schwartz-5PointEnergyDLC/issues/187"
    }
  ],
  "contributors": [
    {
      "login": "Phat-137",
      "leanLines": 2130,
      "isHost": true,
      "profileUrl": "https://github.com/Phat-137",
      "avatarUrl": "https://avatars.githubusercontent.com/u/59987735?v=4"
    },
    {
      "login": "Fenyutanchan",
      "leanLines": 6192,
      "isHost": false,
      "profileUrl": "https://github.com/Fenyutanchan",
      "avatarUrl": "https://avatars.githubusercontent.com/u/32387646?v=4"
    },
    {
      "login": "dtq1997",
      "leanLines": 25893,
      "isHost": false,
      "profileUrl": "https://github.com/dtq1997",
      "avatarUrl": "https://avatars.githubusercontent.com/u/33800880?v=4"
    },
    {
      "login": "qq290637843",
      "leanLines": 37553,
      "isHost": false,
      "profileUrl": "https://github.com/qq290637843",
      "avatarUrl": "https://avatars.githubusercontent.com/u/52362189?v=4"
    },
    {
      "login": "DivergentNonsense",
      "leanLines": 6047,
      "isHost": false,
      "profileUrl": "https://github.com/DivergentNonsense",
      "avatarUrl": "https://avatars.githubusercontent.com/u/40524687?v=4"
    },
    {
      "login": "txia36079-bot",
      "leanLines": 734,
      "isHost": false,
      "profileUrl": "https://github.com/txia36079-bot",
      "avatarUrl": "https://avatars.githubusercontent.com/u/363140730?v=4"
    },
    {
      "login": "qxli2333",
      "leanLines": 535,
      "isHost": false,
      "profileUrl": "https://github.com/qxli2333",
      "avatarUrl": "https://avatars.githubusercontent.com/u/96010869?v=4"
    },
    {
      "login": "Huasushis",
      "leanLines": 93,
      "isHost": false,
      "profileUrl": "https://github.com/Huasushis",
      "avatarUrl": "https://avatars.githubusercontent.com/u/87814384?v=4"
    },
    {
      "login": "hermione-evans",
      "leanLines": 1235,
      "isHost": false,
      "profileUrl": "https://github.com/hermione-evans",
      "avatarUrl": "https://avatars.githubusercontent.com/u/28975019?v=4"
    }
  ],
  "sourceCount": 78
};
