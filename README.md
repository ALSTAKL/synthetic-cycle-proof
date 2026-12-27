# synthetic-cycle-proof
A GPT-assisted candidate proof of an open problem in OpenAI's synthetic arithmetic cohomology framework, with Lean formalization.

**Conditional Lean 4 proof · 简单环修正项的条件性证明**

This repository checks a reduction, including the direction of the quotient map and the limiting argument. It does not yet construct the arithmetic inputs to `cycle_formula`. The proposed evaluation for the arithmetic frame remains a research claim.

[中文证明与复核记录](Proof.md) · [Lean 证明](Cycle.lean) · [内核重检](Replay.lean) · [原问题](https://github.com/openai/math/blob/5fb5af031f96140e0879663415a68e2969072960/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486)

## 核心结论

设 $a,b,c$ 分别为有向边 $12,23,13$ 的有符号厚度，把 $p$ 平衡化为 $f_p(t,g)=e^{t/2}p(t,g)$。三角形的候选修正项为

$$
\chi(D)-\lambda\mathfrak m(D)=-2\lambda Q(f_a*f_b,f_c).
$$

$\mathfrak m$ 是加权匹配多项式。更长的简单环把前两条边替换成整条路径的有序卷积。这里只讨论没有非零谱弦的单个简单环及其退化情形。

## 验证范围

| Lean 声明 | 检查内容 | 需要另外给出的事实 |
| --- | --- | --- |
| [Slot.attach](Cycle.lean#L38) | 添加一割后仍为联合余核 | 宽角点的正合列及自然性 |
| [cone_compare](Cycle.lean#L87) | 从树到环的满射和欧拉长度上界 | 保护映射为零、次数界、长度对满射单调 |
| [boundary](Cycle.lean#L147) | 森林夹逼与无限谱和同时收敛 | 两端森林不等式、参数逐项收敛、可求和控制 |
| [cycle_formula](Cycle.lean#L222) | 由两种符号的有限差分得到等式 | `cubes` 中的几何分割与正插值数据，谱和可求和 |
| [triangle_mixed](Cycle.lean#L256) | 三角形的三重差分只剩两个质量乘积 | 每条边的能量仅随该边变化 |

主定理对抽象数据成立。程序没有从算术上同调的定义构造 `cubes`，也没有把具体 Artin 零点上的矩阵迹实例化为代码中的 `L`。这些对应关系在证明笔记中人工论证。项目含 AI 辅助推导，未经独立同行评审。

## 复现

使用 Lean 和 Mathlib v4.19.0，在项目根目录运行以下命令。最后一行适用于 Bash。

```bash
lake update
lake exe cache get
lake env lean -DwarningAsError=true -o Cycle.olean Cycle.lean
LEAN_PATH=. lake env lean --run Replay.lean
```

`Cycle.lean` 打印五个声明的公理依赖。预期只涉及 `propext`、`Classical.choice`、`Quot.sound` 的子集。重检脚本在仅导入依赖的环境中让同一 Lean 内核重放本模块的安全声明，并检查上述五个名称。它不验证外部数学前提，也不构成独立核验。

