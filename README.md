# Unbounded logarithmic time-shift return ratios for centered integer random walks

即使整数随机游走的步长独立同分布、均值为零、一阶绝对矩有限且格距为一，提前约对数步数也能使回零概率之比沿子序列任意大。取零空间位移和 `floor(log n)` 时间位移，即反驳了 MathOverflow 511513 的全称断言。构造还能适应任一预先指定的趋于无穷、最终不超过当前步数的时间位移。[中文论文](pdf/report-zh.pdf) · [English paper](pdf/paper.pdf) · [原题](https://mathoverflow.net/questions/511513)

步长零和正一各给一份未归一化权重；第 j 个远负跳给权重 2⁻ʲ/aⱼ。每个有限截断仍有正漂移，回零概率随步数指数下降。找到一个反向概率比很大的时刻后，把下一种负跳的幅度取得比该时刻更大。由于每个正跳最多一格，后来添加的负跳无法参与已选时刻的回零路径。完整分布恰好中心化，且保留了全部见证时刻。[详细推导](proof.md)

单文件 Lean 证明与站方既有题面逐项对应。原声明保留 @OriRune 在 #124389 中的署名。本次反例在 Lean 4.33.1 的固定 mathlib 上编译，公理清单只有标准的 propext、Classical.choice、Quot.sound。按单文件格式提交的官方 PR 为 #180273。[完整 Lean 源码](proofs/mo-511513.lean) · [内核审计](kernel-audit.txt) · [查新记录](priority-audit.md) · [官方投稿](https://github.com/lefttosolve2/open-math-agents/pull/180273)
