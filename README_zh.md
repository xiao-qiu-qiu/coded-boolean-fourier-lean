# 编码薄切片与循环布尔函数的一次 Fourier 和（Lean 4.36.0）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#验证摘要与诚实边界)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#验证摘要与诚实边界)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (8 页)](paper/coded_boolean_fourier_paper.pdf) · [中文译本 PDF (4 页)](paper/coded_boolean_fourier_paper_zh.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含一套**纯基于 Mathlib** 的无条件 **Lean 4.36.0** 形式化证明与自包含中英文论文：对**任意**次数预算 $d \ge 1$，在近线性维数 $n \le d^{1+10^{-12}}$ 上构造**奇性、全坐标循环不变**的布尔函数 $f : \{-1,1\}^n \to \{-1,1\}$，次数至多为 $d$，所有一次 Fourier 系数相等且为正，且和至少为 $d^{1/2+10^{-28}}/1024$；并给出任意 $1 \le j \le d$ 的高阶层推论。

---

## 核心定理

在独立均匀符号 $X \in \{-1,1\}^n$ 上记 $\widehat{f}(S) = \mathbb{E}[f(X)\prod_{i\in S}X_i]$，$S_j(f) = \sum_{|S|=j}\widehat{f}(S)$。

- **定理 1（`CodedBoolean.cyclic_boolean_fourier`）**：对每个整数 $d \ge 1$，存在 $1 \le n \le d^{1+10^{-12}}$ 与次数至多为 $d$ 的奇性全坐标循环不变布尔函数 $f$，满足 $\widehat{f}(\{1\}) = \cdots = \widehat{f}(\{n\}) > 0$ 且 $S_1(f) \ge d^{1/2+10^{-28}}/1024$。
- **推论 1（`CodedBoolean.cyclic_boolean_layer`）**：对每个 $1 \le j \le d$，存在同维数与同次数预算的循环布尔函数，低于 $j$ 层的系数全为零，第 $j$ 层非零系数相等且为正，且 $S_j(f) \ge ((d/j)^{1/2+10^{-28}}/2048)^j$。

核心技术创新：引入**汉明距离为 3 的双校验叶字编码**、**实际和薄切片**（消除分箱累积方差）以及 **35 位平衡循环项链选择器**，不将 OpenAI（2026-09-26）或 Towell 的成果作为黑箱，同时给出显式幂次增益、近线性维数、奇性与全坐标循环对称性。两条顶层定理均直接陈述在 `Fin n → Bool` 上，零自定义包装谓词。

---

## 离线一键内核复验（无需 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载无二进制跨平台内核包 `CodedBoolean-4.36.0-kernel.zip`（50.4 MB），解压后使用您本机的官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

成功标志：导出 SHA-256 为 `6937be547963c9cd2ac2fb8321faed34261d9db7e5dfd48edcf30b412434183c`（37,252 条定理），公理严格为 `{Classical.choice, Quot.sound, propext}`，输出 `Lean default kernel accepts the solution` 与 `leanchecker exit 0`。详细指南见 [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md)。

---

## 验证摘要与诚实边界

- **源码规模**：41 个纯 Mathlib 模块、717 条声明、559 条定理，零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`。
- **诚实边界**：针对 Gopalan–Servedio 一般布尔函数平方根次数界问题（非更强的多数函数变体）；显式指数未作最优调参，有限搜索不追求计算效率。

---

## AI 贡献声明与致谢

> 本研究通过人机协作完成。核心数学构造与 Lean 4 形式化**主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成**，纯基于 Mathlib。**Gemini 4 Neon**（Antigravity）协助完成了顶层声明与公理审计、跨平台复验包封装、中英文论文修订与仓库整理。人类作者负责选题、工作流编排、独立复验与学术诚信审核，并对公开发布的成果承担责任。

感谢 **Lean 4.36.0** 与 **Mathlib**（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。
