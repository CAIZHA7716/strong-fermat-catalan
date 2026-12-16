# 强费马–卡塔兰猜想的一个条件证明

[论文 PDF](review/ATG-Fermat.pdf) · [TeX 源稿](review/ATG-Fermat.tex) · [Lean 主定理](review/bridge/OpenAIUniform.lean#L139-L142) · [逐项复核](REVIEW.md) · [English](README.md)

**研究稿第 5 版 · 2026 年 12 月 17 日 · 供独立复核**

项目发起人 **Caizha**

已知的十组幂值之外，还会有第十一组吗？我们考虑正整数解

$$
x^i+y^j=z^k,\qquad \gcd(x,y,z)=1,\qquad
i,j,k\ge2,\qquad \frac1i+\frac1j+\frac1k<1 .
$$

交换两个加数视为同一组。即使把 $1^7+2^3=3^2$ 中的 7 换成任意 $m\ge7$，得到的幂值仍然是 $(1,8,9)$。证明解的幂值只有有限多组，仍不能排除第十一组。

在下文的前提下，我们推出所有解恰好给出[这十组幂值](review/formal/Classification.lean#L65-L79)。[Hotta 的预印本定理 1.4](https://hexagonmath.org/pdf/2612.02415v1#page=2) 已宣布相同的分类。本稿不主张首证。

## 可以独立检查的三件事

**指数 13 为什么可以和更大的素数一起处理？** 对 $x^2+y^3=z^p$，算术张量几何的谱高度方法在 $p=13$ 时给出 $|z|<2^{20}$ 和 $|y|<2^{96}$。在这个范围内可以用统一的弗罗贝尼乌斯迹筛排除 $|z|>1$ 的解。正文第 17 页列出各段的范围。这样就不必另引 $13,23,29$ 各自的完整分类。

**哪些结论适用于并非完全幂的整数？** 考察互素正整数 $A+B=C$。固定整数 $R\ge1$ 和 $i,j,k\ge2$，仍要求 $1/i+1/j+1/k<1$。除去整除 $6R$ 的素数，若一个素数在 $A$ 中出现，就要求至少出现 $i$ 次，对 $B,C$ 的相应要求分别为 $j,k$。第 3 页定理 1.2 仅在几何假设下给出

$$
C<2^{32768}R^{3072}.
$$

例如 $3^4\cdot11^3+5^8=706^2$ 满足门槛 $(3,7,2)$。第一项的两个正重数是 4 和 3，找不到大于 1 的共同指数。这类情形无法直接写成三个完全幂。

**能少用哪些外部分类？** 第 26–32 页用下降法处理 $(2,5,5)$ 和 $(2,3,10)$，后者另用 Edwards 参数化。两个五次幂的 124 个有理坐标已经重建并筛完。仅余 $(1,0,1)$ 和 $(0,-1,1)$，都因 $xy=0$ 被排除。

## 如何理解形式化结果

[FC.strong_common](review/bridge/OpenAIUniform.lean#L139-L142) 验证了从以下三类前提到[十组分类](review/formal/Assemble.lean#L13-L18)的推导。

1. [几何输入](review/formal/SignedApplication.lean#L17-L19)要求测量局部接触的同一套对象满足全局谱高度不等式。
2. [七项小指数结果](review/formal/SmallSignatures.lean#L63-L70)为 $(2,3,n)$ 的 $n=7,8,9,10,11$ 和 $(2,4,5),(2,5,5)$ 的受限情形。
3. [模性给出的迹同余](review/formal/Dual24Conclusion.lean#L19-L20)要求同一解在不同辅助素数处使用同一条参考曲线和同一个扭曲。

第一条路线有 27 个使用编译求值的判定。[第二条路线](review/bridge/OpenAIReview.lean#L14-L17)在 Lean 中另有[四个尚未内部证明的参数](review/formal/CampanaRows.lean#L23-L34)。第 10 节一般重数界的两条基础比较也仍靠纸面推导。要看无需几何假设的一个局部成果，可从[有界五次幂下降](review/bridge/OpenAIDenseFinal.lean#L18-L23)开始。

## 复算

在仓库根目录使用 Python 3.10 或更新版本运行

~~~sh
python -B -X utf8 review/replay_paper.py --calculations
~~~

这会核对文件清单并复算整数与有理数结果。完整重编 Lean 需要另备锁定版本的工具链和 Mathlib，详见[复核说明](review/README.md)。

OpenAI Codex 深度参与了数学推导、文献核对、写作、程序与 Lean 形式化。全文仍需独立的人工审查。参见[来源与核验边界](PROVENANCE.md)和[版本变化](CHANGELOG.md)。
