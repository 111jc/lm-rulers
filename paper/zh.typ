#set document(title: "反射对称线性重数标尺的最小直径", author: "梁家聪",
  keywords: ("线性重数标尺", "反射对称", "加性组合", "Lean 4"))
#set text(font: ("Cambria", "SimSun"), size: 11.5pt, lang: "zh")
#set page(paper: "a4", margin: (left: 24mm, right: 24mm, top: 25mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 {
    set text(size: 8.5pt, fill: luma(85))
    [梁家聪 #h(1fr) 反射对称线性重数标尺的最小直径]
    v(3pt)
    line(length: 100%, stroke: 0.35pt + luma(180))
  },
  footer: context align(center, text(size: 9pt, str(counter(page).get().first()))))
#set par(justify: true, leading: 0.91em, spacing: 0.94em)
#set math.equation(numbering: none)
#show heading.where(level: 1): it => block(above: 12pt, below: 9pt)[
  #text(font: ("Cambria", "Microsoft YaHei"), size: 14pt, weight: "bold")[#it.body]]
#let label(x) = text(font: ("Cambria", "Microsoft YaHei"), weight: "bold")[#x]
#let refline(x) = block(above: 5pt, below: 5pt, text(size: 10pt)[#x])
#let code(x) = text(font: "Consolas", size: 8.8pt)[#x]

#align(center)[
  #block(text(font: "Microsoft YaHei", size: 21pt, weight: "bold")[反射对称线性重数标尺的最小直径])
  #block(above: 4pt, text(size: 11.5pt, style: "italic")[Minimum diameters of reflection-symmetric linear-multiplicity rulers])
  #block(above: 10pt, text(size: 13pt)[梁家聪])
  #block(above: 3pt, text(size: 9.5pt)[2026 年 12 月 2 日　·　v1.0 文字校订稿 r1])
]
#v(7pt)
#block(inset: (left: 7mm, right: 7mm))[
  #set text(size: 10.3pt)
  #label[摘要]　设整数标尺中每个正距离 $d$ 至多出现 $d-1$ 次。我们研究强制标尺关于中点对称时，最小直径如何变化。首先分类所有达到普通贪心下界的反射不动点。平移后恰有五种，刻度数分别为 $1,2,4,6,6$。其次，镜像两侧的相等间隔给出一个对任意规模成立的直径下界。我们构造 99 个半间隔序列，同时处理中心为刻度和中心为间隔两种情形，证明该下界对 $1≤n≤5002$ 全部取等。证明包含对任意竞争标尺的下界及可重算的构造证书，两部分均由 Lean 4 内核检验。

  #label[关键词]　线性重数标尺，反射对称，加性组合，形式化证明

  #label[2020 数学主题分类]　05B10，11B13
]
= 1　问题与主要结果

设 $A$ 是有 $n≥1$ 个元素的有限整数集。平移使其最小元素为 $0$，记最大元素为 $D$。定义 $r_A(d)=#sym.hash {x in A : x+d in A}$。若对每个正整数 $d$ 均有 $r_A(d)≤d-1$，称 $A$ 为#label[线性重数标尺]。记所有此类标尺的最小直径为 $L(n)$。本文要求 $D-A=A$，即每个刻度 $x$ 的镜像 $D-x$ 也是刻度，所得最小直径记为 $S(n)$。

Gupta 与 O’Bryant 在问题 5 中询问最优标尺按平移和反射取等价类后的个数，并在问题 7 中询问普通贪心下界能否恒取等 [1]。Williams 随后给出了该下界的全规模构造 [2, 3]。Akwei 将普通标尺用于补点阈值问题 [4]。本文求出问题 5 中反射作用的全部不动点，并研究加上反射约束后的直径。

#label[定理 1（不动点）]　达到普通贪心下界的对称标尺，其相邻间隔序列恰为
$ (), quad (2), quad (3,2,3), quad (4,3,2,3,4), quad (3,4,2,4,3). $
空序列对应单刻度标尺。结合 [2]，这也是普通最优标尺中全部反射不动点。特别地，自七个刻度起，每把普通最优标尺与其镜像互异。

#label[定理 2（对称最小直径）]　把 $n-1$ 写成 $2k+e$，其中 $e in {0,1}$。把每个整数 $d≥1$ 列出 $floor((d-1)/2)$ 次，按非降顺序排列，记前 $k$ 项之和为 $J(k)$，并令 $J(0)=0$。对所有 $n≥1$，有 $S(n)≥2J(k)+2e$。对 $1≤n≤5002$，等号成立。

#v(5pt)
#align(center)[#image("figures/fixed-six.svg", width: 85%)]
#align(center)[#text(size: 9.8pt)[图 1　六个刻度时的两把对称最优标尺。虚线位于 $x=8$。]]

#pagebreak()
= 2　镜像间隔的容量

将标尺写成 $0=x_0<x_1<dots<x_m=D$，其中 $m=n-1$，间隔为 $g_i=x_i-x_(i-1)$。于是每个正差值恰是一段非空连续间隔之和。关于中点对称等价于间隔序列反转后与原序列相同。记右半侧的 $k$ 个间隔为 $w$，则整个序列有形式 $"rev"(w),c,w$。当 $e=0$ 时 $c$ 为空，当 $e=1$ 时 $c$ 为一个间隔。距离 $1$ 的允许重数为零，故每个间隔至少为 $2$。

#label[引理 1]　设 $a_d$ 为 $w$ 中数值 $d$ 的出现次数，则
$ 2a_d ≤ r_A(d) ≤ d-1, quad a_d ≤ b_d := floor((d-1)/2). $
确实，右半侧的每个相邻刻度对在左半侧有一个不同的镜像刻度对。由此 $w$ 的总长度至少是依各容量 $b_d$ 填入最小间隔所得的 $J(k)$。中心间隔在 $e=1$ 时另贡献至少 $2$。这证明了定理 2 的一般下界。

#label[命题 1（相对普通下界的增量）]　令 $C(t)=sum_(d=1)^t b_d=floor((t-1)^2/4)$，其中 $t≥1$。则对任意整数 $t≥2$ 和任意对称标尺，
$ D ≥ t m - binom(t,3) + C(t) - e(t-2). $
#label[证明]　对一个长度为 $k$ 的半间隔序列，以 $t$ 替换每个间隔。原间隔为 $d<t$ 时，替换增加 $t-d$，至多发生 $b_d$ 次。写
$ H(t)=sum_(d=1)^(t-1) (t-d)b_d, quad D ≥ 2(t k-H(t))+2e. $
普通间隔的容量为 $d-1$，故普通下界中对应的扣除项为 $sum_(d<t) (t-d)(d-1)=binom(t,3)$，这里及下文的距离从 $1$ 起算。两倍的半容量在每个偶数 $d$ 处恰少一单位。由此
$ binom(t,3)-2H(t)=sum_(1≤j, 2j<t) (t-2j)=floor((t-1)^2/4)=C(t). $
代入 $m=2k+e$ 即得结论。$square$

#label[定理 1 的证明]　普通贪心下界取等时，总长最短的相邻间隔多重集由容量填充唯一确定。若有更小的闲置间隔可替换某个已用间隔，总长就会下降。当 $m≥6$ 时，距离 $2$ 和 $4$ 的相邻间隔个数分别为 $1$ 和 $3$。回文序列至多有一种数值的出现次数为奇数，故这样的标尺无法对称。对 $m≤5$，按相同方式列出间隔多重集，$m=2,4$ 时各有两种数值出现奇数次。其余四种长度的回文排列恰为第一页的五个序列。逐项计数均满足重数约束。$square$

若 $T(n)$ 是按平移计的普通最优标尺数，$F(n)$ 是定理 1 给出的不动点数，则再按反射取等价类后有 $(T(n)+F(n))/2$ 类。每个非不动点与其镜像构成一对。这给出了计数问题中的反射项，$T(n)$ 的一般表达式仍待确定。

#pagebreak()
= 3　构造与精确值

令 $q$ 为满足 $q≥3$ 且 $k≤C(q)$ 的最小整数。取 $k=0$ 时也用 $q=3$。普通算术给出
$ J(k)=q k-H(q), quad C(q-1)≤k≤C(q). $
为使下界取等，半侧须用满 $d<q$ 的容量，再放入 $r=k-C(q-1)$ 个 $q$。主要困难是安排顺序，使跨越多个间隔或穿过中点的所有差值也满足约束。

#label[引理 2（成对截短）]　设半间隔序列为 $w=u q^(b_q)$，上标表示连续重复。若由 $w$ 构成的对称标尺合法，则用 $u q^r$ 替换 $w$ 后仍合法，其中 $0≤r≤b_q$，中心保持相同。每侧删除 $b_q-r$ 个末端刻度，剩余的每对刻度原先已经存在。平移归零后，直径减少 $2q(b_q-r)$。$square$

#label[定理 2 的构造证明]　对 $q=3,dots,101$，附件各给一个 $u_q$。其中 $d<q$ 的各间隔重数为 $b_d$。令 $w=u_q q^(b_q)$，对以下两个完整间隔序列分别检验全部差值
$ "rev"(w) space w, quad "rev"(w) space (2) space w. $
同一个 $u_q$ 在两种中心下都通过检验。由引理 2，两者同时给出所有 $C(q-1)≤k≤C(q)$ 的见证，直径正好是 $2J(k)+2e$。因为 $C(2)=0$，$C(101)=2500$，这些区间覆盖所需的每一个 $n$。证书的检验原理见第 4 节。$square$

搜索时固定两端的最大间隔，交换半序列内部的两个位置。对两种中心同时计算 $d≤4q$ 的差值重数，按超过容量的次数的平方和评分。允许暂时提高评分以继续搜索。评分降为零后，仍须通过第 4 节的完整检验。

#label[例]　取 $q=5$ 时 $u_5=(4,3)$，完整半序列为 $(4,3,5,5)$。插入中心间隔 $2$ 得十个刻度
$ 0, 5, 10, 13, 17, 19, 23, 26, 31, 36. $
从两端各删去一个刻度，再平移归零，所得八刻度标尺的直径为 $26$。两例分别达到 $S(10)$ 与 $S(8)$。

#v(2pt)
#align(center)[#text(size: 9.8pt)[表 1　对称约束引起的直径增量。普通最小直径按文献 [2] 计算。]]
#align(center)[
#set table(stroke: none, inset: (x: 10pt, y: 3.3pt), align: (right,right,right,right))
#table(columns: 4,
  table.hline(stroke: 0.7pt),
  [$n$], [$L(n)$], [$S(n)$], [$S(n)-L(n)$],
  table.hline(stroke: 0.4pt),
  [7], [20], [24], [4],
  [100], [1 030], [1 066], [36],
  [1 000], [30 774], [31 236], [462],
  [5 001], [338 350], [340 850], [2 500],
  [5 002], [338 451], [340 852], [2 401],
  table.hline(stroke: 0.7pt))
]

#pagebreak()
= 4　形式化验证与可复现性

Lean 4.19.0 项目只依赖标准库。刻度用递增列表表示。程序证明了每个归一化标尺可由正间隔序列恢复，连续间隔和的计数等于刻度对的计数，序列反转等价于刻度映射 $x↦D-x$。下界所量化的对象包括所有符合定义的对称整数标尺。

完整构造的检查采用整数进位制。对含 $m$ 个间隔的序列，固定距离至多有 $m$ 个可能的左端点，故只需检验 $1≤d≤m$。取 $B=8192$，用第 $d$ 位存距离 $d$ 的计数。只保留 $0≤d≤m$ 的数位。$P$ 的第 $d$ 位统计和为 $d$ 的前缀（含空段），$R$ 的同位统计和为 $d$ 的非空连续段。初值为 $(1,0)$。从右向左添加间隔 $a$ 时执行
$ T=(B^a P) mod B^(m+1), quad (P,R) ← (1+T,R+T). $
新出现的非空段恰好是由 $a$ 开始的前缀。各位的系数至多为 $m<B$，所以相加时不会进位。Lean 证明了这一递推与刻度对计数一致，再用内核归约逐份检查证书。独立的 Python 核查器以二进制特征串表示刻度集，通过移位、按位交和位计数重算差值重数。

#label[证明对应关系]　#code("fixed_word_classification") 给出五个间隔序列。#code("fixed_optima_of_attainment") 明列所用的外部前提，即 [2] 的普通贪心下界可达；其余分类步骤均在本项目内证明。#code("reflection_penalty") 是命题 1，#code("symmetric_profile_5002") 同时证明定理 2 有限区间内的下界与可达性。后一定理独立于 [2]。在附件根目录运行 #code("lake build") 可复验，#code("python check.py --marks 10") 可输出并核验十刻度例子。

#label[研究边界与工具披露]　截至 2026 年 12 月 2 日，在所核对的原文、DOI 记录和 OEIS 数据中，未见上述反射分类或对称直径表。$n>5002$ 时对称下界的普遍可达性仍待证明。梁家聪提出研究与验证任务并指定署名。OpenAI Codex 用于选题查新、数学推导、构造搜索、Lean 形式化和稿件起草。本稿供署名人审阅。

= 参考文献
#refline[[1] A. Gupta and K. O’Bryant. *Optimal Diameters of High Multiplicity $g$-Golomb Rulers*. arXiv:2605.14229v2, 2026，尤其见 §5.1、§7。#link("https://arxiv.org/abs/2605.14229v2")[arXiv 原文]]
#refline[[2] A. Williams. *Closing the Gaps with the AW Schedules: The Exact Minimum Diameter of Linear-Multiplicity Rulers*. Zenodo, 2026-11-19. #link("https://doi.org/10.5281/zenodo.24362078")[doi:10.5281/zenodo.24362078]]
#refline[[3] The OEIS Foundation. *The On-Line Encyclopedia of Integer Sequences*, A392517，普通线性重数标尺的最小直径，2026-11-26 修订。#link("https://github.com/oeis/oeisdata/blob/091a90f51479669655f4e46343867ea2abd5d4ff/seq/A392/A392517.seq")[条目源记录]]
#refline[[4] J. Akwei. *The threshold $g_0(b)$ for $g$-Golomb rulers via padded LM rulers*. Zenodo, 2026. #link("https://doi.org/10.5281/zenodo.24373974")[doi:10.5281/zenodo.24373974]]
