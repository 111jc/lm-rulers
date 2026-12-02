# 反射对称线性重数标尺的最小直径

**梁家聪　·　预印本草稿 v1.0　·　2026 年 12 月 2 日**

论文见 `output/pdf/LMRulers-Liang-Jiacong.pdf`。这是本地研究包，公开发布后可补入版本 DOI。可编辑的数学稿为 `paper.typ`，`figures/fixed-six.svg` 为稿中插图。

## 数学结果

在线性重数标尺中，每个正距离 d 最多出现 d−1 次。普通最优标尺中，反射后与自身重合的标尺按平移恰有五把。它们有 1、2、4、6、6 个刻度。加入对称约束后，论文给出覆盖任意规模的直径下界，并在 1 至 5002 个刻度的全部规模给出匹配构造。其中 S(5002) = 340852。`diameters.txt` 是逐项可核对的完整数值表。

## 复验

使用 Lean 4.19.0 及配套的 Lake。项目没有第三方 Lean 依赖。装有 elan 时，目录内的 `lean-toolchain` 会选择所需版本。在本包根目录执行以下命令。

```sh
lake build
python check.py
python check.py --marks 10
```

第一条从源代码构建通用证明和全部证书，并打印主要定理的公理依赖。第二条用 Python 标准库重新检查 198 把完整标尺，以不同算法复算对应差值、可截短区间和全部 5002 个表项。第三条输出指定规模的一把最优对称标尺的实际刻度。重新排版可使用 `typst compile paper.typ`，本稿使用 Cambria、宋体、微软雅黑和 Consolas 字体。

99 个半间隔序列保存在 `Rulers/Certificates/`。它们是可直接阅读的自然数列表。每个列表记录最大间隔末段之前的部分，补上最大的间隔后，再镜像成两个完整的间隔序列。`search.cpp` 给出构造这些列表所用的搜索程序。可以用 C++17 编译器重跑，标准库的随机打乱实现可能导致得到不同的合法标尺。复验证明只需要随包的确定性证书。

| 论文内容 | Lean 入口 |
| --- | --- |
| 所有整数刻度集合的归一化与几何反射 | `marks_complete`、`geometric_symmetry_iff`、`coordinates_iff` |
| 五个达到普通贪心下界的间隔序列 | `fixed_word_classification` |
| 由普通下界可达推出全部普通最优反射不动点 | `fixed_optima_of_attainment` |
| 任意规模的对称下界及相对普通下界的增量 | `prediction_lower`、`reflection_penalty` |
| 对全部实际刻度坐标证明 1 至 5002 的最小值 | `coordinate_profile_5002` |
| 终点值 | `endpoint_5002` |

上述定理位于命名空间 `LMRuler`。`OrdinaryAttainment` 是一个写在定理签名中的普通前提。Williams 的全规模普通构造负责满足此前提。对称最小直径表、对称下界和五个贪心取等序列的分类都在本包独立验证。验证日志见 `verification.txt`。

## 研究与署名记录

梁家聪提出研究任务、要求查新和 Lean 验证，并指定公开署名。OpenAI Codex 参与选题、推导、构造搜索、证明代码和稿件起草。本地记录没有代替署名人作出已经逐项审阅的声明。署名人公开发表时应按目标平台的作者责任与 AI 披露规则审阅稿件。[欧洲数学学会出版准则](https://euromathsoc.org/code-of-practice)

**查新记录、个人署名与优先权的具体说明见《查新与优先权.md》。** 文件字节的 SHA-256 记录在 `SHA256SUMS.txt`。在正式发布前，引用可写为“梁家聪，《反射对称线性重数标尺的最小直径》，预印本草稿 v1.0，2026 年 12 月 2 日”。
