# 反射对称线性重数标尺的最小直径

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741904`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741904) · [GitHub Release](https://github.com/111jc/lm-rulers/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [本次运行日志](review/run.log)

给出全规模对称下界，证明 1 至 5,002 个刻度时下界都可达到，S(5002) = 340852。

## 复核结果与发表范围

99 组半间隔证书生成 198 把标尺，重新对照全部 5,002 个表项。C++ 独立检查了 512,838,419 对坐标。

五个普通最优反射不动点的结论使用 Williams 的普通下界可达性。对称表独立于该前提。超过 5,002 个刻度时只主张下界。阅读稿第 4 页现明确寄存器只记录 0 ≤ d ≤ m 的计数。 [Gupta 与 O’Bryant 的问题](https://arxiv.org/abs/2605.14229)

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[逐项直径表](source/diameters.txt) · [源证书](source/Rulers/Certificates/) · [独立坐标检查](evidence/coordinate-audit.cpp) · [校订稿源](paper/zh.typ)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.0-r1。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Lake、Python 3.10+、g++ 或 clang++（C++17）。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py lm-rulers
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
