# 形式化进度与复核范围

[研究过程与解决方法](formal/研究过程.md) · [按时间读推导](formal/从十月重推.md) · [自查与修正的证明](formal/Revision.lean)

| 入口 | 核验内容 | 运行方法 |
|---|---|---|
| [根目录](README.md#本仓库的-lean-证明) | 原有 4 条命题，涉及路径计数、串的区别与查询下界 | `lake build` |
| [递归与分域](formal/运行摘要.md) | 17 个模块的 180 条具名命题，含辅助引理和实例，另有 20 组演示 | `pwsh -NoProfile -File ./formal/复核.ps1 -CoreOnly` |
| [数值复算](formal/README.md) | 加入独立枚举、维持算例与逐拍对照 | `pwsh -NoProfile -File ./formal/复核.ps1` |

两组 Lean 命题分开计数。新增模块使用 Lean 4.36.0 的标准库。脚本检查公理依赖，并在内存中故意删掉一项历史负担，确认两拍反例能检出错误。双水箱原始数据按[数据说明](examples/tanks/README.md)另取。

## 读结果时先看条件

- [判断环](formal/逻辑核心与继承.md)检查可观察的行为能否接续。主体连续性、动机与体验需要其他证据。
- [分支合并](formal/树怎样变成图.md)检查合并后保留了哪些差别。图中的线长不自动代表物理代价。
- [谱系判定](formal/谱系关系判定.md)检查给定生成路径、替代路线和反馈。共同物理起源仍是假说。
- [查询界](formal/共同前件与判定.md)限定每问返回一位，界住的是必须区分的答案数。一般计算时间及 P 与 NP 的关系不在证明范围内。

[此前的状态记录](https://github.com/raoain/pnp-lean/blob/6cde67d192318529e5e9e903610dadca77181afc/STATUS.md)
