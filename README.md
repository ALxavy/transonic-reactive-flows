# 跨声速反应流：激波、燃烧与多解

论文题目：三维锥形扩张管道中的跨声速燃烧反应流。

本仓库保存匿名中文学习研究稿、论文源码、复算材料及相关 Lean 4 形式化验证。公开版不包含单位和个人身份信息。研究稿的依据、适用边界和复算方法见[阅读与复算指南](阅读与复算指南.md)。

- 论文：[PDF](三维锥形扩张管道中的跨声速燃烧反应流.pdf)及 `论文源码`。
- 数值复核：`复算`；相关研究材料：`技术参考`。
- Lean 工程：`lean-verification`，验证范围和边界见[工程说明](lean-verification/README.md)。

首次构建 Lean 工程时，安装 `elan` 后执行：

```text
cd lean-verification
lake update
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

仓库不包含构建缓存、机器本地依赖路径或 Python 字节码。
