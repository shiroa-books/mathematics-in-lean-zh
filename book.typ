#import "@preview/shiroa:0.4.0": *

#show: book

#book-meta(
  title: "Mathematics in Lean",
  authors: ("Jeremy Avigad", "Patrick Massot"),
  repository: "https://github.com/Lean-zh/math-in-lean-zh",
  summary: [
    = 1. 引言
    - #chapter("chapters/c01-introduction.typ")[1. 引言]
    - #chapter("chapters/c01-introduction/s01-getting-started.typ")[1.1. 入门指南]
    - #chapter("chapters/c01-introduction/s02-overview.typ")[1.2. 概述]
    = 2. 基础
    - #chapter("chapters/c02-basics.typ")[2. 基础]
    - #chapter("chapters/c02-basics/s01-calculating.typ")[2.1. 计算]
    - #chapter("chapters/c02-basics/s02-proving-identities-in-algebraic-structures.typ")[2.2. 证明代数结构中的等式]
    - #chapter("chapters/c02-basics/s03-using-theorems-and-lemmas.typ")[2.3. 使用定理和引理]
    - #chapter("chapters/c02-basics/s04-more-on-order-and-divisibility.typ")[2.4. apply 和 rw 的更多例子]
    - #chapter("chapters/c02-basics/s05-proving-facts-about-algebraic-structures.typ")[2.5. 证明关于代数结构的命题]
    = 3. 逻辑
    - #chapter("chapters/c03-logic.typ")[3. 逻辑]
    - #chapter("chapters/c03-logic/s01-implication-and-the-universal-quantifier.typ")[3.1. 蕴含和全称量词]
    - #chapter("chapters/c03-logic/s02-the-existential-quantifier.typ")[3.2. 存在量词]
    - #chapter("chapters/c03-logic/s03-negation.typ")[3.3. 否定]
    - #chapter("chapters/c03-logic/s04-conjunction-and-iff.typ")[3.4. 合取和双向蕴含]
    - #chapter("chapters/c03-logic/s05-disjunction.typ")[3.5. 析取]
    - #chapter("chapters/c03-logic/s06-sequences-and-convergence.typ")[3.6. 序列和收敛]
    = 4. 集合和函数
    - #chapter("chapters/c04-sets-and-functions.typ")[4. 集合和函数]
    - #chapter("chapters/c04-sets-and-functions/s01-sets.typ")[4.1. 集合]
    - #chapter("chapters/c04-sets-and-functions/s02-functions.typ")[4.2. 函数]
    - #chapter("chapters/c04-sets-and-functions/s03-the-schroeder-bernstein-theorem.typ")[4.3. 施罗德-伯恩斯坦定理]
    = 5. 初等数论
    - #chapter("chapters/c05-elementary-number-theory.typ")[5. 初等数论]
    - #chapter("chapters/c05-elementary-number-theory/s01-irrational-roots.typ")[5.1. 无理数根]
    - #chapter("chapters/c05-elementary-number-theory/s02-induction-and-recursion.typ")[5.2. 归纳与递归]
    - #chapter("chapters/c05-elementary-number-theory/s03-infinitely-many-primes.typ")[5.3. 无穷多个素数]
    - #chapter("chapters/c05-elementary-number-theory/s04-more-induction.typ")[5.4. 更多归纳]
    = 6. 离散数学
    - #chapter("chapters/c06-discrete-mathematics.typ")[6. 离散数学]
    - #chapter("chapters/c06-discrete-mathematics/s01-finsets-and-fintypes.typ")[6.1. 有限集合和有限类型]
    - #chapter("chapters/c06-discrete-mathematics/s02-counting-arguments.typ")[6.2. 计数论证]
    - #chapter("chapters/c06-discrete-mathematics/s03-inductive-structures.typ")[6.3. 归纳定义的类型]
    = 7. 结构体（Structures）
    - #chapter("chapters/c07-structures.typ")[7. 结构体（Structures）]
    - #chapter("chapters/c07-structures/s01-structures.typ")[7.1. 定义结构体]
    - #chapter("chapters/c07-structures/s02-algebraic-structures.typ")[7.2. 代数结构]
    - #chapter("chapters/c07-structures/s03-building-the-gaussian-integers.typ")[7.3. 构建高斯整数]
    = 8. 层次结构
    - #chapter("chapters/c08-hierarchies.typ")[8. 层次结构]
    - #chapter("chapters/c08-hierarchies/s01-basics.typ")[8.1. 基础]
    - #chapter("chapters/c08-hierarchies/s02-morphisms.typ")[8.2. 态射]
    - #chapter("chapters/c08-hierarchies/s03-subobjects.typ")[8.3. 子对象]
    = 9. 群与环
    - #chapter("chapters/c09-groups-and-rings.typ")[9. 群与环]
    - #chapter("chapters/c09-groups-and-rings/s01-groups.typ")[9.1. 幺半群与群]
    - #chapter("chapters/c09-groups-and-rings/s02-rings.typ")[9.2. 环]
    = 10. 线性代数
    - #chapter("chapters/c10-linear-algebra.typ")[10. 线性代数]
    - #chapter("chapters/c10-linear-algebra/s01-vector-spaces.typ")[10.1. 向量空间与线性映射]
    - #chapter("chapters/c10-linear-algebra/s02-subspaces.typ")[10.2. 子空间和商空间]
    - #chapter("chapters/c10-linear-algebra/s03-endomorphisms.typ")[10.3. 自同态]
    - #chapter("chapters/c10-linear-algebra/s04-bases.typ")[10.4. 矩阵、基和维度]
    = 11. 拓扑学
    - #chapter("chapters/c11-topology.typ")[11. 拓扑学]
    - #chapter("chapters/c11-topology/s01-filters.typ")[11.1. 滤子]
    - #chapter("chapters/c11-topology/s02-metric-spaces.typ")[11.2. 度量空间]
    - #chapter("chapters/c11-topology/s03-topological-spaces.typ")[11.3. 拓扑空间]
    = 12. 微分学
    - #chapter("chapters/c12-differential-calculus.typ")[12. 微分学]
    - #chapter("chapters/c12-differential-calculus/s01-elementary-differential-calculus.typ")[12.1. 初等微分学]
    - #chapter("chapters/c12-differential-calculus/s02-differential-calculus-in-normed-spaces.typ")[12.2. 赋范空间中的微分学]
    = 13. 积分和测度论
    - #chapter("chapters/c13-integration-and-measure-theory.typ")[13. 积分和测度论]
    - #chapter("chapters/c13-integration-and-measure-theory/s01-elementary-integration.typ")[13.1. 初等积分]
    - #chapter("chapters/c13-integration-and-measure-theory/s02-measure-theory.typ")[13.2. 测度论]
    - #chapter("chapters/c13-integration-and-measure-theory/s03-integration.typ")[13.3. 积分]
  ],
)

// re-export page template and helpers
#import "/templates/page.typ": project
#import "/templates/helpers.typ": lean-output, example-file, callout
#let book-page = project
#let cross-link = cross-link
