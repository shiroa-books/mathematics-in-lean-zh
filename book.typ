#import "@preview/shiroa:0.4.0": *

#show: book

#book-meta(
  title: "Mathematics in Lean",
  authors: ("Jeremy Avigad", "Patrick Massot"),
  repository: "https://github.com/Lean-zh/math-in-lean-zh",
  summary: [
    - #chapter("chapters/c01-introduction.typ")[1\. 引言]
    - #chapter("chapters/c02-basics.typ")[2\. 基础]
    - #chapter("chapters/c03-logic.typ")[3\. 逻辑]
    - #chapter("chapters/c04-sets-and-functions.typ")[4\. 集合和函数]
    - #chapter("chapters/c05-elementary-number-theory.typ")[5\. 初等数论]
    - #chapter("chapters/c06-discrete-mathematics.typ")[6\. 离散数学]
    - #chapter("chapters/c07-structures.typ")[7\. 结构体（Structures）]
    - #chapter("chapters/c08-hierarchies.typ")[8\. 层次结构]
    - #chapter("chapters/c09-groups-and-rings.typ")[9\. 群与环]
    - #chapter("chapters/c10-linear-algebra.typ")[10\. 线性代数]
    - #chapter("chapters/c11-topology.typ")[11\. 拓扑学]
    - #chapter("chapters/c12-differential-calculus.typ")[12\. 微分学]
    - #chapter("chapters/c13-integration-and-measure-theory.typ")[13\. 积分和测度论]
  ],
)

// re-export page template and helpers
#import "/templates/page.typ": project
#import "/templates/helpers.typ": lean-output, example-file, callout
#let book-page = project
#let cross-link = cross-link
