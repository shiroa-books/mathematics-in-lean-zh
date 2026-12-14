#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "7. 结构体（Structures）", is-chapter: true)

现代数学广泛使用了代数结构，这些代数结构封装了可在不同环境中实例化的模式，而且往往有多种方法来对它们进行定义和实例化。

因此，Lean 提供了相应的方法来形式化定义这些结构并对其进行操作。 此前你已经接触过一些代数结构的示例，比如在 #cross-link("/chapters/c02-basics.typ")[Chapter %s] 中的环（rings）和格（lattices）。 本章将解释之前出现过的方括号语法，比如 `[Ring α]`、 `[Lattice α]`，并介绍如何创建和使用自定义的代数结构。

如需了解更多技术细节，可以参考 #link("https://leanprover.github.io/theorem_proving_in_lean/")[Theorem Proving in Lean]， 以及 Anne Baanen 的这篇论文 #link("https://arxiv.org/abs/2202.01629")[Use and abuse of instance parameters in the Lean mathematical library]。

#include "c07-structures/s01-structures.typ"
#include "c07-structures/s02-algebraic-structures.typ"
#include "c07-structures/s03-building-the-gaussian-integers.typ"
