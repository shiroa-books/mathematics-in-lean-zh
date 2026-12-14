#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "12. 微分学", is-chapter: true)

我们现在考虑来自 *分析学* 概念的形式化，从本章的微分开始，然后在下一章讨论积分和测度论。在 #cross-link("/chapters/c12-differential-calculus.typ")[elementary differential calculus] 中，我们仍采用从实数到实数的函数这一常见于任何微积分入门课程的设定。在 #cross-link("/chapters/c12-differential-calculus.typ")[normed spaces] 中，我们则在更广泛的背景下考虑导数的概念。

#include "c12-differential-calculus/s01-elementary-differential-calculus.typ"
#include "c12-differential-calculus/s02-differential-calculus-in-normed-spaces.typ"
