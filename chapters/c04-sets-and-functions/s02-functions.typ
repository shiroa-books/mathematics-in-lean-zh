#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "4.2. 函数")

若 `f : α → β` 是一个函数，而 `p` 是一个类型为 `β` 的元素的集合，则 Mathlib 库把 `preimage f p` (记为 `f ⁻¹' p` ) 定义为 `{x | f x ∈ p}` 。表达式 `x ∈ f ⁻¹' p` 简写为 `f x ∈ p` 。这经常很方便，就像在下面例子中看到的这样：

```lean
variable {α β : Type*}
variable (f : α → β)
variable (s t : Set α)
variable (u v : Set β)

open Function
open Set

example : f ⁻¹' (u ∩ v) = f ⁻¹' u ∩ f ⁻¹' v := by
  ext
  rfl
```

若 `s` 是类型为 `α` 的元素的集合，库也把 `image f s` (记为 `f '' s` ) 定义为 `{y | ∃ x, x ∈ s ∧ f x = y}` 。从而假设 `y ∈ f '' s` 分解为三元组 `⟨x, xs, xeq⟩` ，其中 `x : α` 满足假设 `xs : x ∈ s` 和 `xeq : f x = y` 。 `rintro` 策略中的 `rfl` 标签 (见 #cross-link("/chapters/c03-logic/s02-the-existential-quantifier.typ")[the existential quantifier]) 在这类情况下被明确了。

```lean
example : f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y; constructor
  · rintro ⟨x, xs | xt, rfl⟩
    · left
      use x, xs
    right
    use x, xt
  rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
  · use x, Or.inl xs
  use x, Or.inr xt
```

`use` 策略使用了 `rfl` 使得在可以做到时关闭目标。

另一个例子：

```lean
example : s ⊆ f ⁻¹' (f '' s) := by
  intro x xs
  show f x ∈ f '' s
  use x, xs
```

可以把 `use x, xs` 这一行换成 `apply mem_image_of_mem f xs` ，因为这个定理就是为此时设计，不过此处的证明可以提醒你它是用存在量词定义的。

下列等价关系是一个好练习题：

```lean
example : f '' s ⊆ v ↔ s ⊆ f ⁻¹' v := by
  sorry
```

它表明 `image f` 和 `preimage f` 是 `Set α` 和 `Set β` 之间所谓 *伽罗瓦连接(Galois connection)* 的一个实例，每个实例都由子集关系作为偏序。在库中，这个等价关系被命名为 `image_subset_iff` 。在实践中，右边是更常用的表达方式，因为 `y ∈ f ⁻¹' t` 展开为 `f y ∈ t` ，而处理 `x ∈ f '' s` 则需要分解一个存在量词。

这里有一长串集合论定理供您消遣。你不必一次全部做完，只需做其中几个，其余的留待一个空闲的雨天再做。

```lean
example (h : Injective f) : f ⁻¹' (f '' s) ⊆ s := by
  sorry

example : f '' (f ⁻¹' u) ⊆ u := by
  sorry

example (h : Surjective f) : u ⊆ f '' (f ⁻¹' u) := by
  sorry

example (h : s ⊆ t) : f '' s ⊆ f '' t := by
  sorry

example (h : u ⊆ v) : f ⁻¹' u ⊆ f ⁻¹' v := by
  sorry

example : f ⁻¹' (u ∪ v) = f ⁻¹' u ∪ f ⁻¹' v := by
  sorry

example : f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  sorry

example (h : Injective f) : f '' s ∩ f '' t ⊆ f '' (s ∩ t) := by
  sorry

example : f '' s \ f '' t ⊆ f '' (s \ t) := by
  sorry

example : f ⁻¹' u \ f ⁻¹' v ⊆ f ⁻¹' (u \ v) := by
  sorry

example : f '' s ∩ v = f '' (s ∩ f ⁻¹' v) := by
  sorry

example : f '' (s ∩ f ⁻¹' u) ⊆ f '' s ∩ u := by
  sorry

example : s ∩ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∩ u) := by
  sorry

example : s ∪ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∪ u) := by
  sorry
```

你还可以尝试下一组练习，这些练习描述了像和原像在带下标集合的并集和交集中的性质。在第三个练习中，参数 `i : I` 是必要的，因为要保证指标集非空。要证明其中任何一个，我们推荐使用 `ext` 或 `intro` 展开等式或集合之间的包含关系的定义，然后调用 `simp` 解包集合成员所需的条件。

```lean
variable {I : Type*} (A : I → Set α) (B : I → Set β)

example : (f '' ⋃ i, A i) = ⋃ i, f '' A i := by
  sorry

example : (f '' ⋂ i, A i) ⊆ ⋂ i, f '' A i := by
  sorry

example (i : I) (injf : Injective f) : (⋂ i, f '' A i) ⊆ f '' ⋂ i, A i := by
  sorry

example : (f ⁻¹' ⋃ i, B i) = ⋃ i, f ⁻¹' B i := by
  sorry

example : (f ⁻¹' ⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  sorry
```

Mathlib 库定义了谓词 `InjOn f s`, 表示 `f` 在 `s` 上是单射。定义如下：

```lean
example : InjOn f s ↔ ∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂ :=
  Iff.refl _
```

可以证明语句 `Injective f` 等价于 `InjOn f univ` 。类似地，库中将 `range f` 定义为 `{x | ∃y, f y = x}` ，因此可以证明 `range f` 等于 `f '' univ` 。这是 Mathlib 中的一个常见主题：虽然函数的许多属性都是对于其完整域定义的，但通常也有相对化版本，将语句限制为域类型的子集。

下面是一些使用 `InjOn` 和 `range` 的例子：

```lean
open Set Real

example : InjOn log { x | x > 0 } := by
  intro x xpos y ypos
  intro e
  -- log x = log y
  calc
    x = exp (log x) := by rw [exp_log xpos]
    _ = exp (log y) := by rw [e]
    _ = y := by rw [exp_log ypos]


example : range exp = { y | y > 0 } := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    apply exp_pos
  intro ypos
  use log y
  rw [exp_log ypos]
```

证明这些：

```lean
example : InjOn sqrt { x | x ≥ 0 } := by
  sorry

example : InjOn (fun x ↦ x ^ 2) { x : ℝ | x ≥ 0 } := by
  sorry

example : sqrt '' { x | x ≥ 0 } = { y | y ≥ 0 } := by
  sorry

example : (range fun x ↦ x ^ 2) = { y : ℝ | y ≥ 0 } := by
  sorry
```

我们要使用两种新方法定义函数 `f : α → β` 的反函数。第一，我们需要小心 Lean 中任意类型可能为空。为了在没有 `x` 满足 `f x = y` 时定义 `f` 的逆在 `y` 处的取值，我们想要指定 `α` 中的缺省值。将注释 `[Inhabited α]` 添加为变量等于假设 `α` 有一个默认元素，即 `default` 。第二，当存在多于一个 `x` 满足 `f x = y` 时，反函数需要 *选择* 其中一个。这需要诉诸 *选择公理* 。Lean 允许使用多种途径访问它：一种方便的途径是使用经典的 `choose` 操作符，如下所示。

```lean
variable {α β : Type*} [Inhabited α]

#check (default : α)

variable (P : α → Prop) (h : ∃ x, P x)

#check Classical.choose h

example : P (Classical.choose h) :=
  Classical.choose_spec h
```

给定 `h : ∃ x, P x`, 则 `Classical.choose h` 的值是某个满足 `P x` 的 `x` 。定理 `Classical.choose_spec h` 表明 `Classical.choose h` 符合要求。

有了这些，我们就可以定义反函数如下：

```lean
noncomputable section

open Classical

def inverse (f : α → β) : β → α := fun y : β ↦
  if h : ∃ x, f x = y then Classical.choose h else default

theorem inverse_spec {f : α → β} (y : β) (h : ∃ x, f x = y) : f (inverse f y) = y := by
  rw [inverse, dif_pos h]
  exact Classical.choose_spec h
```

之所以需要 `noncomputable section` 和 `open Classical` 这两行，是因为我们正在以一种重要的方式使用经典逻辑。在输入 `y` 时，函数 `inverse f` 返回某个满足 `f x = y` 的 `x` 值（如果有的话），否则返回一个缺省的 `α` 元素。这是一个 *dependent if* 结构的实例，因为在正例中，返回值 `Classical.choose h` 取决于假设 `h` 。给定 `h : e` 时，等式 `dif_pos h` 将 `if h : e then a else b` 改写为 `a` ，同样，给定 `h : ¬ e` ，`dif_neg h` 将它改写为 `b` 。定理 `inverse_spec` 表明 `inverse f` 满足这一设定的第一部分。

如果你还不完全理解它们的工作原理，也不用担心。仅 `inverse_spec` 定理就足以说明，当且仅当 `f` 是单射时，`inverse f` 是左逆，当且仅当 `f` 是满射时，`inverse f` 是右逆。通过在 VS Code 双击或右键单击 `LeftInverse` 和 `RightInverse` ，或使用命令 `#print LeftInverse` 和 `#print RightInverse` ，可以查看它们的定义。然后尝试证明这两个定理。它们很棘手，你最好先打个自然语言草稿。每个定理都能用大约六行短代码证明。附加题：尝试将每个证明压缩成单行证明。

```lean
variable (f : α → β)

open Function

example : Injective f ↔ LeftInverse (inverse f) f :=
  sorry

example : Surjective f ↔ RightInverse (inverse f) f :=
  sorry
```

在本节的最后，我们将从类型论的角度来阐述康托尔的著名定理，即不存在从集合到其幂集的满射函数。看看你是否能理解这个证明，然后填上缺失的两行。

```lean
theorem Cantor : ∀ f : α → Set α, ¬Surjective f := by
  intro f surjf
  let S := { i | i ∉ f i }
  rcases surjf S with ⟨j, h⟩
  have h₁ : j ∉ f j := by
    intro h'
    have : j ∉ f j := by rwa [h] at h'
    contradiction
  have h₂ : j ∈ S
  sorry
  have h₃ : j ∉ S
  sorry
  contradiction
```
