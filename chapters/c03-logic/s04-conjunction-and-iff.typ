#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "3.4. 合取和双向蕴含")

合取符号 `∧` （ `\and` ）用于表示“且”。 `constructor` 策略允许你通过分别证明 `A` 和 `B` 来证明形如 `A ∧ B` 的定理。

```lean
example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y := by
  constructor
  · assumption
  intro h
  apply h₁
  rw [h]
```

在这个例子中， `assumption` 策略要求 Lean 寻找一个能解决目标的假设。最后的 `rw` 应用了 `≤` 的自反性。展示一些使用角括号匿名构造子的等价方法。

```lean
example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y :=
  ⟨h₀, fun h ↦ h₁ (by rw [h])⟩

example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y :=
  have h : x ≠ y := by
    contrapose! h₁
    rw [h₁]
  ⟨h₀, h⟩
```

*使用* 合取命题需要拆开两部分的证明。 你可以用 `rcases` 策略做这个，也可以使用 `rintro` 或一个模式匹配函数 `fun` ，使用方式和存在量词的情况类似。

```lean
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  rcases h with ⟨h₀, h₁⟩
  contrapose! h₁
  exact le_antisymm h₀ h₁

example {x y : ℝ} : x ≤ y ∧ x ≠ y → ¬y ≤ x := by
  rintro ⟨h₀, h₁⟩ h'
  exact h₁ (le_antisymm h₀ h')

example {x y : ℝ} : x ≤ y ∧ x ≠ y → ¬y ≤ x :=
  fun ⟨h₀, h₁⟩ h' ↦ h₁ (le_antisymm h₀ h')
```

像 `obtain` 策略一样，还有一个模式匹配版的 `have` ：

```lean
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  have ⟨h₀, h₁⟩ := h
  contrapose! h₁
  exact le_antisymm h₀ h₁
```

和 `rcases` 相反，这里 `have` 策略把 `h` 留在了上下文中。另外，我们展示一些专家喜爱的模式匹配语法，尽管我们不会使用它们：

```lean
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  cases h
  case intro h₀ h₁ =>
    contrapose! h₁
    exact le_antisymm h₀ h₁

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  cases h
  next h₀ h₁ =>
    contrapose! h₁
    exact le_antisymm h₀ h₁

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  match h with
    | ⟨h₀, h₁⟩ =>
        contrapose! h₁
        exact le_antisymm h₀ h₁
```

与使用存在量词不同，你可以通过输入 `h.left` 和 `h.right` ，或者等价地， `h.1` 和 `h.2` ，提取假设 `h : A ∧ B` 两部分的证明。

```lean
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  intro h'
  apply h.right
  exact le_antisymm h.left h'

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x :=
  fun h' ↦ h.right (le_antisymm h.left h')
```

尝试使用这些技术，想出多种方式证明以下内容：

```lean
example {m n : ℕ} (h : m ∣ n ∧ m ≠ n) : m ∣ n ∧ ¬n ∣ m :=
  sorry
```

你可以通过匿名构造器， `rintro` 和 `rcases` 嵌套地使用 `∃` 和 `∧` 命题。

```lean
example : ∃ x : ℝ, 2 < x ∧ x < 4 :=
  ⟨5 / 2, by norm_num, by norm_num⟩

example (x y : ℝ) : (∃ z : ℝ, x < z ∧ z < y) → x < y := by
  rintro ⟨z, xltz, zlty⟩
  exact lt_trans xltz zlty

example (x y : ℝ) : (∃ z : ℝ, x < z ∧ z < y) → x < y :=
  fun ⟨z, xltz, zlty⟩ ↦ lt_trans xltz zlty
```

也可以使用 `use` 策略：

```lean
example : ∃ x : ℝ, 2 < x ∧ x < 4 := by
  use 5 / 2
  constructor <;> norm_num

example : ∃ m n : ℕ, 4 < m ∧ m < n ∧ n < 10 ∧ Nat.Prime m ∧ Nat.Prime n := by
  use 5
  use 7
  norm_num

example {x y : ℝ} : x ≤ y ∧ x ≠ y → x ≤ y ∧ ¬y ≤ x := by
  rintro ⟨h₀, h₁⟩
  use h₀
  exact fun h' ↦ h₁ (le_antisymm h₀ h')
```

在第一个例子中， `constructor` 命令后的分号要求 Lean 对产生的全部两个目标使用 `norm_num` 策略。

在 Lean 中， `A ↔ B` *并不* 定义为 `(A → B) ∧ (B → A)` ，但其实如果这样定义也无妨，而且它的行为几乎与此相同。 你可以输入 `h.mp` 和 `h.mpr` ，或者 `h.1` 和 `h.2` ，用于表示 `h : A ↔ B` 的两个方向。 你也可以使用 `cases` 及类似策略。要证明一条当且仅当语句，你可以使用 `constructor` 或角括号，就像你要证明一个合取一样。

```lean
example {x y : ℝ} (h : x ≤ y) : ¬y ≤ x ↔ x ≠ y := by
  constructor
  · contrapose!
    rintro rfl
    rfl
  contrapose!
  exact le_antisymm h

example {x y : ℝ} (h : x ≤ y) : ¬y ≤ x ↔ x ≠ y :=
  ⟨fun h₀ h₁ ↦ h₀ (by rw [h₁]), fun h₀ h₁ ↦ h₀ (le_antisymm h h₁)⟩
```

最后一个证明项令人困惑。在编写这样的表达式时，可以使用下划线来查看 Lean 的预期。

尝试你刚才学到的的各种技术和工具以证明下列命题：

```lean
example {x y : ℝ} : x ≤ y ∧ ¬y ≤ x ↔ x ≤ y ∧ x ≠ y :=
  sorry
```

一个更有意思的练习：请证明，对于任意两个实数 `x` 和 `y` ，`x^2 + y^2 = 0` 当且仅当 `x = 0` 且 `y = 0` 。建议使用 `linarith`, `pow_two_nonneg` 和 `pow_eq_zero` 证明一条辅助性的引理。

```lean
theorem aux {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 :=
  have h' : x ^ 2 = 0 := by sorry
  pow_eq_zero h'

example (x y : ℝ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 :=
  sorry
```

在 Lean 中，双向蕴含具有双重含义。其一是视为合取，分别使用其两个部分。其二是命题之间的一个反射、对称且传递的关系，可以通过 `calc` 和 `rw` 使用它。我们经常把一个语句重写为等价语句。在下一个例子中，我们使用 `abs_lt` 将形如 `|x| < y` 的表达式替换为等价表达式 `- y < x ∧ x < y` ，在下下个例子中，我们使用 `Nat.dvd_gcd_iff` 将形如 `m ∣ Nat.gcd n k` 的表达式替换为等价表达式 `m ∣ n ∧ m ∣ k` 。

```lean
example (x : ℝ) : |x + 3| < 5 → -8 < x ∧ x < 2 := by
  rw [abs_lt]
  intro h
  constructor <;> linarith

example : 3 ∣ Nat.gcd 6 15 := by
  rw [Nat.dvd_gcd_iff]
  constructor <;> norm_num
```

看看你能否将 `rw` 与下面的定理结合起来使用来简短地证明“相反数不是一个非递减函数”。(注意 `push_neg` 不会为你展开定义，所以需要在定理证明中使用 `rw [Monotone]`）。

```lean
theorem not_monotone_iff {f : ℝ → ℝ} : ¬Monotone f ↔ ∃ x y, x ≤ y ∧ f x > f y := by
  rw [Monotone]
  push_neg
  rfl

example : ¬Monotone fun x : ℝ ↦ -x := by
  sorry
```

关于合取和双向蕴含的进一步练习。 *偏序* 是一种具有传递性、反身性和反对称性的二元关系。 更弱的概念 *预序* 只是一个反身、传递关系。 对于任何预序 `≤` ，Lean 把相应的严格预序公理化定义为 `a < b ↔ a ≤ b ∧ ¬ b ≤ a` 。 证明如果 `≤` 是偏序，那么 `a < b` 等价于 `a ≤ b ∧ a ≠ b` ：

```lean
variable {α : Type*} [PartialOrder α]
variable (a b : α)

example : a < b ↔ a ≤ b ∧ a ≠ b := by
  rw [lt_iff_le_not_le]
  sorry
```

你只需要 `le_refl` 和 `le_trans` 和逻辑运算。证明即使在只假定 `≤` 是预序的情况下，我们也可以证明严格序是反自反的和传递的。在第二个例子中，为了方便，我们使用了化简器而非 `rw` 把 `<` 表示为关于 `≤` 和 `¬` 的表达式。我们稍后再讨论化简器，现在你只需要知道它会重复使用指定的引理，即使需要用不同的值将其实例化。

```lean
variable {α : Type*} [Preorder α]
variable (a b c : α)

example : ¬a < a := by
  rw [lt_iff_le_not_le]
  sorry

example : a < b → b < c → a < c := by
  simp only [lt_iff_le_not_le]
  sorry
```
