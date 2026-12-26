<!--
```agda
open import 1Lab.Prelude hiding (_-_ ; _+_ ; _*_)

open import Algebra.Ring.Commutative
open import Algebra.Ring.Solver

open import Data.Rational.Properties
open import Data.Rational.Positive
open import Data.Rational.Solver
open import Data.Rational.Order
open import Data.Rational.Base hiding (_≈_ ; _/_) renaming (_-ℚ_ to _-_ ; _+ℚ_ to _+_ ; _*ℚ_ to _*_ ; _/ℚ_ to _/_)
open import Data.Dec.Base

import Data.Int.Properties as ℤ
import Data.Int.Order as ℤ
import Data.Int.Base as ℤ
```
-->

```agda
module Analysis.Real.Base where
```

# Cauchy real numbers

The **Cauchy real numbers** are a *higher inductive-inductive
definition*. We define, mutually, a higher inductive type, and an
indexed higher inductive family over it. The higher inductive type is
the type of real numbers, and the family expresses conditions for two
real numbers to be within $\eps$ of eachother, where, here, $\eps$ is a
positive rational.

```agda
data Real   : Type
data within : Ratio⁺ → Real → Real → Type
syntax within d x y = x ∼[ d ] y

is-cauchy : (f : Ratio⁺ → Real) → Type
is-cauchy seq = (δ ε : Ratio⁺) → seq δ ∼[ δ +⁺ ε ] seq (δ +⁺ ε)

data Real where
  rat  : Ratio → Real
  lim  : ∀ s → is-cauchy s → Real
  quot : ∀ {x y} → (∀ ε → x ∼[ ε ] y) → x ≡ y
```

<!--
```agda
private variable
  q r : Ratio
  δ δ' ε' ε η : Ratio⁺
  x y : Ratio⁺ → Real
  u v : Real
```
-->

```agda
data within where
  rat-rat : distℚ q r < ε .lower → within ε (rat q) (rat r)
  rat-lim : {s : is-cauchy y} → ε ≡ δ +⁺ δ' → rat q ∼[ δ' ] y δ → within ε (rat q) (lim y s)
  lim-rat : {s : is-cauchy y} → ε ≡ δ +⁺ δ' → y δ ∼[ δ' ] rat q → within ε (lim y s) (rat q)
  lim-lim
    : {s : is-cauchy x} {s' : is-cauchy y}
    → ε ≡ δ +⁺ η +⁺ ε'
    → x δ ∼[ ε' ] y η
    → within ε (lim x s) (lim y s')
  squash : ∀ {q r} → is-prop (q ∼[ ε ] r)
```

<!--
```agda
instance
  H-Level-within : ∀ {u v ε n} → H-Level (within ε u v) (suc n)
  H-Level-within = prop-instance squash
```
-->

## Induction on the Cauchy reals

The induction-induction principle for the Cauchy reals says that, if we
can provide a case for every constructor, we can simultaneously
eliminate into a family $A$ over the reals and a ternary predicate $B$
over two elements $A(x)$, $A(y)$ and a witness that they are fibred over
$\eps$-close real numbers $x \sim_{\eps} y$.

```agda
record
  ℝ-methods
    {ℓ ℓ'} (A : Real → Type ℓ)
    (B : ∀ {ε x y} → A x → A y → x ∼[ ε ] y → Type ℓ') : Type (ℓ ⊔ ℓ')
  where
```

The cases for the reals say that we must give a case for the inclusion
of the rational numbers, and for the limits of Cauchy sequences of
reals. The 'inductive hypothesis' given to the `lim`{.Agda} case is in
the form of a *dependent Cauchy sequence*, which is valued in $A$ and
whose notion of proximity is given by $B$.

```agda
  field
    on-rat : ∀ x → A (rat x)
    on-lim
      : {c : is-cauchy x}
      → (x' : ∀ q → A (x q))
      → (c' : ∀ δ ε → B (x' δ) (x' (δ +⁺ ε)) (c δ ε))
      → A (lim x c)
```

There is a single higher case whose type says that elements $A(u)$ and
$A(v)$ over arbitrarily close reals $u$, $v$ must be identical (over the
equality $u = v$ given by their nearness), assuming that they are
arbitrarily $B$-close.

```agda
    respects
      : ∀ {w : ∀ ε → u ∼[ ε ] v} (u' : A u) (v' : A v) (w' : ∀ ε → B u' v' (w ε))
      → PathP (λ i → A (quot w i)) u' v'
```

<details>
<summary>The cases for `within`{.Agda} are similarly read off the types
of the constructors.</summary>

```agda
    has-is-prop : {u' : A u} {v' : A v} {α : within ε u v} → is-prop (B u' v' α)

    resp-rat-rat
      : (ε : Ratio⁺) (α : distℚ q r < ε .lower)
      → B (on-rat q) (on-rat r) (rat-rat {ε = ε} α)

    resp-rat-lim
      : ∀ {s : is-cauchy y} {α : within δ' (rat q) (y δ)}
      → (q' : A (rat q)) (ys : ∀ x → A (y x))
      → (c' : ∀ δ ε → B (ys δ) (ys (δ +⁺ ε)) (s δ ε))
      → (α' : B q' (ys δ) α)
      → B {δ +⁺ δ'} (on-rat q) (on-lim ys c') (rat-lim {s = s} refl α)

    resp-lim-rat
      : {s : is-cauchy y} {α : within δ' (y δ) (rat q)}
      → (q' : A (rat q)) (ys : ∀ x → A (y x))
      → (c' : ∀ δ ε → B (ys δ) (ys (δ +⁺ ε)) (s δ ε))
      → (α' : B (ys δ) q' α)
      → B {δ +⁺ δ'} (on-lim ys c') (on-rat q) (lim-rat {s = s} refl α)

    resp-lim-lim
      : {cx : is-cauchy x} {cy : is-cauchy y}
      → {α : within ε' (x δ) (y η)}
      → (x' : ∀ q → A (x q)) (cx' : ∀ δ ε → B (x' δ) (x' (δ +⁺ ε)) (cx δ ε))
      → (y' : ∀ q → A (y q)) (cy' : ∀ δ ε → B (y' δ) (y' (δ +⁺ ε)) (cy δ ε))
      → (α' : B (x' δ) (y' η) α)
      → B {(δ +⁺ η) +⁺ ε'} (on-lim x' cx') (on-lim y' cy') (lim-lim refl α)
```

</details>

These data suffice to construct sections of $A$ (`ℝ-elim`{.Agda}) and
$B$ (`∼-elim`{.Agda}). Note that the type of the section of $B$ refers
to the section of $A$.

```agda
  ℝ-elim : ∀ x → A x
  ∼-elim : ∀ {ε x y} (α : within ε x y) → B (ℝ-elim x) (ℝ-elim y) α
```

<!--
```agda
  ℝ-elim (rat x) = on-rat x
  ℝ-elim (lim s x) = on-lim (λ q → ℝ-elim (s q)) (λ δ ε → ∼-elim (x δ ε))
  ℝ-elim (quot {x} {y} w i) = respects (ℝ-elim x) (ℝ-elim y) (λ ε → ∼-elim (w ε)) i

  ∼-elim (rat-rat p ) = resp-rat-rat _ p
  ∼-elim (rat-lim {y = y} {q = q} {s = s} p α) =
    J (λ ε' p → B (ℝ-elim (rat q)) (ℝ-elim (lim y s)) (rat-lim (sym p) α))
      (resp-rat-lim _ _ _ (∼-elim α)) (sym p)
  ∼-elim (lim-rat {y = y} {q = q} {s = s} p α) =
    J (λ ε' p → B (ℝ-elim (lim y s)) (ℝ-elim (rat q)) (lim-rat (sym p) α))
      (resp-lim-rat _ _ _ (∼-elim α)) (sym p)
  ∼-elim (lim-lim {x = x} {y = y} {s = s} {s'} p α) =
    J (λ ε' p → B (ℝ-elim (lim x s)) (ℝ-elim (lim y s')) (lim-lim (sym p) α))
      (resp-lim-lim _ _ _ _ (∼-elim α)) (sym p)
  ∼-elim (squash x y i) = is-prop→pathp (λ i → has-is-prop {α = squash x y i}) (∼-elim x) (∼-elim y) i

open ℝ-methods public
```
-->

### Simpler cases

Specialising either of the type families over which one performs mutual
`Real`{.Agda}-`within`{.Agda} elimination to be constantly trivial gives
us an induction principle for the other type. For example, letting $B$
be constantly the unit type, we obtain induction over $\bR$.

```agda
ℝ-induction
  : ∀ {ℓ} {A : Real → Type ℓ}
  → (q : ∀ x → A (rat x))
  → (l : ∀ {s} {c : is-cauchy s} → (∀ ε → A (s ε)) → A (lim s c))
  → (r : ∀ {u v} {h : ∀ ε → within ε u v} (u' : A u) (v' : A v)
       → PathP (λ i → A (quot h i)) u' v')
  → ∀ x → A x
ℝ-induction q l r = ℝ-elim {B = λ _ _ _ → ⊤} λ where
  .on-rat           → q
  .on-lim   as    _ → l as
  .respects u' v' _ → r u' v'
```

<!--
```agda
  .has-is-prop      → hlevel 1
  .resp-rat-rat → _
  .resp-rat-lim → _
  .resp-lim-rat → _
  .resp-lim-lim → _
```
-->

For example, we can use `ℝ-induction`{.Agda} to show that $u$ is
arbitrarily close to itself.

```agda
∼-refl : ∀ u ε → u ∼[ ε ] u
∼-refl = ℝ-induction
  (λ ε x@(inc q ⦃ qnn ⦄) → rat-rat
    (≤-<-trans (≤-refl' distℚ-self) (from-positive qnn)))
  (λ p ε → lim-lim {ε = ε} {η = ε /⁺ 3} (ext rational!)
    (p (ε /⁺ 3) (ε /⁺ 3)))
  λ u' v' → prop!
```

This implies that `Real`{.Agda} is a [[set]], since "arbitrarily close"
is a reflexive relation valued in [[propositions]] that implies
equality.[^nosquash]

[^nosquash]:
    This theorem saves us from adding a set-truncation constructor to
    the type of real numbers. In a sense, its truncation is 'inherited'
    from the truncation constructor of `within`{.Agda}.

```agda
instance
  H-Level-ℝ : ∀ {n} → H-Level Real (suc (suc n))
  H-Level-ℝ = basic-instance 2 $
    identity-system→hlevel 1 {R = λ u v → ∀ ε → u ∼[ ε ] v} {∼-refl}
      (set-identity-system (λ _ _ → hlevel 1) quot)
      (λ _ _ → hlevel 1)
```

<details>
<summary>
Taking instead $A$ to be trivial, we obtain an induction principle on
proofs of nearness, whose type is an absolute nightmare.
</summary>

```agda
∼-induction
  : ∀ {ℓ} {B : ∀ {u v ε} → u ∼[ ε ] v → Type ℓ}
      ⦃ hl : ∀ {u v ε x} → H-Level (B {u} {v} {ε} x) 1 ⦄
  → (∀ {r q} ε (p : distℚ q r < ε .lower) → B {ε = ε} (rat-rat p))
  → (∀ {δ δ' y q} {s : is-cauchy y} {α : within δ' (rat q) (y δ)}
       (c' : ∀ δ ε → B (s δ ε)) (α' : B α)
    → B {ε = δ +⁺ δ'} (rat-lim refl α))
  → (∀ {δ δ' y q} {s : is-cauchy y} {α : within δ' (y δ) (rat q)}
       (c' : ∀ δ ε → B (s δ ε)) → (α' : B α)
    → B {ε = δ +⁺ δ'} (lim-rat refl α))
  → (∀ {x y δ η ε'} {cx : is-cauchy x} {cy : is-cauchy y} {α : within ε' (x δ) (y η)}
       (cx' : ∀ δ ε → B (cx δ ε)) (cy' : ∀ δ ε → B (cy δ ε)) (α' : B α)
    → B {ε = (δ +⁺ η) +⁺ ε'} (lim-lim refl α))
  → ∀ {u v ε} (w : u ∼[ ε ] v) → B w
∼-induction {B = B} rr rl lr ll = ∼-elim {A = λ _ → ⊤} {B = λ _ _ → B} λ where
  .has-is-prop  → hlevel 1
  .resp-rat-rat → rr
  .resp-rat-lim _ _ α β   → rl α β
  .resp-lim-rat _ _ α β   → lr α β
  .resp-lim-lim _ α _ β γ → ll α β γ
```

<!--
```agda
  .on-rat         → _
  .on-lim         → _
  .respects _ _ _ → refl
```
-->

</details>

Using $\sim$-induction, we can establish that nearness is symmetric at
any distance $\eps$.

```agda
∼-sym : ∀ {u r ε} → u ∼[ ε ] r → r ∼[ ε ] u
∼-sym = ∼-induction {B = λ {u} {v} {ε} _ → v ∼[ ε ] u}
  (λ ε p → rat-rat (subst (_< ε .lower) distℚ-sym p))
  (λ _ b → lim-rat refl b)
  (λ _ b → rat-lim refl b)
  (λ α β γ → lim-lim (ext rational!) γ)
```
