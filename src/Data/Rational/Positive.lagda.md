<!--
```agda
open import 1Lab.Prelude hiding (_+_ ; _-_ ; _*_)

open import Data.Rational.Properties
open import Data.Rational.Order
open import Data.Rational.Base hiding (_≈_ ; _/_) renaming (_-ℚ_ to _-_ ; _+ℚ_ to _+_ ; _*ℚ_ to _*_ ; _/ℚ_ to _/_)
```
-->

```agda
module Data.Rational.Positive where
```

# Positive rationals

This module defines a type `Ratio⁺`{.Agda} that packages a rational
number with a proof that it is positive.

```agda
record Ratio⁺ : Type where
  constructor inc
  field
    lower   : Ratio
    ⦃ pos ⦄ : Positive lower

open Ratio⁺ public
```

<!--
```agda
instance
  Number-Ratio⁺ : Number Ratio⁺
  Number-Ratio⁺ .Number.Constraint zero    = ⊥
  Number-Ratio⁺ .Number.Constraint (suc x) = ⊤
  Number-Ratio⁺ .Number.fromNat (suc n) = inc (fromNat (suc n))

  Extensional-ℚ⁺ : Extensional Ratio⁺ lzero
  Extensional-ℚ⁺ = injection→extensional!
    {f = Ratio⁺.lower}
    (λ {(inc x ⦃ p ⦄)} {(inc y ⦃ q ⦄)} r i → record
      { lower = r i
      ; pos = is-prop→pathp (λ i → hlevel {T = Positive (r i)} 1) p q i
      })
    Extensional-default
```
-->

```agda
infixl 9 _*⁺_ _/⁺_
infixl 8 _+⁺_
infixl 7 _≤⁺_

_≤⁺_ : Ratio⁺ → Ratio⁺ → Type
inc x ≤⁺ inc y = x ≤ y

_+⁺_ : Ratio⁺ → Ratio⁺ → Ratio⁺
(inc x +⁺ inc y) .lower = x + y
(inc x +⁺ inc y) .pos   = +ℚ-positive auto auto

_*⁺_ : Ratio⁺ → Ratio⁺ → Ratio⁺
(inc x *⁺ inc y) .lower = x * y
(inc x *⁺ inc y) .pos   = *ℚ-positive auto auto

_/⁺_ : Ratio⁺ → Ratio⁺ → Ratio⁺
(inc x /⁺ inc y ⦃ q ⦄) .lower = _/_ x y ⦃ inc (positive→nonzero q) ⦄
(inc x /⁺ inc y ⦃ q ⦄) .pos = /ℚ-positive auto auto
```
