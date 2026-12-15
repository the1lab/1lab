<!--
```agda
open import Cat.Displayed.Bifibration
open import Cat.Displayed.Cocartesian
open import Cat.Displayed.Cartesian
open import Cat.Functor.Equivalence
open import Cat.Instances.Product
open import Cat.Displayed.Fibre
open import Cat.Displayed.Total
open import Cat.Displayed.Base
open import Cat.Functor.Base
open import Cat.Prelude

import Cat.Reasoning
```
-->

```agda
module Cat.Displayed.Instances.Constant
  {o ℓ o' ℓ'} (B : Precategory o ℓ) (J : Precategory o' ℓ')
  where

private
  module B = Cat.Reasoning B
  module J = Cat.Reasoning J

open Functor
open Displayed
open ∫Hom
```

# The constant bifibration

::: {.definition #constant-bifibration}
Let $\cB$ and $\cJ$ be precategories. We define the
**constant bifibration** of $\cJ$ over $\cB$ to be the [[displayed
category]] where we trivially fibre $\cJ$ over $\cB$, disregarding the
structure of $\cB$ entirely.
:::

```agda
Constant : Displayed B o' ℓ'
Constant .Ob[_]  _ = J.Ob
Constant .Hom[_] _ = J.Hom
Constant .Hom[_]-set _ = J.Hom-set
Constant .id' = J.id
Constant ._∘'_ = J._∘_
Constant .idr' = J.idr
Constant .idl' = J.idl
Constant .assoc' = J.assoc
Constant .hom[_] p f = f
Constant .coh[_] p f = refl
```

Note that the only [[cartesian morphisms]] in the constant bifibration are
the isomorphisms in $\cJ$:

```agda
constant-cartesian→is-iso
  : ∀ {x y x' y'} {f : B.Hom x y} {g : J.Hom x' y'}
  → is-cartesian Constant f g → J.is-invertible g
constant-cartesian→is-iso cart =
  J.make-invertible
    (universal B.id J.id)
    (commutes B.id J.id)
    ( sym (unique _ (J.cancell (commutes B.id J.id)))
    ∙ unique {m = B.id} J.id (J.idr _))
  where open is-cartesian cart

is-iso→constant-cartesian
  : ∀ {x y x' y'} {f : B.Hom x y} {g : J.Hom x' y'}
  → J.is-invertible g → is-cartesian Constant f g
is-iso→constant-cartesian {f = f} {g = g} is-inv = cart where
  open J.is-invertible is-inv
  open is-cartesian

  cart : is-cartesian Constant f g
  cart .universal _ h = inv J.∘ h
  cart .commutes _ h = J.cancell invl
  cart .unique {h' = h} m p = sym $
    m                     ≡⟨ J.introl invr ⟩
    (inv J.∘ g) J.∘ m     ≡⟨ J.pullr p ⟩
    inv J.∘ h             ∎
```

This implies that the constant fibration is a fibration, as $\id$ is
invertible, and also lies above every morphism in $\cB$. We could
use our lemmas from before to show this, but doing it by hand lets
us avoid an extra `id` composite when constructing the universal map.

```agda
Constant-fibration : Cartesian-fibration Constant
Constant-fibration f y = cart-lift where
  open Cartesian-lift
  open is-cartesian

  cart-lift : Cartesian-lift Constant f y
  cart-lift .x' = y
  cart-lift .lifting = J.id
  cart-lift .cartesian .universal _ g = g
  cart-lift .cartesian .commutes _ g = J.idl g
  cart-lift .cartesian .unique m p = sym p ∙ J.idl m
```

We observe a similar situation for cocartesian morphisms.

```agda
constant-cocartesian→is-iso
  : ∀ {x y x' y'} {f : B.Hom x y} {g : J.Hom x' y'}
  → is-cocartesian Constant f g → J.is-invertible g
constant-cocartesian→is-iso cocart =
  J.make-invertible
    (universal B.id J.id)
    ( sym (unique _ (J.cancelr (commutes B.id J.id)))
    ∙ unique {m = B.id} J.id (J.idl _))
    (commutes B.id J.id)
  where open is-cocartesian cocart

is-iso→constant-cocartesian
  : ∀ {x y x' y'} {f : B.Hom x y} {g : J.Hom x' y'}
  → J.is-invertible g → is-cocartesian Constant f g
is-iso→constant-cocartesian {f = f} {g = g} is-inv = cocart where
  open J.is-invertible is-inv
  open is-cocartesian

  cocart : is-cocartesian Constant f g
  cocart .universal _ h = h J.∘ inv
  cocart .commutes _ h = J.cancelr invr
  cocart .unique {h' = h} m p = sym $
    m               ≡⟨ J.intror invl ⟩
    m J.∘ g J.∘ inv ≡⟨ J.pulll p ⟩
    h J.∘ inv       ∎

Constant-opfibration : Cocartesian-fibration Constant
Constant-opfibration f x' = cocart-lift where
  open Cocartesian-lift
  open is-cocartesian

  cocart-lift : Cocartesian-lift Constant f x'
  cocart-lift .y' = x'
  cocart-lift .lifting = J.id
  cocart-lift .cocartesian .universal _ g = g
  cocart-lift .cocartesian .commutes _ g = J.idr g
  cocart-lift .cocartesian .unique m p = sym p ∙ J.idr m
```

This implies that the constant bifibration actually lives up to its name.

```agda
Constant-bifibration : is-bifibration Constant
Constant-bifibration .is-bifibration.fibration = Constant-fibration
Constant-bifibration .is-bifibration.opfibration = Constant-opfibration
```

## Fibre categories

Unsurprisingly, the [[fibre categories]] of the constant bifibration are
isomorphic to $\cJ$.

```agda
ConstantFib : ∀ x → Functor J (Fibre Constant x)
ConstantFib x .F₀ j = j
ConstantFib x .F₁ f = f
ConstantFib x .F-id = refl
ConstantFib x .F-∘ _ _ = refl

ConstantFib-is-iso : ∀ x → is-precat-iso (ConstantFib x)
ConstantFib-is-iso x .is-precat-iso.has-is-ff = id-equiv
ConstantFib-is-iso x .is-precat-iso.has-is-iso = id-equiv
```

## Total category

The [[total category]] of the constant bifibration is isomorphic to the
product of $\cB$ and $\cJ$, and the projection functor is isomorphic
to the first product projection.

```agda
Constant-total : Functor (B ×ᶜ J) (∫ Constant)
Constant-total .F₀ bj = bj
Constant-total .F₁ (f , g) = ∫hom f g
Constant-total .F-id = ∫Hom-path Constant refl refl
Constant-total .F-∘ f g = ∫Hom-path Constant refl refl

Constant-total-is-iso : is-precat-iso Constant-total
Constant-total-is-iso .is-precat-iso.has-is-ff =
  is-iso→is-equiv
    (iso (λ f → f .fst , f .snd)
    (λ _ → ∫Hom-path Constant refl refl)
    (λ _ → refl))
Constant-total-is-iso .is-precat-iso.has-is-iso = id-equiv

Constant-πᶠ-is-Fst : πᶠ Constant F∘ Constant-total ≡ Fst
Constant-πᶠ-is-Fst = Functor-path (λ _ → refl) λ _ → refl
```
