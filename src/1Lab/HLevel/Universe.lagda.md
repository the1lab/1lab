---
description: |
  We define the univalent universe of n-types and compute its h-level.
---
<!--
```agda
open import 1Lab.Path.IdentitySystem
open import 1Lab.Function.Embedding
open import 1Lab.HLevel.Closure
open import 1Lab.Type.Sigma
open import 1Lab.Univalence
open import 1Lab.Type.Pi
open import 1Lab.HLevel
open import 1Lab.Equiv
open import 1Lab.Path
open import 1Lab.Type
```
-->

```agda
module 1Lab.HLevel.Universe where
```

<!--
```agda
private variable
  ℓ : Level
  A B C : Type ℓ
```
-->

# Universes of $n$-types {defines="universes-of-n-types"}

A common phenomenon in higher category theory is that the collection of
all $n$-categories in a given universe $\ell$ assembles into an
$(n+1)$-category in the successor universe $1+\ell$:

* The collection of all sets ($0$-categories) is a ($1$-)category;
* The collection of all ($1$-)categories is a $2$-category;
* The collection of all $2$-categories is a $3$-category;

Because of the [[univalence axiom]], the same phenomenon can be observed
in homotopy type theory: The subuniverse of $\ell$ consisting of all
$n$-types is a $(n+1)$-type in $\ell+1$. That means: the universe of
propositions is a set, the universe of sets is a groupoid, the universe
of groupoids is a bigroupoid, and so on.

::: terminology
The terminological warning given when introducing [[h-levels]] bears
repeating here: a type of h-level $n$ is an **$(n-2)$-type**, not an
$n$-type.
:::

## h-Levels of equivalences

As warmup, we prove that if $A$ and $B$ are types of h-level $n$, then
so is the type of equivalences $A \simeq B$. For the case where $n$ is a
successor, this only depends on the h-level of $B$. This is because,
for $n \ge 1$, $A \simeq B$ has the same h-level as $A \to B$, which is
the same as $B$.

<!--
```agda
_ = is-contr
```
-->

```agda
≃-is-hlevelʳ : (n : Nat) → is-hlevel B (suc n) → is-hlevel (A ≃ B) (suc n)
≃-is-hlevelʳ n Bhl =
  Σ-is-hlevel (suc n)
    (fun-is-hlevel (suc n) Bhl)
    λ f → is-prop→is-hlevel-suc (is-equiv-is-prop f)
```

For the `zero`{.Agda} case, we're asked to provide a proof of
`contractibility`{.Agda ident=is-contr} of `A ≃ B`, given that `A` and
`B` are contractible. We reduce this to showing that it is an inhabited
proposition: it is a proposition by the reasoning above for $n = 1$,
and it is inhabited because any two contractible types are equivalent.

```agda
≃-is-hlevel : (n : Nat) → is-hlevel A n → is-hlevel B n → is-hlevel (A ≃ B) n
≃-is-hlevel zero Ahl Bhl = is-prop∙→is-contr
  (≃-is-hlevelʳ zero (is-contr→is-prop Bhl))
  (is-contr→≃ Ahl Bhl)
≃-is-hlevel (suc n) _ Bhl = ≃-is-hlevelʳ n Bhl
```

<!--
```agda
≃-is-hlevelˡ : (n : Nat) → is-hlevel A (suc n) → is-hlevel (A ≃ B) (suc n)
≃-is-hlevelˡ n ahl = Equiv→is-hlevel (suc n) e⁻¹≃ (≃-is-hlevelʳ n ahl)
```
-->

## h-Levels of paths

Univalence states that the type $X ≡ Y$ is equivalent to $X \simeq Y$.
Since the latter is of h-level $n$ when $X$ and $Y$ are, then
so is the former:

```agda
≡-is-hlevel : (n : Nat) → is-hlevel A n → is-hlevel B n → is-hlevel (A ≡ B) n
≡-is-hlevel n Ahl Bhl = equiv→is-hlevel n ua univalence⁻¹ (≃-is-hlevel n Ahl Bhl)
```

## Universes

We refer to the type of types of h-level $n$ and universe level $\ell$
as `Typeʰ n ℓ`.

```agda
record Typeʰ n ℓ : Type (lsuc ℓ) where
  no-eta-equality
  constructor el
  field
    ∣_∣   : Type ℓ
    is-tr : is-hlevel ∣_∣ n
```

<!--
```agda
  infix 100 ∣_∣
  instance
    H-Level-n-type : ∀ {k} → H-Level ∣_∣ (n + k)
    H-Level-n-type = basic-instance n is-tr

open Typeʰ using (∣_∣ ; is-tr ; H-Level-n-type) public
```
-->

Like mentioned in the introduction, the main theorem of this section is
that `Typeʰ n ℓ` is a type of h-level $n+1$. We take a detour first and
establish a characterisation of paths for `Typeʰ`{.Agda}: Since
`is-tr`{.Agda} is a proposition, paths in `Typeʰ`{.Agda} are determined
by paths of the underlying types.

```agda
n-path : {n : Nat} {X Y : Typeʰ n ℓ} → ∣ X ∣ ≡ ∣ Y ∣ → X ≡ Y
n-path f i .∣_∣ = f i
n-path {n = n} {X} {Y} f i .is-tr =
  is-prop→pathp (λ i → is-hlevel-is-prop {A = f i} n) (X .is-tr) (Y .is-tr) i

∣-∣-ids : ∀ {ℓ n} → is-identity-system {A = Typeʰ n ℓ} (λ A B → ∣ A ∣ ≡ ∣ B ∣) λ _ → refl
∣-∣-ids .to-path = n-path
∣-∣-ids .to-path-over p i j = p (i ∧ j)

∣-∣-is-embedding : ∀ {ℓ n} → is-embedding {A = Typeʰ n ℓ} ∣_∣
∣-∣-is-embedding = identity-system→embedding ∣_∣ ∣-∣-ids
```

By univalence, these paths correspond to _equivalences_ of the underlying types:

```agda
n-ua : {n : Nat} {X Y : Typeʰ n ℓ} → ∣ X ∣ ≃ ∣ Y ∣ → X ≡ Y
n-ua f = n-path (ua f)

n-ua-is-equiv : {n : Nat} {X Y : Typeʰ n ℓ} → is-equiv (n-ua {ℓ} {n} {X} {Y})
n-ua-is-equiv = ∘-is-equiv
  (identity-system-gives-path ∣-∣-ids .snd)
  (inverse-is-equiv univalence)

n-univalence : {n : Nat} {X Y : Typeʰ n ℓ} → (∣ X ∣ ≃ ∣ Y ∣) ≃ (X ≡ Y)
n-univalence = n-ua , n-ua-is-equiv
```

Since h-levels are closed under equivalence, and we already have an
upper bound on the h-level of $X \simeq Y$ when $Y$ has h-level $n$, we
know that `Typeʰ n ℓ` has h-level $n+1$:

```agda
abstract
  Typeʰ-is-hlevel : ∀ n → is-hlevel (Typeʰ n ℓ) (suc n)
  Typeʰ-is-hlevel zero x y = n-ua
    ((λ _ → y .is-tr .centre) , is-contr→is-equiv (x .is-tr) (y .is-tr))
  Typeʰ-is-hlevel (suc n) x y =
    Equiv→is-hlevel (suc n) (n-univalence e⁻¹) (≃-is-hlevelʳ n (y .is-tr))
```

We give the first four universes their usual names.

```agda
Contr Prop Set Groupoid : ∀ ℓ → Type (lsuc ℓ)
Contr    = Typeʰ 0
Prop     = Typeʰ 1
Set      = Typeʰ 2
Groupoid = Typeʰ 3
```

Since lifting preserves homotopy levels by `Lift-is-hlevel`{.Agda}, it
restricts to a function between matching homotopy levels in different
type universes.

```agda
Liftʰ : ∀ {a} n ℓ (A : Typeʰ n a) → Typeʰ n (a ⊔ ℓ)
Liftʰ n ℓ A .∣_∣ = Lift ℓ ∣ A ∣
Liftʰ n ℓ A .is-tr = Lift-is-hlevel n (A .is-tr)
```

<!--
```agda
Liftʰ-is-embedding : ∀ {ℓ} n ℓ' → is-embedding {A = Typeʰ n ℓ} (Liftʰ n ℓ')
Liftʰ-is-embedding n ℓ' = cancellable→embedding λ {A} {B} →
  Liftʰ n ℓ' A ≡ Liftʰ n ℓ' B   ≃⟨ n-univalence e⁻¹ ⟩
  Lift ℓ' ∣ A ∣ ≃ Lift ℓ' ∣ B ∣ ≃⟨ ≃-ap Lift-≃ Lift-≃ ⟩
  ∣ A ∣ ≃ ∣ B ∣                 ≃⟨ n-univalence ⟩
  A ≡ B                         ≃∎

Typeʰ-square
  : ∀ {ℓ} {n}
  → {w x y z : Typeʰ n ℓ}
  → {p : x ≡ w} {q : x ≡ y} {s : w ≡ z} {r : y ≡ z}
  → Square (ap ∣_∣ p) (ap ∣_∣ q) (ap ∣_∣ s) (ap ∣_∣ r)
  → Square p q s r
Typeʰ-square sq i j .∣_∣ = sq i j
Typeʰ-square {p = p} {q} {s} {r} sq i j .is-tr =
  is-prop→squarep (λ i j → is-hlevel-is-prop {A = sq i j} _)
    (ap is-tr p) (ap is-tr q) (ap is-tr s) (ap is-tr r) i j

n-ua-square
  : ∀ {ℓ} {n}
  → {w x y z : Typeʰ n ℓ}
  → {p : ∣ x ∣ ≃ ∣ w ∣} {q : ∣ x ∣ ≃ ∣ y ∣} {s : ∣ w ∣ ≃ ∣ z ∣} {r : ∣ y ∣ ≃ ∣ z ∣}
  → Path (∣ x ∣ → ∣ z ∣) (λ a → s .fst (p .fst a)) (λ a → r .fst (q .fst a))
  → Square (n-ua {X = x} {w} p) (n-ua {X = x} {y} q) (n-ua {X = w} {z} s) (n-ua r)
n-ua-square x = Typeʰ-square (ua-square x)

n-ua-triangle
  : ∀ {ℓ n} {A B C : Typeʰ n ℓ} {e : ∣ A ∣ ≃ ∣ B ∣} {f : ∣ A ∣ ≃ ∣ C ∣} {g : ∣ B ∣ ≃ ∣ C ∣}
  → Path (∣ A ∣ → ∣ C ∣) (f .fst) (λ x → g .fst (e .fst x))
  → Triangle (n-ua {X = A} {B} e) (n-ua {Y = C} f) (n-ua g)
n-ua-triangle α = Typeʰ-square (ua-triangle α)
```
-->
