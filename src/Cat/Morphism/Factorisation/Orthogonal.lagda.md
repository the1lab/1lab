<!--
```agda
open import Cat.Functor.Adjoint.Reflective
open import Cat.Functor.WideSubcategory
open import Cat.Morphism.Factorisation
open import Cat.Morphism.Orthogonal
open import Cat.Morphism.Duality
open import Cat.Functor.Adjoint
open import Cat.Morphism.Class
open import Cat.Morphism.Lifts
open import Cat.Prelude

import Cat.Functor.Reasoning.FullyFaithful
import Cat.Functor.Reasoning
import Cat.Reasoning
```
-->

```agda
module Cat.Morphism.Factorisation.Orthogonal where
```

# Orthogonal factorisation systems {defines="orthogonal-factorisation-system"}

Suppose you have some category $\cC$ and you, inspired by the wisdom
of King Solomon, want to chop every morphism in half. An **orthogonal factorisation
system** $(L, R)$ on $\cC$ will provide a tool for doing so, in a
particularly coherent way. Here, $L$ and $R$ are predicates on the space
of morphisms of $C$. First, we package the data of an [[$(L, R)$-factorisation|factorisation]]
of a morphism $f : a \to b$.

```agda
record is-ofs
  {o ℓ ℓl ℓr}
  (C : Precategory o ℓ)
  (L : Arrows C ℓl)
  (R : Arrows C ℓr) : Type (o ⊔ ℓ ⊔ ℓl ⊔ ℓr) where
```

<!--
```agda
  private
    module C = Cat.Reasoning C
    module R = Arrows R
    module L = Arrows L
  open C
  open Factorisation
```
-->

```agda
  field
    factor : ∀ {a b} (f : C.Hom a b) → Factorisation C L R f
```

In addition to mandating that every map $f : a \to b$ factors as a map
$f : a \xto{l} m(f) \xto{r} b$ where $l \in L$ and $r \in R$, the classes
must satisfy the following properties:

- Every isomorphism is in both $L$ and in $R$^[We'll see, in a bit, that
the converse is true, too.].

- Both classes are stable under composition: if $f \in L$ and $g \in L$,
then $(g \circ f) \in L$, and likewise for $R$.

```agda
    is-iso→in-L : ∀ {a b} (f : C.Hom a b) → C.is-invertible f → f ∈ L
    L-is-stable
      : ∀ {a b c} (f : C.Hom b c) (g : C.Hom a b) → f ∈ L → g ∈ L
      → (f C.∘ g) ∈ L

    is-iso→in-R : ∀ {a b} (f : C.Hom a b) → C.is-invertible f → f ∈ R
    R-is-stable
      : ∀ {a b c} (f : C.Hom b c) (g : C.Hom a b) → f ∈ R → g ∈ R
      → (f C.∘ g) ∈ R
```

Most importantly, the class $L$ is [[orthogonal|orthogonality]] to $R$, i.e:
for every $l \in L$ and $r \in R$, we have $l \ortho r$.[^ortho]

[^ortho]: As we shall shortly see, $L$ is actually *exactly* the class of
morphisms that is left orthogonal to $R$ and vice-versa for $R$.

```agda
    L⊥R : Orthogonal C L R
```

The canonical example of an orthogonal factorisation system is the
([[surjective|surjections-between-sets]], [[injective|embedding]])
factorisation system on the [[category of sets]], which uniquely factors
a function $f : A \to B$ through the image of $f$.[^regular]

[^regular]: This factorisation system is a special case of the
([[strong epimorphism]], [[monomorphism]]) orthogonal factorisation
system on a [[regular category]].

<!--
```agda
  id∈L : ∀ {x} → C.id {x} ∈ L
  id∈L = is-iso→in-L C.id C.id-invertible

  id∈R : ∀ {x} → C.id {x} ∈ R
  id∈R = is-iso→in-R C.id C.id-invertible

  L-subcat : Wide-subcat C ℓl
  L-subcat .Wide-subcat.P f = f ∈ L
  L-subcat .Wide-subcat.P-prop f = hlevel 1
  L-subcat .Wide-subcat.P-id = id∈L
  L-subcat .Wide-subcat.P-∘ = L-is-stable _ _

  R-subcat : Wide-subcat C ℓr
  R-subcat .Wide-subcat.P f = f ∈ R
  R-subcat .Wide-subcat.P-prop f = hlevel 1
  R-subcat .Wide-subcat.P-id = id∈R
  R-subcat .Wide-subcat.P-∘ = R-is-stable _ _
```
-->

The first thing we observe is that factorisations for a morphism are
unique. Working in precategorical generality, we weaken this to
essential uniqueness: Given two factorisations of $f$ we exhibit an
isomorphism between their replacements $m(f)$, $m'(f)$ which commutes
with both the `left`{.Agda} morphism and the `right`{.Agda}
morphism. We reproduce the proof from [@Borceux:vol1, §5.5].

```agda
  factorisation-essentially-unique
    : ∀ {a b} (f : C.Hom a b) (fa1 fa2 : Factorisation C L R f)
    → Σ[ f ∈ fa1 .mid C.≅ fa2 .mid ]
        ( (f .C.to C.∘ fa1 .left ≡ fa2 .left)
        × (fa1 .right C.∘ f .C.from ≡ fa2 .right))
  factorisation-essentially-unique f fa1 fa2 = C.make-iso (upq .fst) (vp'q' .fst)
    vu=id uv=id , upq .snd .fst , vp'q' .snd .snd
    where
```

Suppose that $f = r \circ l$ and $f = r' \circ l'$ are both
$(L,R)$-factorisations of $f$. We use the fact that $l \ortho r'$ and
$l' \ortho r$ to get maps $u, v$ satisfying $ur = r'$, $r'u = r$, $vl =
l'$, and $l'v = l$.

```agda
    upq =
      L⊥R _ (fa1 .left∈L) _ (fa2 .right∈R) _ _
        (sym (fa1 .factors) ∙ fa2 .factors) .centre

    vp'q' = L⊥R _ (fa2 .left∈L) _ (fa1 .right∈R) _ _
      (sym (fa2 .factors) ∙ fa1 .factors) .centre
```

To show that $u$ and $v$ are inverses, fit first $l$ and $r$ into a
lifting diagram like the one below. Since $l \ortho r$, we have that the
space of diagonals $m(f) \to m(f)$ is contractible, hence a proposition,
and since both $vu$ and the identity are in that diagonal, $uv =
\id$.

~~~{.quiver}
\begin{tikzcd}
  a && {m(f)} \\
  \\
  {m(f)} && b
  \arrow["l", from=1-1, to=1-3]
  \arrow["l"', from=1-1, to=3-1]
  \arrow["r", from=1-3, to=3-3]
  \arrow["\id", shift left=2, from=3-1, to=1-3]
  \arrow["vu"', shift right=2, from=3-1, to=1-3]
  \arrow["r"', from=3-1, to=3-3]
\end{tikzcd}
~~~

```agda
    vu=id : upq .fst C.∘ vp'q' .fst ≡ C.id
    vu=id = ap fst $ is-contr→is-prop
      (L⊥R _ (fa2 .left∈L) _ (fa2 .right∈R) _ _ refl)
      ( upq .fst C.∘ vp'q' .fst
      , C.pullr (vp'q' .snd .fst) ∙ upq .snd .fst
      , C.pulll (upq .snd .snd) ∙ vp'q' .snd .snd
      ) (C.id , C.idl _ , C.idr _)
```

A dual argument works by making a lifting square with $l'$ and $r'$ as
its faces. We omit it for brevity.  By the characterisation of path
spaces in categories, this implies that factorisations of a fixed
morphism are a proposition.

<!--
```agda
    uv=id : vp'q' .fst C.∘ upq .fst ≡ C.id
    uv=id = ap fst $ is-contr→is-prop
      (L⊥R _ (fa1 .left∈L) _ (fa1 .right∈R) _ _ refl)
      ( vp'q' .fst C.∘ upq .fst
      , C.pullr (upq .snd .fst) ∙ vp'q' .snd .fst
      , C.pulll (vp'q' .snd .snd) ∙ upq .snd .snd
      ) (C.id , C.idl _ , C.idr _)
```
-->

```agda
  factorisation-unique
    : ∀ {a b} (f : C.Hom a b) → is-category C → is-prop (Factorisation C L R f)
  factorisation-unique f c-cat x y = go where
    isop1p2 = factorisation-essentially-unique f x y

    p = Univalent.Hom-pathp-reflr-iso c-cat {q = isop1p2 .fst} (isop1p2 .snd .fst)
    q = Univalent.Hom-pathp-refll-iso c-cat {p = isop1p2 .fst} (isop1p2 .snd .snd)

    go : x ≡ y
    go i .mid   = c-cat .to-path (isop1p2 .fst) i
    go i .left  = p i
    go i .right = q i
```

<!--
```agda
    go i .left∈L  = is-prop→pathp (λ i → is-tr (L · (p i))) (x .left∈L) (y .left∈L) i
    go i .right∈R = is-prop→pathp (λ i → is-tr (R · (q i))) (x .right∈R) (y .right∈R) i
    go i .factors =
      is-prop→pathp (λ i → C.Hom-set _ _ f (q i C.∘ p i)) (x .factors) (y .factors) i
```
-->

As a passing observation, note that the intersection $L \cap R$ is
precisely the class of isomorphisms of $f$. Every isomorphism is in both
classes, by the definition, and if a morphism is in both classes, it is
orthogonal to itself, hence an isomorphism.

```agda
  in-intersection→is-iso
    : ∀ {a b} (f : C.Hom a b) → f ∈ L → f ∈ R → C.is-invertible f
  in-intersection→is-iso f f∈L f∈R = self-orthogonal→invertible C f $ L⊥R f f∈L
    f f∈R

  in-intersection≃is-iso
    : ∀ {a b} (f : C.Hom a b) → C.is-invertible f ≃ (f ∈ L × f ∈ R)
  in-intersection≃is-iso f = prop-ext!
    (λ fi → is-iso→in-L f fi , is-iso→in-R f fi)
    λ { (a , b) → in-intersection→is-iso f a b }
```

The final observation is that the class $L$ is precisely $^\bot R$, the
class of morphisms left-orthogonal to those in $R$. One direction is by
definition, and the other is rather technical. Let's focus on the
technical one.

```agda
  ⊥R→L
    : ∀ {a b} (f : C.Hom a b)
    → Orthogonal C f R
    → f ∈ L
  ⊥R→L f ortho = subst (_∈ L) (sym (fa .factors)) $ L-is-stable _ _ m∈L
    (fa .left∈L) where
```

Suppose that $f$ is left-orthogonal to every $r \in R$, and write out
the $(L,R)$-factorisation $f = r \circ l$. Mikan's syntax insists that
we start with the conclusion: we'll show that $r$ is in $L$, and since
$L$ is closed under composition, so is $f$. Since $f$ is orthogonal to
$r$, we can fit it into a lifting diagram

~~~{.quiver}
\[\begin{tikzcd}
  a && {m(f)} \\
  \\
  b && b
  \arrow["l", from=1-1, to=1-3]
  \arrow["f"', from=1-1, to=3-1]
  \arrow["r", from=1-3, to=3-3]
  \arrow["g", dashed, from=3-1, to=1-3]
  \arrow["\id"', from=3-1, to=3-3]
\end{tikzcd}\]
~~~

and make note of the diagonal filler $g : B \to r(f)$, and that it
satisfies $gf=e$ and $mg = \id$.

```agda
      fa = factor f
      gpq = ortho (fa .right) (fa .right∈R) (fa .left) C.id (C.idl _ ∙ (fa .factors))
```

We'll show $gr = \id$ by fitting it into a lifting diagram. But
since $l \ortho r$, the factorisation is unique, and $gr = \id$, as
needed.

~~~{.quiver}
\[\begin{tikzcd}
  a && {m(f)} \\
  \\
  {m(f)} && b
  \arrow["l", from=1-1, to=1-3]
  \arrow["l"', from=1-1, to=3-1]
  \arrow["r", from=1-3, to=3-3]
  \arrow["gr", shift left=2, from=3-1, to=1-3]
  \arrow["\id"', shift right=2, from=3-1, to=1-3]
  \arrow["r"', from=3-1, to=3-3]
\end{tikzcd} \]
~~~

```agda
      gm=id : gpq .centre .fst C.∘ (fa .right) ≡ C.id
      gm=id = ap fst $ is-contr→is-prop
        (L⊥R _ (fa .left∈L) _ (fa .right∈R) _ _ refl)
        ( _ , C.pullr (sym (fa .factors)) ∙ gpq .centre .snd .fst
        , C.cancell (gpq .centre .snd .snd)) (C.id , C.idl _ , C.idr _)
```

Think back to the conclusion we wanted to reach: $r$ is in $L$, so since
$f = r \circ l$ and $R$ is stable, so is $f$!

```agda
      m∈L : fa .right ∈ L
      m∈L = is-iso→in-L (fa .right) $
        C.make-invertible (gpq .centre .fst) (gpq .centre .snd .snd) gm=id
```

<!--
```agda
  L-is-⊥R
    : ∀ {a b} (f : C.Hom a b)
    → (f ∈ L) ≃ Orthogonal C f R
  L-is-⊥R f = prop-ext! (λ f∈L m m∈R → L⊥R f f∈L m m∈R) (⊥R→L f)

  left-cancel→⊥R
    : ∀ {a b c} {f : Hom a b} {g : Hom b c}
    → (g ∘ f) ∈ L
    → f ∈ L
    → Orthogonal C g R
  left-cancel→⊥R {f = f} {g} gf∈L f∈L m m∈R u v sq = contr sol  λ l →
    Σ-prop-path! $ is-ctr l where
      lifting : is-contr $ Lifting C (g ∘ f) m (u ∘ f) v
      lifting = L⊥R (g ∘ f) gf∈L m m∈R (u ∘ f) v $ extendl sq

      lifting' : is-contr $ Lifting C f m (u ∘ f) (v ∘ g)
      lifting' = L⊥R f f∈L m m∈R (u ∘ f) (v ∘ g) $
        sym (assoc _ _ _) ∙ extendl sq

      open Σ (centre lifting) renaming (fst to w)

      sol : Lifting C g m u v
      sol .fst = w
      sol .snd .fst = ap fst $ is-contr→is-prop lifting'
        (λ where
          .fst → w ∘ g
          .snd .fst → sym (assoc _ _ _) ∙ lifting .centre .snd .fst
          .snd .snd → pulll $ lifting .centre .snd .snd)
        λ where
          .fst → u
          .snd .fst → refl
          .snd .snd → sym sq
      sol .snd .snd = lifting .centre .snd .snd

      is-ctr : (l : Lifting C g m u v) → w ≡ (l .fst)
      is-ctr l =  ap fst $ lifting .paths λ where
        .fst → l .fst
        .snd .fst → pulll $ l .snd .fst
        .snd .snd → l .snd .snd
```
-->

The canonical example of an $(L,R)$-factorisation system is the
collection of epi- and monomorphisms in the [[category of sets]]. Like
epimorphisms, $L$ has the property that if it contains $g\circ f$ and
$f$, then it must also contain $g$.

```agda
  L-cancelr
    : ∀ {a b c} {f : Hom a b} {g : Hom b c}
    → (g ∘ f) ∈ L
    → f ∈ L
    → g ∈ L
  L-cancelr {f = f} {g} gf∈L f∈L = ⊥R→L g $ left-cancel→⊥R gf∈L f∈L
```

## Duality

Any OFS $(L, R)$ on $\cC$ gives an OFS $(R, L)$ on $\cC\op$.

```agda
  op : is-ofs (C ^op) R.op L.op
  op = record where
    factor f = record
      { Factorisation (factor f) renaming
          (right to left; left to right; right∈R to left∈L; left∈L to right∈R)
      }
    is-iso→in-L f inv       = is-iso→in-R f $ co-invertible→invertible _ inv
    L-is-stable _ _ f∈L g∈L = R-is-stable _ _ g∈L f∈L
    is-iso→in-R f inv       = is-ofs.is-iso→in-L f $ co-invertible→invertible _ inv
    R-is-stable _ _ f∈L g∈L = is-ofs.L-is-stable _ _ g∈L f∈L
    L⊥R f fr g gl u v sq = Equiv→is-hlevel 0 (Σ-ap-snd λ _ → ×-swap) $
      L⊥R g gl f fr v u $ sym sq
```

<!--
```agda

open is-ofs 
  using ( factorisation-essentially-unique ; L-is-⊥R 
        ; in-intersection→is-iso; in-intersection≃is-iso) 
  public

module _
  {o ℓ ℓl ℓr}
  {C : Precategory o ℓ}
  {L : Arrows C ℓl} {R : Arrows C ℓr}
  (ofs : is-ofs C L R) where

  private
    open module C = Cat.Reasoning C
    module ofs = is-ofs ofs
    module ofs^op = is-ofs ofs.op
    variable
      a b c : Ob
```
-->

This allows us to recover a number of useful results. In particular, that
morphisms in $R$ are precisely those orthogonal to $L$ and that $R$ has
the left cancellation property.

```agda
  R-is-⊥L : (f : C.Hom a b) → (f ∈ R) ≃ (Orthogonal C L f)
  R-cancell
    : {f : Hom a b} {g : Hom b c}
    → (g ∘ f) ∈ R
    → g ∈ R
    → f ∈ R
```

<!--
```agda
  R-is-⊥L f = prop-ext! (λ f∈R g g∈L → ofs.L⊥R g g∈L f f∈R) λ o → ofs^op.⊥R→L
    f λ g g∈L u v sq → Equiv→is-hlevel 0 (Σ-ap-snd λ _ → ×-swap) $ o g g∈L v u $
      sym sq
  R-cancell = ofs^op.L-cancelr
```
-->

## Reflecting orthogonal factorisations systems

Let $\cD$ be a category equipped with an orthogonal factorisation system $(L, R)$,
and $\iota : \cC \to \cD$ be a [[reflective subcategory]] of $\cD$ with reflector
$r \dashv \iota$. If $L \subseteq (\iota \circ r)^{*}L$ and $R \subseteq (\iota \circ r)^{*}R$,
then $(\iota^{*}L, \iota^{*}R)$ forms an orthogonal factorisation system on $\cC$.

<!--
```agda
module _
  {oc ℓc od ℓd ℓld ℓrd}
  {C : Precategory oc ℓc} {D : Precategory od ℓd}
  {L : Arrows D ℓld} {R : Arrows D ℓrd}
  {ι : Functor C D} {r : Functor D C}
  where
```
-->

```agda
  reflect-ofs
    : (r⊣ι : r ⊣ ι)
    → is-reflective r⊣ι
    → L ⊆ F-restrict-arrows (ι F∘ r) L
    → R ⊆ F-restrict-arrows (ι F∘ r) R
    → is-ofs D L R
    → is-ofs C (F-restrict-arrows ι L) (F-restrict-arrows ι R)
  reflect-ofs r⊣ι ι-ff ι∘r-in-L ι∘r-in-R D-ofs = C-ofs where
```

<!--
```agda
    module C = Cat.Reasoning C
    module D where
      open Cat.Reasoning D public
      open is-ofs D-ofs public

    module ι = Cat.Functor.Reasoning.FullyFaithful ι ι-ff
    module r = Cat.Functor.Reasoning r
    open _⊣_ r⊣ι

    open is-ofs
    open Factorisation
```
-->

First, some preliminaries. Note that $\iota^*(L)$ is closed under composition
and inverses, as $\iota$ preserves isomorphisms and is functorial.

```agda
    is-iso→in-ι^*L
      : ∀ {a b} (f : C.Hom a b)
      → C.is-invertible f
      → ι.₁ f ∈ L
    is-iso→in-ι^*L f f-inv = D.is-iso→in-L (ι.F₁ f) (ι.F-map-invertible f-inv)

    ι^*L-is-stable
      : ∀ {a b c} (f : C.Hom b c) (g : C.Hom a b)
      → ι.₁ f ∈ L → ι.₁ g ∈ L
      → ι.₁ (f C.∘ g) ∈ L
    ι^*L-is-stable f g ι[f]∈L ι[g]∈L =
      subst (_∈ L) (sym (ι.F-∘ f g)) $
      D.L-is-stable (ι.F₁ f) (ι.F₁ g) ι[f]∈L ι[g]∈L
```

A similar argument lets us conclude that $\iota^{*}(R)$ is also
closed under composition and inverses.

```agda
    is-iso→in-ι^*R
      : ∀ {a b} (f : C.Hom a b)
      → C.is-invertible f
      → ι.₁ f ∈ R
    is-iso→in-ι^*R f f-inv = D.is-iso→in-R (ι.F₁ f) (ι.F-map-invertible f-inv)

    ι^*R-is-stable
      : ∀ {a b c} (f : C.Hom b c) (g : C.Hom a b)
      → ι.₁ f ∈ R → ι.₁ g ∈ R
      → ι.₁ (f C.∘ g) ∈ R
    ι^*R-is-stable f g ι[f]∈R ι[g]∈R =
      subst (_∈ R) (sym (ι.F-∘ f g)) $
      D.R-is-stable (ι.F₁ f) (ι.F₁ g) ι[f]∈R ι[g]∈R
```

Next, recall that if $r \dashv \iota$ is reflective, then the counit
of the adjunction must be invertible.

```agda
    ε-inv : ∀ (x : C.Ob) → C.is-invertible (ε x)
    ε-inv x = is-reflective→counit-is-invertible r⊣ι ι-ff

    module ε (x : C.Ob) = C.is-invertible (ε-inv x)
```

With those preliminaries out of the way, we can get into the meat of the proof.
We've already proved the requisite closure properties of $\iota^{*}(L)$ and $\iota^{*}(R)$,
so we can get that out of the way.

```agda
    C-ofs : is-ofs C (F-restrict-arrows ι L) (F-restrict-arrows ι R)
    C-ofs .is-iso→in-L = is-iso→in-ι^*L
    C-ofs .L-is-stable = ι^*L-is-stable
    C-ofs .is-iso→in-R = is-iso→in-ι^*R
    C-ofs .R-is-stable = ι^*R-is-stable
```

Moreover, $\iota^{*}(L)$ and $\iota^{*}(R)$ are orthogonal, as fully faithful
functors reflect orthogonality.

```agda
    C-ofs .L⊥R f ι[f]∈L g ι[g]∈R = ff→reflect-orthogonal ι ι-ff $
      D.L⊥R (ι.₁ f) ι[f]∈L (ι.₁ g) ι[g]∈R
```

The final step is the most difficult. Let $f : \cC(a, b)$ be a morphism in $\cC$:
we somehow need to factor it into a $u : \cC(a, x)$ and $v : \cC(x, b)$
with $\iota(u) \in L$ and $\iota(v) \in R$.

We start by factoring $\iota(f)$ into a $u : \cD(\iota(a), x)$ and $v : \cD(x, \iota(b))$.
We can take an adjoint transpose of $u$ to find a map $\cC(r(x), b)$, but this same trick
does not work for $u$. Luckily the counit $\eps : \cC(r(\iota(x)), x)$ is invertible, so
we can transpose $u$ to a map in $\cC$ via $r(u) \circ \eps^{-1} : \cC(a, r(x))$.

```agda
    C-ofs .factor {a} {b} f = f-factor where
      module ι[f] = Factorisation (D.factor (ι.₁ f))

      f-factor : Factorisation C (F-restrict-arrows ι L) (F-restrict-arrows ι R) f
      f-factor .mid = r.₀ ι[f].mid
      f-factor .left = r.₁ ι[f].left C.∘ ε.inv a
      f-factor .right = ε b C.∘ r.₁ ι[f].right
```

A bit of quick algebra shows that these two transposes actually factor $f$.

```agda
      f-factor .factors =
        f                                                        ≡⟨ C.intror (ε.invl a) ⟩
        f C.∘ ε _ C.∘ ε.inv a                                    ≡⟨ C.extendl (sym $ counit.is-natural a b f) ⟩
        ε b C.∘ r.F₁ (ι.₁ f) C.∘ ε.inv a                         ≡⟨ C.push-inner (r.expand ι[f].factors) ⟩
        (ε b C.∘ r.₁ ι[f].right) C.∘ (r.₁ ι[f].left C.∘ ε.inv a) ∎
```

Finally, we need to show that $\iota(r(u) \circ \eps^{-1}) \in L$ and
$\iota(\eps \circ r(v)) \in R$. Both $\iota(L)$ and $\iota(R)$ are
closed under inverses and composition, so it suffices to show that
$\iota(r(u)) \in L$ and $\iota(r(v)) \in R$. By assumption, we
have $L \subseteq (\iota \circ r)^{*}(L)$ and $R \subseteq (\iota \circ r)^{*}(R)$,
so it suffices to show that $u \in L$ and $v \in R$. This follows from the
construction of $u$ and $v$ via an $(L,R)$ factorisation, which completes the proof.

```agda
      f-factor .left∈L = ι^*L-is-stable (r.₁ ι[f].left) (ε.inv a)
        (ι∘r-in-L ι[f].left ι[f].left∈L)
        (is-iso→in-ι^*L (ε.inv a) (ε.op a))
      f-factor .right∈R = ι^*R-is-stable (ε b) (r.₁ ι[f].right)
        (is-iso→in-ι^*R (ε b) (ε-inv b))
        (ι∘r-in-R ι[f].right ι[f].right∈R)
```
