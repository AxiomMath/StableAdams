module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/- Adapted from the Stacks Project Lean formalization (AxiomMath/stacks-project, revision
   cb8adde2807a287278af6fc53e566f57d64789a2). -/

/-!
# Simplicial objects from towers of truncated simplicial objects

A simplicial object of `C` is a functor `SimplexCategoryᵒᵖ ⥤ C`, while an `n`-truncated simplicial
object is a functor `(SimplexCategory.Truncated n)ᵒᵖ ⥤ C`, where `SimplexCategory.Truncated n` is
the full subcategory of `SimplexCategory` on the objects `⦋m⦌` with `m ≤ n`. Every object of
`SimplexCategory` lies in `SimplexCategory.Truncated n` for `n` its length, and the truncated
categories are nested, so a simplicial object is nothing more than a compatible family of
`n`-truncated simplicial objects, one for each `n`. This file provides the direction *from* a
compatible family *to* a simplicial object.

Mathlib has `CategoryTheory.SimplicialObject.truncation n` and
`CategoryTheory.SimplicialObject.Truncated.trunc`, together with the skeleton and coskeleton
adjunctions `skAdj` and `coskAdj`, but nothing relating a simplicial object to the *whole* family
of its truncations. The obstacle is that `SimplicialObject.Truncated C n` is a different category
for each `n`, so the compatibility between consecutive stages is a statement about objects of two
different categories.

## Main definitions

* `CategoryTheory.SimplicialObject.TruncatedTower`: a family `level n : Truncated C n` together
  with an equality identifying the `n`-truncation of `level (n + 1)` with `level n`.
* `CategoryTheory.SimplicialObject.TruncatedTower.assemble`: the simplicial object assembled from
  such a tower.
* `CategoryTheory.SimplicialObject.TruncatedIsoTower`: the same data with the compatibility
  weakened from an equality to an isomorphism, together with the comparison isomorphisms
  `levelIsoLe` and `ptIso` between its stages.

## Main results

* `CategoryTheory.SimplicialObject.TruncatedTower.truncation_obj_assemble`: the `n`-truncation of
  `X.assemble` is `X.level n`, on the nose.

## Implementation notes

The construction is forced to be degreewise. The object of `X.assemble` in degree `a` is read off
the stage `level a.len` at the minimal level where `a` lives, and a morphism `a ⟶ b` is read off
any single stage `level n` with `n` above both lengths; `mapAt_eq` says the result does not depend
on that choice, which is what makes `assemble` functorial. Taking `n = a.len ⊔ b.len` for the
definition and then transporting with `mapAt_eq` is cheaper than trying to fix one global level.

Two things make this work and are worth recording, since both are definitional rather than
proved. First, restriction along `SimplexCategory.Truncated.incl` and
`SimplexCategory.Truncated.inclusion` only changes the proof component of a
`ObjectProperty.FullSubcategory` object, so `((Truncated.trunc C n m h).obj Y).obj (op ⟨a, ha⟩)`
is *definitionally* `Y.obj (op ⟨a, ha'⟩)`, and likewise on morphisms; proof irrelevance does the
rest. Second, `Truncated.trunc` is definitionally transitive and definitionally the identity at
`n = n`. So the only genuine transport in the strict version is along the equality of functors
supplied by the tower, handled once in `mapAt_eq_of_le` via `Functor.congr_hom`.

The isomorphism-compatible version `TruncatedIsoTower` cannot use `Functor.congr_hom`, and the
same information has to be carried by a coherent family of comparison isomorphisms `levelIsoLe`,
built with `Nat.leRec`.

No universe is narrowed: `C : Type u` with `[Category.{v} C]` throughout, as in
`Mathlib.AlgebraicTopology.SimplicialObject.Basic`.

## References

The Stacks project's chapter on simplicial methods defines truncated simplicial objects in
[Stacks, Tag 0180](https://stacks.math.columbia.edu/tag/0180) and develops the skeleton and
coskeleton functors, but states no result identifying a simplicial object with the family of all
of its truncations; nothing here carries a Stacks tag. The closest statement,
[Stacks, Tag 018A](https://stacks.math.columbia.edu/tag/018A), is a different one -- it produces
the untruncated object as a pointwise right Kan extension from one-step extendability -- and is
already available in this library.
-/

@[expose] public section

open CategoryTheory Opposite SimplexCategory

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

/-- A morphism `f : a ⟶ b` of `SimplexCategoryᵒᵖ` between objects of length at most `n`, read as a
morphism of `(SimplexCategory.Truncated n)ᵒᵖ`. -/
abbrev homAt {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (n : ℕ)
    (ha : a.unop.len ≤ n) (hb : b.unop.len ≤ n) :
    (op ⟨a.unop, ha⟩ : (SimplexCategory.Truncated n)ᵒᵖ) ⟶ op ⟨b.unop, hb⟩ :=
  Quiver.Hom.op (ObjectProperty.homMk (X := ⟨b.unop, hb⟩) (Y := ⟨a.unop, ha⟩) f.unop)

/-- A tower of truncated simplicial objects of `C`: an `n`-truncated simplicial object for every
`n`, each one the `n`-truncation of the next. -/
structure TruncatedTower (C : Type u) [Category.{v} C] where
  /-- The `n`-th stage of the tower. -/
  level (n : ℕ) : SimplicialObject.Truncated C n
  /-- The `n`-truncation of the `(n + 1)`-st stage is the `n`-th stage. -/
  trunc_level_succ (n : ℕ) :
    (Truncated.trunc C (n + 1) n).obj (level (n + 1)) = level n

namespace TruncatedTower

variable (X : TruncatedTower C)

/-- Any stage of the tower restricts to any lower stage. -/
theorem trunc_level {m n : ℕ} (h : m ≤ n) :
    (Truncated.trunc C n m h).obj (X.level n) = X.level m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      rw [show (Truncated.trunc C (n + 1) m (hn.trans (Nat.le_succ n))).obj (X.level (n + 1))
            = (Truncated.trunc C n m hn).obj
                ((Truncated.trunc C (n + 1) n (Nat.le_succ n)).obj (X.level (n + 1))) from rfl,
        X.trunc_level_succ n, ih]

/-- The object of the assembled simplicial object in degree `a`, read off the stage of the tower
at the length of `a`. -/
def pt (a : SimplexCategoryᵒᵖ) : C := (X.level a.unop.len).obj (op ⟨a.unop, le_rfl⟩)

/-- Every stage above the length of `a` computes `X.pt a`. -/
theorem level_obj_eq {a : SimplexCategoryᵒᵖ} {n : ℕ} (h : a.unop.len ≤ n) :
    (X.level n).obj (op ⟨a.unop, h⟩) = X.pt a :=
  Functor.congr_obj (X.trunc_level h) (op ⟨a.unop, le_rfl⟩)

/-- The action of the assembled simplicial object on a morphism, read off the stage `level n`. -/
def mapAt {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (n : ℕ)
    (ha : a.unop.len ≤ n) (hb : b.unop.len ≤ n) : X.pt a ⟶ X.pt b :=
  eqToHom (X.level_obj_eq ha).symm ≫ (X.level n).map (homAt f n ha hb) ≫
    eqToHom (X.level_obj_eq hb)

/-- Passing to a higher stage of the tower does not change `mapAt`. -/
theorem mapAt_eq_of_le {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) {m n : ℕ} (hmn : m ≤ n)
    (ha : a.unop.len ≤ m) (hb : b.unop.len ≤ m)
    (ha' : a.unop.len ≤ n) (hb' : b.unop.len ≤ n) :
    X.mapAt f n ha' hb' = X.mapAt f m ha hb := by
  have e₁ : (X.level n).obj (op (⟨a.unop, ha'⟩ : SimplexCategory.Truncated n))
      = (X.level m).obj (op (⟨a.unop, ha⟩ : SimplexCategory.Truncated m)) :=
    Functor.congr_obj (X.trunc_level hmn) (op ⟨a.unop, ha⟩)
  have e₂ : (X.level n).obj (op (⟨b.unop, hb'⟩ : SimplexCategory.Truncated n))
      = (X.level m).obj (op (⟨b.unop, hb⟩ : SimplexCategory.Truncated m)) :=
    Functor.congr_obj (X.trunc_level hmn) (op ⟨b.unop, hb⟩)
  have key : (X.level n).map (homAt f n ha' hb')
      = eqToHom e₁ ≫ (X.level m).map (homAt f m ha hb) ≫ eqToHom e₂.symm :=
    Functor.congr_hom (X.trunc_level hmn) (homAt f m ha hb)
  rw [mapAt, mapAt, key]
  simp

/-- `mapAt` does not depend on the chosen stage of the tower. -/
theorem mapAt_eq {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) {m n : ℕ}
    (ha : a.unop.len ≤ m) (hb : b.unop.len ≤ m)
    (ha' : a.unop.len ≤ n) (hb' : b.unop.len ≤ n) :
    X.mapAt f m ha hb = X.mapAt f n ha' hb' := by
  rw [X.mapAt_eq_of_le f (sup_le ha hb) le_sup_left le_sup_right ha hb,
    X.mapAt_eq_of_le f (sup_le ha' hb') le_sup_left le_sup_right ha' hb']

@[simp]
theorem mapAt_id (a : SimplexCategoryᵒᵖ) (n : ℕ) (ha : a.unop.len ≤ n) :
    X.mapAt (𝟙 a) n ha ha = 𝟙 (X.pt a) := by
  rw [mapAt, show homAt (𝟙 a) n ha ha = 𝟙 _ from rfl]
  simp

theorem mapAt_comp {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (n : ℕ)
    (ha : a.unop.len ≤ n) (hb : b.unop.len ≤ n) (hc : c.unop.len ≤ n) :
    X.mapAt (f ≫ g) n ha hc = X.mapAt f n ha hb ≫ X.mapAt g n hb hc := by
  rw [mapAt, mapAt, mapAt,
    show homAt (f ≫ g) n ha hc = homAt f n ha hb ≫ homAt g n hb hc from rfl]
  simp

/-- The simplicial object assembled from a tower of truncated simplicial objects. -/
@[simps obj]
def assemble : SimplicialObject C where
  obj a := X.pt a
  map {a b} f := X.mapAt f (a.unop.len ⊔ b.unop.len) le_sup_left le_sup_right
  map_id a := by
    rw [X.mapAt_eq (𝟙 a) le_sup_left le_sup_right le_rfl le_rfl, X.mapAt_id]
  map_comp {a b c} f g := by
    rw [X.mapAt_eq (f ≫ g) le_sup_left le_sup_right
        (le_sup_of_le_left (le_sup_left (b := b.unop.len)))
        (le_sup_right (a := a.unop.len ⊔ b.unop.len)),
      X.mapAt_eq f le_sup_left le_sup_right
        (le_sup_of_le_left (le_sup_left (b := b.unop.len)))
        (le_sup_of_le_left (le_sup_right (a := a.unop.len))),
      X.mapAt_eq g le_sup_left le_sup_right
        (le_sup_of_le_left (le_sup_right (a := a.unop.len)))
        (le_sup_right (a := a.unop.len ⊔ b.unop.len)),
      X.mapAt_comp]

theorem assemble_map {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (n : ℕ)
    (ha : a.unop.len ≤ n) (hb : b.unop.len ≤ n) :
    X.assemble.map f = X.mapAt f n ha hb :=
  X.mapAt_eq f le_sup_left le_sup_right ha hb

/-- The `n`-truncation of the assembled simplicial object is the `n`-th stage of the tower. -/
theorem truncation_obj_assemble (n : ℕ) :
    (truncation n).obj X.assemble = X.level n := by
  refine Functor.ext (fun a => (X.level_obj_eq (a := op a.unop.obj) a.unop.property).symm)
    (fun a b u => ?_)
  rw [show ((truncation n).obj X.assemble).map u
      = X.assemble.map (Quiver.Hom.op u.unop.hom) from rfl,
    X.assemble_map _ n a.unop.property b.unop.property, mapAt]
  rfl

end TruncatedTower

/-- A tower of truncated simplicial objects of `C` in which each stage is identified with the
truncation of the next only up to isomorphism. -/
structure TruncatedIsoTower (C : Type u) [Category.{v} C] where
  /-- The `n`-th stage of the tower. -/
  level (n : ℕ) : SimplicialObject.Truncated C n
  /-- The `n`-truncation of the `(n + 1)`-st stage is isomorphic to the `n`-th stage. -/
  levelIso (n : ℕ) : (Truncated.trunc C (n + 1) n).obj (level (n + 1)) ≅ level n

namespace TruncatedIsoTower

variable (X : TruncatedIsoTower C)

/-- The comparison isomorphism from any stage of the tower down to any lower stage, obtained by
composing the one-step isomorphisms. -/
def levelIsoLe {m : ℕ} : {n : ℕ} → (h : m ≤ n) →
    ((Truncated.trunc C n m h).obj (X.level n) ≅ X.level m) :=
  Nat.leRec (motive := fun n h => (Truncated.trunc C n m h).obj (X.level n) ≅ X.level m)
    (Iso.refl _)
    (fun {k} h ih => (Truncated.trunc C k m h).mapIso (X.levelIso k) ≪≫ ih)

/-- The object of the assembled simplicial object in degree `a`, read off the stage of the tower
at the length of `a`. -/
def pt (a : SimplexCategoryᵒᵖ) : C := (X.level a.unop.len).obj (op ⟨a.unop, le_rfl⟩)

/-- The comparison isomorphism from any stage above the length of `a` to `X.pt a`. -/
def ptIso {a : SimplexCategoryᵒᵖ} {n : ℕ} (h : a.unop.len ≤ n) :
    (X.level n).obj (op ⟨a.unop, h⟩) ≅ X.pt a :=
  (X.levelIsoLe h).app (op ⟨a.unop, le_rfl⟩)

/-- The action of the assembled simplicial object on a morphism, read off the stage `level n`. -/
def mapAt {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (n : ℕ)
    (ha : a.unop.len ≤ n) (hb : b.unop.len ≤ n) : X.pt a ⟶ X.pt b :=
  (X.ptIso ha).inv ≫ (X.level n).map (homAt f n ha hb) ≫ (X.ptIso hb).hom

end TruncatedIsoTower

end CategoryTheory.SimplicialObject
