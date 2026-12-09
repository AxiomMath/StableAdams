module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.TruncatedPrecomposition
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Families of truncated maps over a parameter simplicial set

For truncated simplicial objects `V W` of a category `D` and a simplicial set `T`, a family
`Fam V W T` is a natural family of maps `V_c ⟶ W_c` indexed by the simplices of `tr T`
(`Functor.HomObj`). Truncated homotopies are families over `Δ[1]`.

* `Fam.restr`: restriction along a map of parameter spaces; `Fam.const`; `Fam.precomp`,
  `Fam.postcomp`; `Fam.map`: image under a functor `D ⥤ D'`;
* for truncated simplicial sets, `tfMap Θ : tr (A ⊗ T) ⟶ tr B`, and the action
  `starF Θ g : (A ⊗ K) ⊗ T ⟶ E` on maps `g : B ⊗ K ⟶ E` into an `N`-coskeletal `E`, compatible
  with restriction (`starF_restr`), constants (`starF_const`), post- and precomposition.
-/

noncomputable section

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace Families

variable {D : Type u} [Category.{v} D] {n : ℕ}

/-- A **family of truncated maps** parametrized by a simplicial set. -/
abbrev Fam (V W : SimplicialObject.Truncated D n) (T : SSet.{v}) : Type _ :=
  Functor.HomObj V W ((SimplicialObject.truncation n).obj T)

variable {V W : SimplicialObject.Truncated D n} {T T' : SSet.{v}}

/-- Restriction of a family along a map of parameter spaces. -/
def Fam.restr (Θ : Fam V W T) (s : T' ⟶ T) : Fam V W T' where
  app c t := Θ.app c (s.app _ t)
  naturality {c d} φ t := by
    have e : ((SimplicialObject.truncation n).obj T).map φ (s.app _ t) =
        s.app _ (((SimplicialObject.truncation n).obj T').map φ t) :=
      (ConcreteCategory.congr_hom (s.naturality _) t).symm
    rw [← e]
    exact Θ.naturality φ (s.app _ t)

lemma Fam.restr_app (Θ : Fam V W T) (s : T' ⟶ T) (c) (t) :
    (Θ.restr s).app c t = Θ.app c (s.app _ t) := rfl

lemma Fam.restr_restr {T'' : SSet.{v}} (Θ : Fam V W T) (s : T' ⟶ T) (s' : T'' ⟶ T') :
    (Θ.restr s).restr s' = Θ.restr (s' ≫ s) := rfl

/-- The constant family. -/
def Fam.const (f : V ⟶ W) (T : SSet.{v}) : Fam V W T where
  app c _ := f.app c
  naturality φ _ := f.naturality φ

/-- Precomposition. -/
def Fam.precomp {V' : SimplicialObject.Truncated D n} (Θ : Fam V W T) (p : V' ⟶ V) : Fam V' W T where
  app c t := p.app c ≫ Θ.app c t
  naturality {c d} φ t := by
    rw [← Category.assoc, p.naturality, Category.assoc, Θ.naturality, Category.assoc]

/-- Postcomposition. -/
def Fam.postcomp {W' : SimplicialObject.Truncated D n} (Θ : Fam V W T) (q : W ⟶ W') : Fam V W' T where
  app c t := Θ.app c t ≫ q.app c
  naturality {c d} φ t := by
    rw [← Category.assoc, Θ.naturality, Category.assoc, q.naturality, Category.assoc]

/-- Image under a functor. -/
def Fam.map {D' : Type*} [Category D'] (Θ : Fam V W T) (F : D ⥤ D') :
    Fam (V ⋙ F) (W ⋙ F) T where
  app c t := F.map (Θ.app c t)
  naturality {c d} φ t := by
    change F.map (V.map φ) ≫ F.map (Θ.app d _) = F.map (Θ.app c t) ≫ F.map (W.map φ)
    rw [← F.map_comp, ← F.map_comp, Θ.naturality]

lemma Fam.map_restr {D' : Type*} [Category D'] (Θ : Fam V W T) (F : D ⥤ D') (s : T' ⟶ T) :
    (Θ.map F).restr s = (Θ.restr s).map F := rfl

/-- A truncated homotopy as a family over `Δ[1]`. -/
abbrev Fam.ofTP {f g : V ⟶ W} (H : TPHomotopy f g) : Fam V W Δ[1] := H.H

/-! ### The action on maps into a coskeletal target -/

open MapStar CoskTest

variable {N : ℕ}

/-- The truncated map `tr (A ⊗ T) ⟶ tr B` of a family. -/
def tfMap {A B : SSet.{v}} {T : SSet.{v}}
    (Θ : Fam ((SimplicialObject.truncation N).obj A) ((SimplicialObject.truncation N).obj B) T) :
    (SimplicialObject.truncation N).obj (A ⊗ T) ⟶ (SimplicialObject.truncation N).obj B where
  app c := TypeCat.ofHom fun q => Θ.app c q.2 q.1
  naturality c d φ := by
    ext q
    exact ConcreteCategory.congr_hom (Θ.naturality φ q.2) q.1

/-- The rearrangement `(A ⊗ K) ⊗ T ⟶ (A ⊗ T) ⊗ K`. -/
def swapT (A K T : SSet.{v}) : (A ⊗ K) ⊗ T ⟶ (A ⊗ T) ⊗ K :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫
      CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _))
    (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)

variable {E : SSet.{v}} [SimplicialObject.IsCoskeletal E N]

/-- **The action of a family on maps into a coskeletal target.** -/
def starF {A B K : SSet.{v}}
    (Θ : Fam ((SimplicialObject.truncation N).obj A) ((SimplicialObject.truncation N).obj B) T)
    (g : B ⊗ K ⟶ E) : (A ⊗ K) ⊗ T ⟶ E :=
  swapT A K T ≫ star (tfMap Θ) g

lemma tfMap_restr {A B : SSet.{v}}
    (Θ : Fam ((SimplicialObject.truncation N).obj A) ((SimplicialObject.truncation N).obj B) T)
    (s : T' ⟶ T) :
    tfMap (Θ.restr s) = (SimplicialObject.truncation N).map (A ◁ s) ≫ tfMap Θ := by
  ext; rfl

lemma starF_restr {A B K : SSet.{v}}
    (Θ : Fam ((SimplicialObject.truncation N).obj A) ((SimplicialObject.truncation N).obj B) T)
    (s : T' ⟶ T) (g : B ⊗ K ⟶ E) :
    ((A ⊗ K) ◁ s) ≫ starF Θ g = starF (Θ.restr s) g := by
  have e : ((A ⊗ K) ◁ s) ≫ swapT A K T = swapT A K T' ≫ ((A ◁ s) ▷ K) :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  rw [starF, ← Category.assoc, e, Category.assoc, ← star_tr (N := N), ← star_comp, ← tfMap_restr,
    starF]

lemma tfMap_const {A B : SSet.{v}}
    (u : (SimplicialObject.truncation N).obj A ⟶ (SimplicialObject.truncation N).obj B) :
    tfMap (Fam.const u T) = (SimplicialObject.truncation N).map (CartesianMonoidalCategory.fst A T) ≫ u := by
  ext; rfl

lemma starF_const {A B K : SSet.{v}}
    (u : (SimplicialObject.truncation N).obj A ⟶ (SimplicialObject.truncation N).obj B)
    (g : B ⊗ K ⟶ E) :
    starF (Fam.const u T) g = CartesianMonoidalCategory.fst (A ⊗ K) T ≫ star u g := by
  have e : swapT A K T ≫ (CartesianMonoidalCategory.fst A T ▷ K) =
      CartesianMonoidalCategory.fst (A ⊗ K) T :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  rw [starF, tfMap_const, star_comp, star_tr, ← Category.assoc, e]

lemma tfMap_postcomp {A B C : SSet.{v}}
    (Θ : Fam ((SimplicialObject.truncation N).obj A) ((SimplicialObject.truncation N).obj B) T)
    (q : (SimplicialObject.truncation N).obj B ⟶ (SimplicialObject.truncation N).obj C) :
    tfMap (Θ.postcomp q) = tfMap Θ ≫ q := by
  ext; rfl

lemma starF_postcomp {A B C K : SSet.{v}}
    (Θ : Fam ((SimplicialObject.truncation N).obj A) ((SimplicialObject.truncation N).obj B) T)
    (q : (SimplicialObject.truncation N).obj B ⟶ (SimplicialObject.truncation N).obj C)
    (g : C ⊗ K ⟶ E) : starF (Θ.postcomp q) g = starF Θ (star q g) := by
  rw [starF, starF, tfMap_postcomp, star_comp]

lemma tfMap_precomp {A A' B : SSet.{v}}
    (Θ : Fam ((SimplicialObject.truncation N).obj A) ((SimplicialObject.truncation N).obj B) T)
    (p : (SimplicialObject.truncation N).obj A' ⟶ (SimplicialObject.truncation N).obj A) :
    tfMap (Θ.precomp p) = trTensor p T ≫ tfMap Θ := by
  ext; rfl

lemma whiskerRight_starF {A A' B K : SSet.{v}} (v : A' ⟶ A)
    (Θ : Fam ((SimplicialObject.truncation N).obj A) ((SimplicialObject.truncation N).obj B) T)
    (g : B ⊗ K ⟶ E) :
    ((v ▷ K) ▷ T) ≫ starF Θ g = starF (Θ.precomp ((SimplicialObject.truncation N).map v)) g := by
  have e : ((v ▷ K) ▷ T) ≫ swapT A K T = swapT A' K T ≫ ((v ▷ T) ▷ K) :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  rw [starF, ← Category.assoc, e, Category.assoc, ← star_tr (N := N), ← star_comp, starF,
    tfMap_precomp, trTensor_tr]

end Families

end StableAdams.EtaleHomotopyType
