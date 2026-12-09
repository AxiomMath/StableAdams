module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import StableAdams.CategoryTheory.Sites.Hypercover.CechAugmentation
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.PosetModel
import StableAdams.CategoryTheory.Sites.Hypercover.BaseChange
import StableAdams.CategoryTheory.Sites.Hypercover.AugmentedCechNerve
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechNerveHypercover
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid hypercoverings of a scheme

A rigid hypercovering of a scheme `X` (in the separated-neighbourhood convention of the
rigid covers) is a simplicial object `W` of `Sch/X` together with, in every degree, a rigid
separated cover of the matching object whose total space is identified with the term of `W`,
compatibly with the matching map: in degree `0` a rigid cover `A₀` of `X` with
`W₀ ≅ ∐ₓ (A₀)ₓ` over `X`; in degree `n + 1` a rigid cover `Aₙ₊₁` of the matching object
`M_{n+1} W = (cosk_n W)_{n+1}` with `W_{n+1} ≅ ∐ₓ (Aₙ₊₁)ₓ` over `M_{n+1} W`.

Main result: when `Ω` receives the residue fields of `X` and of every matching object, a rigid
hypercovering is an étale hypercovering (Stacks 09X8).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

variable (Ω : Type u) [Field Ω]

/-- The matching object `M_{n+1} W = (cosk_n W)_{n+1}` of a simplicial object over `X`. -/
abbrev matchingObj {X : Scheme.{u}} (W : SimplicialObject (Over X)) (n : ℕ) : Scheme.{u} :=
  (((SimplicialObject.cosk n).obj W).obj (op ⦋n + 1⦌)).left

/-- The matching map `W_{n+1} ⟶ M_{n+1} W`. -/
abbrev matchingHom {X : Scheme.{u}} (W : SimplicialObject (Over X)) (n : ℕ) :
    (W.obj (op ⦋n + 1⦌)).left ⟶ matchingObj W n :=
  (((SimplicialObject.coskAdj n).unit.app W).app (op ⦋n + 1⦌)).left

/-- **A rigid hypercovering of a scheme.** -/
structure RigidHypercover (X : Scheme.{u}) where
  /-- The underlying simplicial object over `X`. -/
  W : SimplicialObject (Over X)
  /-- The rigid cover of `X` in degree zero. -/
  A₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X
  /-- The identification of `W₀` with the total space of `A₀`. -/
  e₀ : (W.obj (op ⦋0⦌)).left ≅ A₀.total
  w₀ : e₀.hom ≫ A₀.totalMap = (W.obj (op ⦋0⦌)).hom
  /-- The rigid covers of the matching objects. -/
  A : ∀ n : ℕ, StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (matchingObj W n)
  /-- The identifications of `W_{n+1}` with the total spaces. -/
  e : ∀ n : ℕ, (W.obj (op ⦋n + 1⦌)).left ≅ (A n).total
  w : ∀ n : ℕ, (e n).hom ≫ (A n).totalMap = matchingHom W n

variable {Ω}

omit [Field Ω] in
lemma singleton_iso_comp_mem (J : Pretopology Scheme.{u}) {Y Z T : Scheme.{u}} (i : Y ≅ Z)
    (g : Z ⟶ T) (hg : Presieve.singleton g ∈ J T) : Presieve.singleton (i.hom ≫ g) ∈ J T :=
  singleton_comp_mem J _ _ (J.has_isos _) hg

/-- **Rigid hypercoverings are étale hypercoverings.** -/
theorem RigidHypercover.isHypercoveringAugmentation {X : Scheme.{u}} (R : RigidHypercover Ω X)
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))
    (hΩ : ∀ (n : ℕ) (z : matchingObj R.W n),
      Nonempty ((matchingObj R.W n).residueField z ⟶ CommRingCat.of Ω)) :
    IsHypercoveringAugmentation Scheme.etalePretopology (R.W ⋙ Over.forget X)
      (overAugmentation R.W) := by
  have hm : ∀ n : ℕ, Presieve.singleton (matchingHom R.W n) ∈
      Scheme.etalePretopology (matchingObj R.W n) := fun n => by
    rw [← R.w n]
    exact singleton_iso_comp_mem _ _ _
      (RigidCover.singleton_totalMap_mem_etalePretopology (hΩ n) (R.A n))
  refine ⟨?_, ?_, fun n _ => hm n⟩
  · change Presieve.singleton (R.W.obj (op ⦋0⦌)).hom ∈ Scheme.etalePretopology X
    rw [← R.w₀]
    exact singleton_iso_comp_mem _ _ _
      (RigidCover.singleton_totalMap_mem_etalePretopology hΩ₀ R.A₀)
  · exact singleton_oneSimplexToFiberProduct_mem _ (R.W ⋙ Over.forget X) (overAugmentation R.W)
      (hm 0)

namespace RigidHypercover

variable {X : Scheme.{u}}

/-- Morphisms of rigid hypercoverings: maps of simplicial objects over `X` which, in every
degree, are induced by maps of rigid covers over the identity of `X` (degree `0`) or over the
induced map of matching objects (degree `n + 1`), hence preserve all marks. -/
@[ext]
structure Hom (R R' : RigidHypercover Ω X) where
  /-- The underlying map of simplicial objects. -/
  f : R.W ⟶ R'.W
  h₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (𝟙 X) R.A₀ R'.A₀
  hw₀ : R.e₀.inv ≫ (f.app (op ⦋0⦌)).left ≫ R'.e₀.hom = h₀.total
  h : ∀ n : ℕ, StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver
    ((((SimplicialObject.cosk n).map f).app (op ⦋n + 1⦌)).left) (R.A n) (R'.A n)
  hw : ∀ n : ℕ, (R.e n).inv ≫ (f.app (op ⦋n + 1⦌)).left ≫ (R'.e n).hom = (h n).total

/-- The map of matching objects induced by a map of simplicial objects depends only on its
restriction to degrees `≤ n`. -/
lemma cosk_map_eq_of_truncation {W W' : SimplicialObject (Over X)} {f g : W ⟶ W'} (n : ℕ)
    (hfg : ∀ k ≤ n, f.app (op ⦋k⦌) = g.app (op ⦋k⦌)) :
    (SimplicialObject.cosk n).map f = (SimplicialObject.cosk n).map g := by
  have : (SimplicialObject.truncation n).map f = (SimplicialObject.truncation n).map g := by
    ext ⟨⟨m, hm⟩⟩ : 2
    exact hfg m.len hm
  change (SimplicialObject.Truncated.cosk n).map ((SimplicialObject.truncation n).map f) =
    (SimplicialObject.Truncated.cosk n).map ((SimplicialObject.truncation n).map g)
  rw [this]

/-- **Rigid hypercoverings form a preorder**: there is at most one morphism between two of them. -/
instance (R R' : RigidHypercover Ω X) : Subsingleton (Hom R R') := by
  constructor
  intro φ ψ
  have key : ∀ n k, k ≤ n → φ.f.app (op ⦋k⦌) = ψ.f.app (op ⦋k⦌) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      apply Over.OverMorphism.ext
      have h := φ.hw₀.trans ((congrArg StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total
        (Subsingleton.elim φ.h₀ ψ.h₀)).trans ψ.hw₀.symm)
      exact (cancel_mono R'.e₀.hom).1 ((cancel_epi R.e₀.inv).1 h)
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · exact ih k (by omega)
      obtain rfl : k = n + 1 := by omega
      apply Over.OverMorphism.ext
      have hc := cosk_map_eq_of_truncation n ih
      have hb : (((SimplicialObject.cosk n).map φ.f).app (op ⦋n + 1⦌)).left =
          (((SimplicialObject.cosk n).map ψ.f).app (op ⦋n + 1⦌)).left := by rw [hc]
      have h := (φ.hw n).trans ((StableAdams.EtaleHomotopyType.RigidCover.total_eq_of_eq hb (φ.h n)
        (ψ.h n)).trans (ψ.hw n).symm)
      exact (cancel_mono (R'.e n).hom).1 ((cancel_epi (R.e n).inv).1 h)
  have hf : φ.f = ψ.f := NatTrans.ext (funext fun m => key m.unop.len m.unop.len le_rfl)
  obtain ⟨f, h₀, _, h, _⟩ := φ
  obtain ⟨f', h₀', _, h', _⟩ := ψ
  obtain rfl : f = f' := hf
  obtain rfl : h₀ = h₀' := Subsingleton.elim _ _
  obtain rfl : h = h' := funext fun _ => Subsingleton.elim _ _
  rfl

/-- Identity morphisms. -/
noncomputable def Hom.id (R : RigidHypercover Ω X) : Hom R R where
  f := 𝟙 _
  h₀ := (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom (𝟙 R.A₀))
  hw₀ := by
    rw [NatTrans.id_app, Over.id_left, Category.id_comp, Iso.inv_hom_id,
      SimplicialRigidCover.total_ofHom, StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom_id]
  h n := (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom (𝟙 (R.A n))).congr (by
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Over.id_left])
  hw n := by
    rw [NatTrans.id_app, Over.id_left, Category.id_comp, Iso.inv_hom_id]
    refine (StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom_id _).symm.trans ?_
    rw [← SimplicialRigidCover.total_ofHom]
    exact StableAdams.EtaleHomotopyType.RigidCover.total_eq_of_eq (by
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Over.id_left]) _ _

/-- Composition of morphisms. -/
noncomputable def Hom.comp {R R' R'' : RigidHypercover Ω X} (φ : Hom R R') (ψ : Hom R' R'') :
    Hom R R'' where
  f := φ.f ≫ ψ.f
  h₀ := (φ.h₀.comp ψ.h₀).congr (by simp)
  hw₀ := by
    rw [NatTrans.comp_app, Over.comp_left]
    have : R.e₀.inv ≫ ((φ.f.app (op ⦋0⦌)).left ≫ (ψ.f.app (op ⦋0⦌)).left) ≫ R''.e₀.hom =
        (R.e₀.inv ≫ (φ.f.app (op ⦋0⦌)).left ≫ R'.e₀.hom) ≫
          (R'.e₀.inv ≫ (ψ.f.app (op ⦋0⦌)).left ≫ R''.e₀.hom) := by simp
    rw [this, φ.hw₀, ψ.hw₀, ← StableAdams.EtaleHomotopyType.RigidCover.total_comp]
    exact StableAdams.EtaleHomotopyType.RigidCover.total_eq_of_eq (by simp) _ _
  h n := ((φ.h n).comp (ψ.h n)).congr (by
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Over.comp_left])
  hw n := by
    rw [NatTrans.comp_app, Over.comp_left]
    have : (R.e n).inv ≫ ((φ.f.app (op ⦋n + 1⦌)).left ≫ (ψ.f.app (op ⦋n + 1⦌)).left) ≫
        (R''.e n).hom = ((R.e n).inv ≫ (φ.f.app (op ⦋n + 1⦌)).left ≫ (R'.e n).hom) ≫
          ((R'.e n).inv ≫ (ψ.f.app (op ⦋n + 1⦌)).left ≫ (R''.e n).hom) := by simp
    rw [this, φ.hw n, ψ.hw n, ← StableAdams.EtaleHomotopyType.RigidCover.total_comp]
    exact StableAdams.EtaleHomotopyType.RigidCover.total_eq_of_eq (by
      rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Over.comp_left]) _ _

/-- **The category `HRR(X)` of rigid hypercoverings** (a preorder). -/
noncomputable instance : Category (RigidHypercover Ω X) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

variable (Ω X) in
/-- The rigid hypercovering type of a scheme: `R ↦ π₀(W_•)` on `HRR(X)`. -/
noncomputable def hyperType : RigidHypercover Ω X ⥤ SSet.{u} where
  obj R := (R.W ⋙ Over.forget X) ⋙ pi0
  map φ := Functor.whiskerRight (Functor.whiskerRight φ.f (Over.forget X)) pi0
  map_id R := by
    change Functor.whiskerRight (Functor.whiskerRight (𝟙 R.W) (Over.forget X)) pi0 = 𝟙 _
    simp
  map_comp φ ψ := by
    change Functor.whiskerRight (Functor.whiskerRight (φ.f ≫ ψ.f) (Over.forget X)) pi0 = _
    simp

variable (Ω X) in
/-- The homotopy-limit rigid hypercovering type `holim_{HRR(X)} (π₀ W ⋙ C) : SSet.{u+1}`. -/
noncomputable abbrev hyperEtC (C : SSet.{u} ⥤ SSet.{u}) : SSet.{u + 1} :=
  (HoLim.holim (RigidHypercover Ω X)).obj (hyperType Ω X ⋙ C)

end RigidHypercover

end StableAdams.EtaleHomotopyType

end
