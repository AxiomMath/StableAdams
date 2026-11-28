module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.RectificationFoldAction
public import StableAdams.AlgebraicTopology.GammaSpace.May.Special
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Γ-fold action of the singular-nerve May Γ-space through a strict lift

For a special Γ-space `B` (universe `0`):

* **`actH_of_lift`**: if a strict map `L : B(𝟏) → B(𝟐)` lifts `x ↦ (v, x)` through the Segal map, the Γ-fold action
  `actH v` is `H_q(L ≫ B(fold))` (no homotopy inverse is needed).

For the singular-nerve May Γ-space `maySingGamma P` of a continuous permutative category `P` and an object `v₀`:

* `pairFam P v₀ : 𝒜 → 𝒜^{𝟐 ∖ 0}`, `x ↦ (v₀, x)`; `section_restriction`: the ordered-tensor section is a
  strict section of the singleton restriction, as continuous internal functors;
* `singNerveMap_singBase`, `singNerveMap_const`: `B_sing` of a functor carries base simplices to base simplices, and a
  constant functor to the constant base simplex;
* **`Lmay P v₀ = ε ⋙ pairFam v₀ ⋙ J : 𝒜(𝟏) → 𝒜(𝟐)`** and **`segal_Lmay`**: `B_sing(Lmay v₀)` lifts `x ↦ (σ v₀, x)`
  through the actual Segal map of `maySingGamma P`, `σ v₀` the base vertex of the object `σ(v₀)` of `𝒜(𝟏)`;
* **`actH_may`**: hence the Γ-fold action of `σ(v₀)` on `H_q(B_sing 𝒜(𝟏))` is `H_q` of the strict map
  `B_sing(Lmay v₀) ≫ B_sing(fold)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-! ### Strict lifts through the Segal map -/

/-- **The Γ-fold action through a strict lift.** -/
theorem actH_of_lift (B : GammaSpace.{0}) (hB : B.IsSpecial)
    (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌)
    (L : PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1)) ⟶ PtSSet.toSSet.obj (B.obj.obj (FinPt.of 2)))
    (hL : L ≫ B.segalMap 2 = inclV _ v) (q : ℕ) :
    actH B hB v q = SSet.homologyMap (L ≫ foldB B) Zc q := by
  have iB := isIso_homologyMap_of_weak (B.segalMap 2) (hB 2) q
  have e : SSet.homologyMap (inclV _ v) Zc q ≫ inv (SSet.homologyMap (B.segalMap 2) Zc q) =
      SSet.homologyMap L Zc q := by
    rw [IsIso.comp_inv_eq, ← SSet.homologyMap_comp, hL]
  rw [SSet.homologyMap_comp, ← e]
  simp only [actH, Category.assoc]

/-! ### The May lift -/

variable (P : ContPermCat.{0})

/-- `x ↦ (v₀, x)` into the singleton families of `𝟐`. -/
def pairFam (v₀ : P.Ob) : ContArrowFunctor P.toContArrowCat (prodCat P (Fin 3) 0) where
  obMap x := show {s : Fin 3 // s ≠ 0} → P.Ob from fun s => if s.1 = 1 then v₀ else x
  morMap f := show {s : Fin 3 // s ≠ 0} → P.Mor from fun s =>
    if s.1 = 1 then P.toContArrowCat.ident v₀ else f
  continuous_obMap := by
    have := P.cgOb
    refine continuous_toKPi _ fun s => ?_
    by_cases h : s.1 = 1
    · simp only [h, ↓reduceIte]; exact continuous_const
    · simp only [h, ↓reduceIte]; exact continuous_id
  continuous_morMap := by
    have := P.cgMor
    refine continuous_toKPi _ fun s => ?_
    by_cases h : s.1 = 1
    · simp only [h, ↓reduceIte]; exact continuous_const
    · simp only [h, ↓reduceIte]; exact continuous_id
  src_morMap f := funext fun s => by
    change P.toContArrowCat.src (if s.1 = 1 then P.toContArrowCat.ident v₀ else f) =
      if s.1 = 1 then v₀ else P.toContArrowCat.src f
    split_ifs
    · exact P.toContArrowCat.src_ident v₀
    · rfl
  tgt_morMap f := funext fun s => by
    change P.toContArrowCat.tgt (if s.1 = 1 then P.toContArrowCat.ident v₀ else f) =
      if s.1 = 1 then v₀ else P.toContArrowCat.tgt f
    split_ifs
    · exact P.toContArrowCat.tgt_ident v₀
    · rfl
  morMap_ident a := funext fun s => by
    change (if s.1 = 1 then P.toContArrowCat.ident v₀ else P.toContArrowCat.ident a) =
      P.toContArrowCat.ident (if s.1 = 1 then v₀ else a)
    split_ifs <;> rfl
  morMap_comp f g h := funext fun s => by
    change (if s.1 = 1 then P.toContArrowCat.ident v₀ else P.toContArrowCat.comp f g h) =
      P.toContArrowCat.comp (if s.1 = 1 then P.toContArrowCat.ident v₀ else f)
        (if s.1 = 1 then P.toContArrowCat.ident v₀ else g) _
    split_ifs
    · exact (ArrowCat.comp_ident' _ _ _ _).symm
    · rfl

/-- **The ordered-tensor section is a strict section of the singleton restriction.** -/
theorem section_restriction (A : Type) [DecidableEq A] [LinearOrder A] [Fintype A] (a₀ : A) :
    (sectionCont P A a₀).comp (restrictionCont P A a₀) = ContArrowFunctor.id _ :=
  ContArrowFunctor.ext' (funext fun x => restriction_section_obMap x)
    (funext fun φ => restriction_section_morMap φ)

/-- `B_sing` carries base simplices to base simplices. -/
theorem singNerveMap_singBase {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (a : A.Ob)
    (K : SimplexCategoryᵒᵖ) : Φ.singNerveMap.app K (A.singBase a K) = B.singBase (Φ.obMap a) K := by
  apply (TopCat.toSSetObjEquiv (B.internalNerve.obj K) K).injective
  ext w
  exact Φ.levelMap_constString a _

/-- **`B_sing` of a constant functor is the constant base simplex.** -/
theorem singNerveMap_const {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (b : B.Ob)
    (hob : ∀ a, Φ.obMap a = b) (hmor : ∀ f, Φ.morMap f = B.ident b) (K : SimplexCategoryᵒᵖ)
    (σ : A.singNerve.obj K) : Φ.singNerveMap.app K σ = B.singBase b K := by
  apply (TopCat.toSSetObjEquiv (B.internalNerve.obj K) K).injective
  rw [ContArrowFunctor.singNerveMap_app]
  refine (ContArrowFunctor.toSSetObjEquiv_map_app (Φ.nerveMap.app K) K σ).trans ?_
  unfold ContArrowCat.singBase
  rw [Equiv.apply_symm_apply]
  ext w
  apply ContArrowCat.coords_injective
  refine Prod.ext (funext fun j => hob _) (funext fun j => ?_)
  exact hmor _

/-- **The May lift** `𝒜(𝟏) → 𝒜(𝟐)`, `a ↦ J(v₀, ε a)`. -/
def Lmay (v₀ : P.Ob) :
    ContArrowFunctor (mayContPermCat P (Fin 2) 0).toContArrowCat (mayContPermCat P (Fin 3) 0).toContArrowCat :=
  (epsOne P).comp ((pairFam P v₀).comp (sectionCont P (Fin 3) 0))

lemma Lmay_proj (v₀ : P.Ob) (i : Fin 2) :
    ((Lmay P v₀).comp (arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.proj 2 i)))).comp (epsOne P) =
      (epsOne P).comp ((pairFam P v₀).comp (piProj P.toContArrowCat _ (succS i))) := by
  have e := reindex_proj_eps P i
  have e2 := section_restriction P (Fin 3) 0
  calc _ = (Lmay P v₀).comp ((arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.proj 2 i))).comp (epsOne P)) := rfl
    _ = (Lmay P v₀).comp ((restrictionCont P (Fin 3) 0).comp (piProj P.toContArrowCat _ (succS i))) := by rw [e]
    _ = (epsOne P).comp ((pairFam P v₀).comp (((sectionCont P (Fin 3) 0).comp
          (restrictionCont P (Fin 3) 0)).comp (piProj P.toContArrowCat _ (succS i)))) := rfl
    _ = _ := by rw [e2]; rfl

/-- The base vertex of `σ(v₀)` in `B_sing 𝒜(𝟏)`. -/
abbrev vMay (v₀ : P.Ob) : (mayContPermCat P (Fin 2) 0).toContArrowCat.singNerve _⦋0⦌ :=
  (mayContPermCat P (Fin 2) 0).toContArrowCat.singBase ((sigOne P).obMap v₀) (op ⦋0⦌)

/-- **`B_sing(Lmay v₀)` lifts `x ↦ (σ v₀, x)` through the actual Segal map.** -/
theorem segal_Lmay (v₀ : P.Ob) :
    (Lmay P v₀).singNerveMap ≫ (maySingGamma P).segalMap 2 = inclV _ (vMay P v₀) := by
  ext K σ
  have h0 : (sigOne P).singNerveMap.app K
      (((epsOne P).comp ((pairFam P v₀).comp (piProj P.toContArrowCat _ (succS 0)))).singNerveMap.app K σ) =
      (inclV _ (vMay P v₀)).app K σ 0 := by
    rw [singNerveMap_const ((epsOne P).comp ((pairFam P v₀).comp (piProj P.toContArrowCat _ (succS 0)))) v₀
      (fun _ => rfl) (fun _ => rfl), singNerveMap_singBase]
    exact (singBase_map _ _ _).symm
  have h1 : (sigOne P).singNerveMap.app K
      (((epsOne P).comp ((pairFam P v₀).comp (piProj P.toContArrowCat _ (succS 1)))).singNerveMap.app K σ) =
      (inclV _ (vMay P v₀)).app K σ 1 := by
    have e : (epsOne P).comp ((pairFam P v₀).comp (piProj P.toContArrowCat _ (succS 1))) = epsOne P :=
      ContArrowFunctor.ext' rfl rfl
    rw [e]
    exact sig_eps_apply P K σ
  funext i
  change (arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.proj 2 i))).singNerveMap.app K
      ((Lmay P v₀).singNerveMap.app K σ) = (inclV _ (vMay P v₀)).app K σ i
  have key : (epsOne P).singNerveMap.app K ((arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.proj 2 i))).singNerveMap.app K
      ((Lmay P v₀).singNerveMap.app K σ)) =
      ((epsOne P).comp ((pairFam P v₀).comp (piProj P.toContArrowCat _ (succS i)))).singNerveMap.app K σ := by
    rw [← Lmay_proj]
    rfl
  refine (sig_eps_apply P K _).symm.trans ?_
  rw [key]
  fin_cases i
  · exact h0
  · exact h1

/-- **The Γ-fold action of `σ(v₀)` on the singular-nerve May Γ-space is a strict map on homology.** -/
theorem actH_may (hP : (maySingGamma P).IsSpecial) (v₀ : P.Ob) (q : ℕ) :
    actH (maySingGamma P) hP (vMay P v₀) q =
      SSet.homologyMap ((Lmay P v₀).singNerveMap ≫ foldB (maySingGamma P)) Zc q :=
  actH_of_lift _ hP _ _ (segal_Lmay P v₀) q

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar
