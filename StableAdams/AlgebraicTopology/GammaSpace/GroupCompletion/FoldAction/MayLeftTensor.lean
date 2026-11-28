module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.MayGammaSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fold of the May lift is left tensoring

For a continuous permutative category `P` (universe `0`) and an object `v₀`:

* `tensL P v₀ : 𝒜 → 𝒜`, `x ↦ v₀ ⊗ x`, `f ↦ 1_{v₀} ⊗ f`, a continuous internal functor;
* `topR3`, `pullback_fold`, `ordList_topR3`: the pointed inverse image of `{0, 1}` under the fold `𝟐 → 𝟏` is the
  whole of `{0, 1, 2}`, listed in order as `[1, 2]`;
* **`Lmay_fold`**: `Lmay v₀ ⋙ 𝒜(fold) ⋙ ε = ε ⋙ tensL v₀` as continuous internal functors
  `𝒜(𝟏) → 𝒜` (the ordered tensor `v₀ ⊗ (x ⊗ 1)` of the pair, with the strict unit);
* **`actH_may_tensL`**: hence the Γ-fold action of `σ(v₀)` on `H_q(B_sing 𝒜(𝟏))` is
  `H_q(B_sing(ε ⋙ tensL v₀ ⋙ σ))`, i.e. left tensoring by `v₀` transported along
  `oneSingIso : B_sing 𝒜(𝟏) ≅ B_sing 𝒜`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable (P : ContPermCat.{0})

/-- **Left tensoring by `v₀`.** -/
def tensL (v₀ : P.Ob) : ContArrowFunctor P.toContArrowCat P.toContArrowCat where
  obMap x := P.tensorOb v₀ x
  morMap f := P.tensorMor (P.toContArrowCat.ident v₀) f
  continuous_obMap := by
    have := P.cgOb
    exact ContPermCat.continuous_tensorOb_fam continuous_const continuous_id
  continuous_morMap := by
    have := P.cgMor
    exact ContPermCat.continuous_tensorMor_fam continuous_const continuous_id
  src_morMap f := by
    change P.toContArrowCat.src (P.tensorMor (P.toContArrowCat.ident v₀) f) = _
    rw [P.src_tensor, P.toContArrowCat.src_ident]
  tgt_morMap f := by
    change P.toContArrowCat.tgt (P.tensorMor (P.toContArrowCat.ident v₀) f) = _
    rw [P.tgt_tensor, P.toContArrowCat.tgt_ident]
  morMap_ident a := P.tensor_ident v₀ a
  morMap_comp f g h := by
    have h' : P.toContArrowCat.tgt (P.toContArrowCat.ident v₀) = P.toContArrowCat.src (P.toContArrowCat.ident v₀) :=
      (P.toContArrowCat.tgt_ident v₀).trans (P.toContArrowCat.src_ident v₀).symm
    have e := P.tensor_comp (P.toContArrowCat.ident v₀) (P.toContArrowCat.ident v₀) f g h' h
    have hj : P.toContArrowCat.comp (P.toContArrowCat.ident v₀) (P.toContArrowCat.ident v₀) h' =
        P.toContArrowCat.ident v₀ := ArrowCat.comp_ident' _ _ _ _
    rw [hj] at e
    exact e

/-- The full pointed subset `{0, 1, 2}`. -/
def topR3 : RigidSubset (Fin 3) 0 := ⟨Finset.univ, Finset.mem_univ _⟩

def s1 : {t : Fin 3 // t ≠ 0} := ⟨1, by decide⟩
def s2 : {t : Fin 3 // t ≠ 0} := ⟨2, by decide⟩

lemma ordList_topR3 : ordList topR3 = [s1, s2] := by
  have h : topR3.carrier.subtype (· ≠ (0 : Fin 3)) = {s1, s2} := by decide
  unfold ordList
  rw [h, Finset.sort_insert (r := (· ≤ ·)) (fun b hb => by simp at hb; subst hb; decide) (by decide),
    Finset.sort_singleton]

/-- **The inverse image of `{0, 1}` under the fold is everything.** -/
lemma pullback_fold :
    pullback (a₀ := (0 : Fin 3)) (FinPt.fold 2).toFun 0 (single oneS) = topR3 := by
  refine RigidSubset.ext ?_
  ext a
  rw [mem_pullback]
  simp only [topR3, Finset.mem_univ, iff_true]
  fin_cases a
  · exact Or.inl rfl
  · right; decide
  · right; decide

/-- **The fold of the May lift is left tensoring by `v₀`.** -/
theorem Lmay_fold (v₀ : P.Ob) :
    ((Lmay P v₀).comp (arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.fold 2)))).comp (epsOne P) =
      (epsOne P).comp (tensL P v₀) := by
  refine ContArrowFunctor.ext' (funext fun a => ?_) (funext fun f => ?_)
  · change (sectionObj (P := P.toPermCat) (show {s : Fin 3 // s ≠ 0} → P.Obj from
        (pairFam P v₀).obMap ((epsOne P).obMap a))).ob
        (pullback (FinPt.fold 2).toFun 0 (single oneS)) = P.tensorOb v₀ ((epsOne P).obMap a)
    rw [pullback_fold]
    change Shuffle.tensorFam _ (ordList topR3) = _
    rw [ordList_topR3]
    change P.tensorOb v₀ (P.tensorOb ((epsOne P).obMap a) P.unit) = _
    rw [P.tensorOb_unit]
  · change (sectionArr (P := P) (show {s : Fin 3 // s ≠ 0} → P.Mor from
        (pairFam P v₀).morMap ((epsOne P).morMap f))).cv
        (pullback (FinPt.fold 2).toFun 0 (single oneS)) = P.tensorMor (P.toContArrowCat.ident v₀) ((epsOne P).morMap f)
    rw [pullback_fold, sectionArr_cv, ordList_topR3, mapVal_cons, mapVal_cons, mapVal_nil]
    change P.tensorMor (P.toContArrowCat.ident v₀) (P.tensorMor ((epsOne P).morMap f) (P.ident P.unit)) = _
    rw [P.tensorMor_unit]

/-- **The Γ-fold action of `σ(v₀)` is left tensoring by `v₀`, along `oneSingIso`.** -/
theorem actH_may_tensL (hP : (maySingGamma P).IsSpecial) (v₀ : P.Ob) (q : ℕ) :
    actH (maySingGamma P) hP (vMay P v₀) q =
      SSet.homologyMap (((epsOne P).comp ((tensL P v₀).comp (sigOne P))).singNerveMap) Zc q := by
  rw [actH_may]
  congr 1
  ext K σ
  change (arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.fold 2))).singNerveMap.app K
      ((Lmay P v₀).singNerveMap.app K σ) = _
  refine (sig_eps_apply P K _).symm.trans ?_
  have key : (epsOne P).singNerveMap.app K ((arrowOf ((mayGammaOnGammaSkeleton P).map (FinPt.fold 2))).singNerveMap.app K
      ((Lmay P v₀).singNerveMap.app K σ)) = ((epsOne P).comp (tensL P v₀)).singNerveMap.app K σ := by
    rw [← Lmay_fold]
    rfl
  rw [key]
  rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar
