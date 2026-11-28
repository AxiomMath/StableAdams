module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.IndexConventions
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward rigid lift is the Graded rigid lift on internal nerves

* `frCastF e S`: the identity of a forward rigid section transported along an equality of grades, with
  `frCastF_obMap`, `frCastF_morMap` (the transports `frCastOb`, `frCastMor`);
* **`nerveIso_reindex`**: the forward reindexing `reindexFwdK` (the `mayRigS` lift), transported along the
  grade identity `extGrade (pushRank d J) = push d (extGrade J)` (`extGrade_pushRank`), corresponds
  under the internal-nerve isomorphisms to the Graded rigid lift `rigidReindexF`
  (`frToRMOb_reindex`, `frToRMMor_reindex`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : PointedLabels P)

/-- The identity of a forward rigid section transported along an equality of grades. -/
def frCastF {n : ℕ} {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0) :
    KBar.KArrowFunctor (fwdRigidK (toFixedSmash hC hpt) G S) (fwdRigidK (toFixedSmash hC hpt) G' S) := by
  subst e; exact KSub.idF _

theorem frCastF_obMap {n : ℕ} {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0)
    (a : (fwdRigidK (toFixedSmash hC hpt) G S).Ob) : (frCastF hC hpt e S).obMap a = frCastOb hC hpt e S a := by
  subst e; rfl

theorem frCastF_morMap {n : ℕ} {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0)
    (f : (fwdRigidK (toFixedSmash hC hpt) G S).Mor) : (frCastF hC hpt e S).morMap f = frCastMor hC hpt e S f := by
  subst e; rfl

variable (h0 : ∀ x : P.X 0, x = P.pt 0) {m n : ℕ} (d : Fin (m + 1) → Fin (n + 1)) (J : JJ m → ℕ)
  (U : RigidSubset (Fin (m + 1)) 0)
  (hVm : ∀ (f : JJ m → ℕ) (T : HigherSubsets m), ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))
  (hVn : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))

/-- **The forward rigid lift is the Graded rigid lift, on internal nerves.** -/
theorem nerveIso_reindex :
    (reindexFwdK (toFixedSmash hC hpt) (extGrade J) d 0 U).nerveMap ≫
        (frCastF hC hpt (extGrade_pushRank d J).symm _).nerveMap ≫
          (nerveIso hC hpt (pushRank d J) hVn (imageR d J U)).hom =
      (nerveIso hC hpt J hVm U).hom ≫ (rigidReindexF P h0 hpt d J U).nerveMap := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun F => ?_)
  exact ContArrowCat.coords_injective (A := RM P (pushRank d J) (imageR d J U)) _ (Prod.ext
    (funext fun i => (congrArg (frToRMOb hC hpt (pushRank d J) (imageR d J U)) (frCastF_obMap hC hpt _ _ _)).trans
      (frToRMOb_reindex hC hpt h0 d J U _))
    (funext fun i => (congrArg (frToRMMor hC hpt (pushRank d J) (imageR d J U)) (frCastF_morMap hC hpt _ _ _)).trans
      (frToRMMor_reindex hC hpt h0 d J U _)))

end StableAdams.ArithmeticFractureSquare.Coherent
