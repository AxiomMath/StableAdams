module

public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.GeneralLinearBarCoproduct
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FiniteProduct
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.DwyerKanInvariance
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.UnitaryInclusionFiberwise
import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.FiberwiseSegal
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FractureHypotheses
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.SphereSimplyConnected
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.ZeroSection
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual rank fibres of the block-sum Γ-spaces are simply connected with finite integral homology

The universe-one endpoint property `GoodU` (simply connected realization, finitely generated integral homology in
every degree; `StableAdams.ArithmeticFractureSquare.DiskSphere.GoodU`):

* generic: `vecOne k`, `rk_inv`, **`sumToFib`**, **`isIso_sumToFib`**: for a rank-graded Γ-space whose level `𝟏` is an
  explicit coproduct `∐ₙ X n` with the rank as summand index, the summand `X k` is the rank-`k` fibre;
* **`bglFibIso k : singBar GL_k ≅ fib dimHom 𝟏 (vecOne k)`** (`bglOneIso`, `dim_bglOne`);
* **`goodU_singBarGL k`**: `GoodU (singBar GL_k)`, from the rigid zero-section bar (`goodU_piβ` with
  `sc_fGL_all`, `matrixFactorFin`) and the isomorphism `isIso_toPtGL`;
* **`goodU_PiS`**: `GoodU` is closed under finite levelwise products (`consHom`, `goodU_tensor`,
  `goodU_of_subsingleton`);
* **`goodU_fib_dimHom`**: every rank fibre of the block-sum Γ-space `BGLnat(X)` is `GoodU` (fibrewise Segal map,
  `isWeakEquivalence_ulift`, `goodU_of_weq`);
* **`goodU_fib_rankHom`**: every rank fibre of the unitary `KGeom(X)` is `GoodU` (`fibHom_inclΓ_weak`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout StableAdams.PolarDeformationRetraction

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-- The rank vector `k ∈ ℕ¹`. -/
def vecOne (k : ℕ) : Vec ℕ (FinPt.of 1) := ⟨fun s => if s = 0 then 0 else k, by simp⟩

lemma vec_eq_vecOne (v : Vec ℕ (FinPt.of 1)) : v = vecOne (v.1 1) := vec_one_ext ℕ (by simp [vecOne])

section Gen

variable {A : GammaSpace.{0}} (r : A ⟶ natGammaSpace) (X : ℕ → SSet.{0})
  (e : PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1)) ≅ KGeom.sigmaSSet X)
  (he : ∀ K x, (rk r x).1 1 = (e.hom.app K x).1)

include he in
lemma rk_inv (k : ℕ) {K : SimplexCategoryᵒᵖ} (y : (X k).obj K) :
    rk r (e.inv.app K (⟨k, y⟩ : (KGeom.sigmaSSet X).obj K)) = vecOne k := by
  refine vec_one_ext ℕ ((he K _).trans ?_)
  have h := congrArg Sigma.fst (e.inv_hom_id_app_apply K (⟨k, y⟩ : (KGeom.sigmaSSet X).obj K))
  exact h.trans (by simp [vecOne])

/-- **The summand `X k` into the rank-`k` fibre.** -/
def sumToFib (k : ℕ) : X k ⟶ fib r (FinPt.of 1) (vecOne k) where
  app K := ↾fun y => ⟨e.inv.app K ⟨k, y⟩, rk_inv r X e he k y⟩
  naturality K K' θ := by
    ext y
    refine Subtype.ext ?_
    change e.inv.app K' (⟨k, (X k).map θ y⟩ : (KGeom.sigmaSSet X).obj K') =
      (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))).map θ (e.inv.app K (⟨k, y⟩ : (KGeom.sigmaSSet X).obj K))
    exact NatTrans.naturality_apply e.inv θ (⟨k, y⟩ : (KGeom.sigmaSSet X).obj K)

/-- **The summand is the rank fibre.** -/
theorem isIso_sumToFib (k : ℕ) : IsIso (sumToFib r X e he k) := by
  refine isIso_of_bij _ fun K => ⟨fun y y' h => ?_, fun z => ?_⟩
  · have h1 : e.inv.app K (⟨k, y⟩ : (KGeom.sigmaSSet X).obj K) = e.inv.app K (⟨k, y'⟩ : (KGeom.sigmaSSet X).obj K) :=
      congrArg Subtype.val h
    have h2 := (mono_iff_injective (e.inv.app K)).1 inferInstance h1
    exact eq_of_heq (Sigma.mk.inj h2).2
  · obtain ⟨σ, hσ⟩ := z
    have hi : (e.hom.app K σ).1 = k := by
      rw [← he]
      exact (congrArg (fun v : Vec ℕ (FinPt.of 1) => v.1 1) hσ).trans (by simp [vecOne])
    revert hi
    generalize hp : e.hom.app K σ = q
    obtain ⟨i, a⟩ := q
    intro hi
    change i = k at hi
    subst hi
    refine ⟨a, Subtype.ext ?_⟩
    change e.inv.app K (⟨i, a⟩ : (KGeom.sigmaSSet X).obj K) = σ
    rw [← hp]
    exact e.hom_inv_id_app_apply K σ

end Gen

/-- `dim_bglOne` at every simplicial level. -/
lemma dim_bglOne' (K : SimplexCategoryᵒᵖ) (x : (BGLnat.obj.obj (FinPt.of 1)).obj K) :
    (rk dimHom x).1 1 = (bglOneIso.hom.app K x).1 := by
  obtain ⟨⟨m⟩⟩ := K
  exact dim_bglOne x

/-- **The rank-`k` fibre of the block-sum `BGLnat(𝟏)` is the singular bar of `GL_k`.** -/
def bglFibIso (k : ℕ) : singBar (MatrixUnits k) ≅ fib dimHom (FinPt.of 1) (vecOne k) :=
  have := isIso_sumToFib dimHom (fun n => singBar (MatrixUnits n)) bglOneIso dim_bglOne' k
  asIso (sumToFib dimHom (fun n => singBar (MatrixUnits n)) bglOneIso dim_bglOne' k)

/-- **The singular bar of `GL_k` is simply connected with finitely generated integral homology.** -/
theorem goodU_singBarGL (k : ℕ) : GoodU (singBar (MatrixUnits k)) := by
  have hB : GoodU (rigidFam 1 (GammaBar.Iv (vecOne k)) (GammaBar.Sv (GammaSpaceRigidSections.zeroRS 1))).piβ.actionCat.singNerve :=
    goodU_piβ _ fun _ => ⟨sc_fGL_all _ _, fun j => matrixFactorFin _ _ j⟩
  have := GammaBar.isIso_toPtGL (vecOne k)
  exact goodU_of_iso (asIso (GammaBar.toPtGL (vecOne k)).singNerveMap).symm hB

/-- **`GoodU` is closed under finite levelwise products.** -/
theorem goodU_PiS {n : ℕ} (P : Fin n → SSet.{0}) (h : ∀ j, GoodU (P j)) : GoodU (PiS P) := by
  induction n with
  | zero =>
    exact goodU_of_subsingleton _ (fun _ => ⟨fun x y => funext fun j => j.elim0⟩) (fun _ => ⟨fun j => j.elim0⟩)
  | succ n ih =>
    have := isIso_consHom P
    exact goodU_of_iso (asIso (consHom P)) (goodU_tensor (h 0) (ih _ fun j => h j.succ))

/-- **Every rank fibre of `BGLnat(𝟏)` is `GoodU`.** -/
theorem goodU_fib_dimHom_one (w : Vec ℕ (FinPt.of 1)) : GoodU (fib dimHom (FinPt.of 1) w) := by
  rw [vec_eq_vecOne w]
  exact goodU_of_iso (bglFibIso (w.1 1)).symm (goodU_singBarGL _)

/-- **Every rank fibre of the block-sum Γ-space `BGLnat(X)` is `GoodU`.** -/
theorem goodU_fib_dimHom (X : FinPt) (v : Vec ℕ X) : GoodU (fib dimHom X v) := by
  obtain ⟨n⟩ := X
  have hP : GoodU (piFib dimHom n v) :=
    goodU_PiS (fun j => fib dimHom (FinPt.of 1) (push (FinPt.proj n j) v)) fun j => goodU_fib_dimHom_one _
  exact goodU_of_weq (SSet.uliftFunctor.{1, 0}.map (segFib dimHom n v))
    (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (segFib_BGL_weak n v)) hP

/-- **Every rank fibre of the unitary `KGeom(X)` is `GoodU`.** -/
theorem goodU_fib_rankHom (X : FinPt) (v : Vec ℕ X) : GoodU (fib rankHom X v) :=
  goodU_of_weq (SSet.uliftFunctor.{1, 0}.map (fibHom inclΓ incl_rank X v))
    (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (fibHom_inclΓ_weak X v)) (goodU_fib_dimHom X v)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
