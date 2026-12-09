module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.IndexConvention
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.CategoryTopology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Compactness.CompactlyGenerated.Sigma
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized fixed-index coordinates are the graded May coordinates

For a block-presented system `P` with locally compact Hausdorff analytic point spaces and groups and
its realized graded topological permutative category `R = realizedData B hG`:

* `oIFiber : |O_I(ℂ)^{an}| ≃ₜ |X^{i_•}| ×ₖ G_I^+` is the realization of the actual coordinate scheme
  `O_I = (∏ₜ X^{i_t}) × H_I` identified with the rank-`I` coordinate fiber of `R`
  (slots `t ↦ t + 1`, comparison subsets `A ↦ {0} ∪ (A + 1)`, `μ_I(A) = gradeSum`, comparison
  elements as `U_v` units);
* `oIToMay = (gradedObHomeomorph R).symm ∘ ⟨gradeOf I, oIFiber ·⟩ : |O_I| → Ob R(𝐧)` is an open
  embedding into the realized May objects (`oIToMay_isOpenEmbedding`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### Generic homeomorphisms -/

/-- Transport along an equality of indices. -/
def castHomeo (Y : ℕ → Type) [∀ m, TopologicalSpace (Y m)] {a b : ℕ} (h : a = b) : Y a ≃ₜ Y b where
  toFun := cast (congrArg Y h)
  invFun := cast (congrArg Y h.symm)
  left_inv y := by subst h; rfl
  right_inv y := by subst h; rfl
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

lemma castHomeo_apply (Y : ℕ → Type) [∀ m, TopologicalSpace (Y m)] {a b : ℕ} (h : a = b) (y : Y a) :
    castHomeo Y h y = cast (congrArg Y h) y := rfl

/-- Dependent evaluation along an index equality. -/
lemma cast_dep {J : Type} (Y : ℕ → Type) (r : J → ℕ) (x : ∀ j, Y (r j)) {j j' : J} (e : j' = j)
    (p : Y (r j') = Y (r j)) : cast p (x j') = x j := by
  subst e; rfl

/-- A Hausdorff locally compact group is its `U_v` units. -/
def unitsVHomeo (M : Type) [Group M] [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] :
    M ≃ₜ UnitsV M where
  toEquiv := (toUnits : M ≃* Mˣ).toEquiv
  continuous_toFun := by
    haveI := isGeneratedBy_of_locallyCompact.{0} M
    exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff M Mˣ _
      (TopologicalSpace.induced (Units.val : Mˣ → M) inferInstance) _ _).1
      (continuous_induced_rng.2 (show Continuous (fun m : M => ((toUnits m : Mˣ) : M)) by
        simp only [val_toUnits_apply]; exact continuous_id'))
  continuous_invFun := continuous_val_unitsV

/-- The k-product of two homeomorphic products. -/
def kprodHomeo {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {J K : Type} (M : J → Type)
    (N : K → Type) [∀ i, TopologicalSpace (M i)] [∀ j, TopologicalSpace (N j)]
    (eA : A ≃ₜ ∀ i, M i) (eB : B ≃ₜ ∀ j, N j) : KSpace (B × A) ≃ₜ StableAdams.SectionedFibrationClassification.KProd (KPi M) (KPi N) where
  toFun p := ((eA (show B × A from p).2 : KPi M), (eB (show B × A from p).1 : KPi N))
  invFun q := ((eB.symm (show KPi M × KPi N from q).2, eA.symm (show KPi M × KPi N from q).1) : B × A)
  left_inv p := by simp only [Homeomorph.symm_apply_apply]; rfl
  right_inv q := by
    obtain ⟨a, b⟩ := (q : KPi M × KPi N)
    exact Prod.ext (eA.apply_symm_apply a) (eB.apply_symm_apply b)
  continuous_toFun := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (B × A)) (KPi M × KPi N) _).1 ?_
    refine Continuous.prodMk ?_ ?_
    · exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (B × A)) (∀ i, M i) _).1
        (eA.continuous.comp (continuous_snd.comp KTest.continuous_kspace_val'))
    · exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (B × A)) (∀ j, N j) _).1
        (eB.continuous.comp (continuous_fst.comp KTest.continuous_kspace_val'))
  continuous_invFun := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (StableAdams.SectionedFibrationClassification.KProd (KPi M) (KPi N)) (B × A) _).1 ?_
    refine Continuous.prodMk ?_ ?_
    · exact eB.symm.continuous.comp ((continuous_pi fun j => continuous_kpi_apply j).comp continuous_kprod_snd)
    · exact eA.symm.continuous.comp ((continuous_pi fun i => continuous_kpi_apply i).comp continuous_kprod_fst)

namespace BlockPres

open GradedPermCat

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [hL : ∀ i s, LocallyCompactSpace (P.XP i s)] [hT : ∀ i s, T2Space (P.XP i s)]

/-- The realized category. -/
abbrev RR : GradedTPC.{0} := (realizedData B hG).toGradedTPC

lemma muI_slot (T : HigherSubsets n) :
    muI I (compEnum n ((compHigher n).symm T)).1 = gradeSum (extGrade (gradeOf I)) T.1 :=
  (muI_compHigher I _).trans (by rw [Equiv.apply_symm_apply])

lemma rI_slot (t : {t : Fin (n + 1) // t ≠ 0}) : rI I ((blockSlot n).symm t) = gradeOf I t :=
  (rI_eq I _).trans (by rw [Equiv.apply_symm_apply])

/-- The comparison coordinates as `U_v` units. -/
def compHomeo : KH (P := P) I ≃ₜ ∀ T : HigherSubsets n, UnitsV (P.GP (gradeSum (extGrade (gradeOf I)) T.1)) :=
  haveI := hG.t2; haveI := hG.lc
  { toFun := fun c T => unitsVHomeo _ (castHomeo P.GP (muI_slot I T) (c ((compHigher n).symm T)))
    invFun := fun u k => castHomeo P.GP (muI_compHigher I k).symm ((unitsVHomeo _).symm (u (compHigher n k)))
    left_inv := fun c => funext fun k => by
      simp only [Homeomorph.symm_apply_apply, castHomeo_apply, cast_cast]
      exact cast_dep P.GP (fun k => muI I (compEnum n k).1) c (Equiv.symm_apply_apply _ _) _
    right_inv := fun u => funext fun T => by
      simp only [castHomeo_apply, cast_cast]
      apply (unitsVHomeo _).symm.injective
      rw [Homeomorph.symm_apply_apply]
      exact cast_dep (fun m => P.GP m) (fun T : HigherSubsets n => gradeSum (extGrade (gradeOf I)) T.1)
        (fun T => (unitsVHomeo _).symm (u T)) (Equiv.apply_symm_apply _ _) _
    continuous_toFun := continuous_pi fun T => (unitsVHomeo _).continuous.comp
      ((castHomeo P.GP _).continuous.comp (continuous_apply _))
    continuous_invFun := continuous_pi fun k => (castHomeo P.GP _).continuous.comp
      ((unitsVHomeo _).symm.continuous.comp (continuous_apply _)) }

/-- The realized singleton coordinates in the nonzero slots. -/
def singHomeo : (∀ k, B.Xr (rI I k)) ≃ₜ ∀ t : {t : Fin (n + 1) // t ≠ 0}, B.Xr (gradeOf I t) where
  toFun x t := castHomeo B.Xr (rI_slot I t) (x ((blockSlot n).symm t))
  invFun y k := castHomeo B.Xr (rI_eq I k).symm (y (blockSlot n k))
  left_inv x := funext fun k => by
    simp only [castHomeo_apply, cast_cast]
    exact cast_dep B.Xr (rI I) x (Equiv.symm_apply_apply _ _) _
  right_inv y := funext fun t => by
    simp only [castHomeo_apply, cast_cast]
    exact cast_dep B.Xr (gradeOf I) y (Equiv.apply_symm_apply _ _) _
  continuous_toFun := continuous_pi fun t => (castHomeo B.Xr _).continuous.comp (continuous_apply _)
  continuous_invFun := continuous_pi fun k => (castHomeo B.Xr _).continuous.comp (continuous_apply _)

/-- **The realized fixed-index coordinate fiber**: `|O_I| ≃ₜ` the rank-`I` coordinate fiber
`KPi (|X^{I_t}|) ×ₖ G_I^+` of the realized category. -/
def oIFiber [hGL : ∀ i, LocallyCompactSpace (P.GP i)] [hGT : ∀ i, T2Space (P.GP i)] :
    StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I Finset.univ)) ≃ₜ
      StableAdams.SectionedFibrationClassification.KProd (KPi fun t => (B.RR hG).X (gradeOf I t)) (GPlus (B.RR hG).G (extGrade (gradeOf I))) :=
  ((B.oIReal I).trans (kspaceKify _).symm).trans
    (kprodHomeo (fun t => B.Xr (gradeOf I t))
      (fun T : HigherSubsets n => UnitsV (P.GP (gradeSum (extGrade (gradeOf I)) T.1)))
      (B.singHomeo I) (compHomeo (P := P) hG I))

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
  ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

/-- The realized fixed-index object space mapped into the realized May objects. -/
def oIToMay [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
    (y : StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I Finset.univ))) : MayTop (B.RR hG).toContPermCat (Fin (n + 1)) 0 :=
  ((B.RR hG).gradedObHomeomorph n hV).symm ⟨gradeOf I, B.oIFiber hG I y⟩

/-- **Bridge (objects)**: the realization of the actual fixed-index coordinate scheme `O_I` is an
open embedding into the realized May objects. -/
theorem oIToMay_isOpenEmbedding [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] :
    IsOpenEmbedding (B.oIToMay hG I hV) :=
  ((B.RR hG).gradedObHomeomorph n hV).symm.isOpenEmbedding.comp
    (IsOpenEmbedding.sigmaMk.comp (B.oIFiber hG I).isOpenEmbedding)

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
