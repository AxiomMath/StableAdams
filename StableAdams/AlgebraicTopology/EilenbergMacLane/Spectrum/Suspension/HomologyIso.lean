module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.Bisimplicial
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.CircleRow
public import TauCeti.Algebra.Homology.TotalComplex.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The suspension isomorphism for the homology of the `HZ` level modules

For the level modules `G_n = levelModule M n = Sⁿ ⋙ Vec M`:

* **`susHomologyIso M n k : H_{k+1}(alt G_{n+1}) ≅ H_k(alt G_n)`** and **`isZero_homology_zero_succ`**:
  `H_0(alt G_{n+1}) = 0`.

The route: `G_{n+1}` is the diagonal of `susBis M n` (`susBisDiagIso`); the Eilenberg–Zilber shuffle map is a
quasi-isomorphism (`quasiIso_shuffleMap`) from the total complex `Tot D` of the double complex `D`; `Tot D ≅ Tot Dᵗ`
(`totalFlipIso`); the column `p = 0` of `D` vanishes, so dropping it (`dropRowZero`) is an isomorphism onto the
total complex of the remaining columns placed one degree higher; flipping back, the outer rows
`p ↦ Vec M (S¹_{p+1} ∧ F)` are augmented by the unit `S¹₁ ∧ F ≅ F` (`susUnit`), exactly: in degree `0` the
augmentation is the unit isomorphism, and in degrees `≥ 1` the rows are exact because the normalized Moore complex
of a circle row vanishes in degrees `≥ 2` (`isZero_moore_cirRow`). Hence `quasiIso_totalAugmentation_of_rows`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.GammaConnectivity
open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

variable (M : Type) [AddCommGroup M] (n : ℕ)

/-- The double complex of `susBis M n`: `(susD.X p).X q = Vec M (S¹_p ∧ Sⁿ_q)`. -/
abbrev susD : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  doubleComplex (susBis M n)

/-- Its transpose. -/
abbrev susK : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (susD M n).flip

/-- The remaining columns `p ≥ 1`, back in the original orientation. -/
abbrev susD' : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (HomologicalComplex₂.rowsSucc (susK M n)).flip

/-- The target of the augmentation. -/
abbrev susE : ChainComplex (ModuleCat.{0} ℤ) ℕ := (alternatingFaceMapComplex _).obj (levelModule M n)

theorem isZero_complex_of_X {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (h : ∀ i, IsZero (K.X i)) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  exact (h i).eq_of_src _ _

/-- **Dropping the zero column is an isomorphism.** -/
instance isIso_dropRowZero : IsIso (HomologicalComplex₂.dropRowZero (susK M n)) := by
  have hS := HomologicalComplex₂.rowZeroShortComplex_shortExact (susK M n)
  exact (hS.isIso_g_iff).2 (isZero_complex_of_X fun i => isZero_susBis_zero M n (op ⦋i⦌))

/-- The augmentation on the column `0` of `susD'`. -/
def susAug0 : (susD' M n).X 0 ⟶ susE M n := (alternatingFaceMapComplex _).map (susUnit M n)

theorem susAug0_cond (i : ℕ) (_ : (ComplexShape.down ℕ).Rel i 0) : (susD' M n).d i 0 ≫ susAug0 M n = 0 := by
  obtain rfl : i = 1 := by simpa using ‹(ComplexShape.down ℕ).Rel i 0›.symm
  change (alternatingFaceMapComplex _).map (((alternatingFaceMapComplex _).obj (susBis M n)).d 2 1) ≫
    (alternatingFaceMapComplex _).map (susUnit M n) = 0
  rw [← Functor.map_comp, susUnit_faces, Functor.map_zero]

/-- The augmentation as a map to the single column. -/
def susAug : susD' M n ⟶ (HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj (susE M n) :=
  HomologicalComplex.mkHomToSingle (susAug0 M n) (susAug0_cond M n)

/-! ### The augmented rows -/

/-- Row `q` of `susD` is the alternating complex of the circle row of `Sⁿ_q`. -/
def susRowIso (q : ℕ) : ((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj (susD M n) ≅
    (alternatingFaceMapComplex _).obj (cirRow M ((sphere n).obj (op ⦋q⦌))) :=
  StableAdams.ConnectiveComplexKTheory.rowIso (susBis M n) q

/-- **The rows of `susD` are exact in degrees `≥ 2`.** -/
theorem exactAt_susRow (q k : ℕ) :
    (((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj (susD M n)).ExactAt (k + 2) := by
  have hN : (moore (cirRow M ((sphere n).obj (op ⦋q⦌)))).ExactAt (k + 2) :=
    ExactAt.of_isZero (isZero_moore_cirRow M _ k)
  let e := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := cirRow M ((sphere n).obj (op ⦋q⦌)))
  have := e.quasiIsoAt_hom (k + 2)
  exact ((exactAt_iff_of_quasiIsoAt e.hom (k + 2)).1 hN).of_iso (susRowIso M n q).symm

/-- The row `q` of `susD'`. -/
abbrev susRow' (q : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj (susD' M n)

theorem exactAt_susRow' (q k : ℕ) : (susRow' M n q).ExactAt (k + 1) := by
  rw [exactAt_iff' _ (k + 2) (k + 1) k (ChainComplex.prev ℕ (k + 1)) (ChainComplex.next_nat_succ k)]
  have h := exactAt_susRow M n q k
  rw [exactAt_iff' _ (k + 3) (k + 2) (k + 1) (ChainComplex.prev ℕ (k + 2)) (ChainComplex.next_nat_succ (k + 1))] at h
  exact h

/-- **The augmented rows are exact.** -/
theorem quasiIso_susAug_row (q : ℕ) :
    QuasiIso (((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map (susAug M n)) := by
  rw [quasiIso_iff]
  rintro (_ | k)
  · rw [quasiIsoAt_iff]
    have e1 : (ComplexShape.down ℕ).prev 0 = 1 := ChainComplex.prev ℕ 0
    have hz : IsZero ((((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj (susE M n))).X ((ComplexShape.down ℕ).prev 0)) := by
      rw [e1]
      exact (HomologicalComplex.eval _ _ q).map_isZero (isZero_single_obj_X _ _ _ _ (by omega))
    have hτ : IsIso ((((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map (susAug M n)).f 0) := by
      change IsIso (((susAug M n).f 0).f q)
      rw [susAug, mkHomToSingle_f, HomologicalComplex.comp_f]
      change IsIso ((susUnit M n).app (op ⦋q⦌) ≫ _)
      infer_instance
    have h1 : Epi ((shortComplexFunctor _ (ComplexShape.down ℕ) 0).map
        (((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map (susAug M n))).τ₁ :=
      hz.epi _
    have h2 : IsIso ((shortComplexFunctor _ (ComplexShape.down ℕ) 0).map
        (((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map (susAug M n))).τ₂ := hτ
    have h3 : Mono ((shortComplexFunctor _ (ComplexShape.down ℕ) 0).map
        (((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map (susAug M n))).τ₃ := by
      change Mono ((((eval _ (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (susAug M n)).f ((ComplexShape.down ℕ).next 0))
      rw [ChainComplex.next_nat_zero]
      infer_instance
    exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono _
  · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_susRow' M n q k)]
    exact ExactAt.of_isZero ((HomologicalComplex.eval _ _ q).map_isZero (isZero_single_obj_X _ _ _ _ (by omega)))

/-- **The total complex of the remaining columns is quasi-isomorphic to `alt G_n`.** -/
instance quasiIso_susTotalAug :
    QuasiIso ((susD' M n).totalAugmentation ((susAug M n).f 0 ≫
      (HomologicalComplex.singleObjXSelf _ 0 (susE M n)).hom)
      (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom (susD' M n) (susAug M n))) :=
  HomologicalComplex₂.quasiIso_totalAugmentation_of_rows (susAug M n) (quasiIso_susAug_row M n)

/-! ### Assembly -/

open ComplexShape in
/-- `H_{k+1}(alt G_{n+1}) ≅ H_{k+1}(Tot(rowsSucc Dᵗ)[1])`. -/
def susHomologyIsoAux (k : ℕ) : ((alternatingFaceMapComplex _).obj (levelModule M (n + 1))).homology k ≅
    (((HomologicalComplex₂.rowsSucc (susK M n)).total (ComplexShape.down ℕ)).extend (embeddingDownNatAdd 1)).homology k :=
  homologyMapIso ((alternatingFaceMapComplex _).mapIso (susBisDiagIso M n)).symm k ≪≫
  (asIso (homologyMap (shuffleMap (susBis M n)) k)).symm ≪≫
  homologyMapIso (HomologicalComplex₂.totalFlipIso (susD M n) (ComplexShape.down ℕ)).symm k ≪≫
  homologyMapIso (asIso (HomologicalComplex₂.dropRowZero (susK M n))) k

open ComplexShape in
/-- **The suspension isomorphism** `H_{k+1}(alt G_{n+1}) ≅ H_k(alt G_n)`. -/
def susHomologyIso (k : ℕ) : ((alternatingFaceMapComplex _).obj (levelModule M (n + 1))).homology (k + 1) ≅
    (susE M n).homology k :=
  susHomologyIsoAux M n (k + 1) ≪≫
  (((HomologicalComplex₂.rowsSucc (susK M n)).total (ComplexShape.down ℕ)).extendHomologyIso
      (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 k)) ≪≫
  homologyMapIso (HomologicalComplex₂.totalFlipIso (susD' M n) (ComplexShape.down ℕ)) k ≪≫
  asIso (homologyMap ((susD' M n).totalAugmentation ((susAug M n).f 0 ≫
      (HomologicalComplex.singleObjXSelf _ 0 (susE M n)).hom)
      (HomologicalComplex₂.d_comp_f_zero_singleObjXSelf_hom (susD' M n) (susAug M n))) k)

open ComplexShape in
/-- **`H_0(alt G_{n+1}) = 0`.** -/
theorem isZero_homology_zero_succ :
    IsZero (((alternatingFaceMapComplex _).obj (levelModule M (n + 1))).homology 0) := by
  refine IsZero.of_iso ?_ (susHomologyIsoAux M n 0)
  rw [← exactAt_iff_isZero_homology]
  exact ExactAt.of_isZero (isZero_extend_X _ _ 0 fun i => by simp [embeddingDownNatAdd_f])

end StableAdams.ConnectiveComplexKTheory.HZ
