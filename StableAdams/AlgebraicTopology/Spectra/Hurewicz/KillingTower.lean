module

public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.KillingStage
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensorMappingCone
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.PLocalStableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.SphereRepresentative
import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.WhiteheadDetection
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The killing tower and `p`-local smash connectivity

For a cofibrant `J_p`-fibrant `P₀` with `π_q P₀ = 0` for `q < n`, the actual tower of stages
`P₀ ⟶ P₁ ⟶ ⋯`, `P_{k+1} = Q_{J_p} C(⋁_{π_{n+k} P_k} sph (n+k) ⟶ P_k)` (**`stageSeq`**, **`tower`**):

* **`stageSeq_conn`**: `π_q P_k = 0` for `q < n + k`;
* `towerColim_cof`, **`towerColim_PV`**: the colimit `P_∞` is cofibrant and `p`-locally acyclic, hence so is
  `M ⊗ P_∞` for every cofibrant `M` (`whiskerLeft_WJp_of_cof`);
* **`stage_smash_conn`**: if `M` is cofibrant with `π_j M = 0` for `j ≤ c` and `M ⊗ -` lands in `p`-local spectra on
  cofibrant inputs, then `π_i(M ⊗ P₀) = 0` for `i ≤ n + c`: the stage maps are injective on `π_i(M ⊗ -)` (cone of
  a wedge of `(n+k)`-cells) and every class dies in the filtered colimit (`filtered_kill`);
* **`smash_conn`**: **`p`-local smash connectivity** — for every spectrum `E` with `π_q^{(p)} E = 0` for `q < n`,
  `π_i(M ⊗ QE) = 0` for all `i ≤ n + c`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.RatHur StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.ConnectiveComplexKTheory.ModStab CellSusp StableAdams.PLocalPicardGroup.FilteredStable

variable {p : ℕ}

/-- **The stages** of the killing tower. -/
def stageSeq (P0 : Stage p) (n : ℤ) : ℕ → Stage p
  | 0 => P0
  | k + 1 => (stageSeq P0 n k).next (n + k)

/-- The actual stage maps. -/
def stageMap (P0 : Stage p) (n : ℤ) (k : ℕ) : (stageSeq P0 n k).obj ⟶ (stageSeq P0 n (k + 1)).obj :=
  (stageSeq P0 n k).toNext (n + k)

/-- **The killing tower.** -/
def tower (P0 : Stage p) (n : ℤ) : ℕ ⥤ SymmetricSpectrum := Functor.ofSequence (stageMap P0 n)

variable (P0 : Stage p) (n : ℤ)

theorem stageSeq_conn (hP0 : ∀ q < n, Subsingleton ((trueGroups q).obj P0.obj)) :
    ∀ k : ℕ, ∀ q < n + k, Subsingleton ((trueGroups q).obj (stageSeq P0 n k).obj)
  | 0 => fun q hq => hP0 q (by simpa using hq)
  | k + 1 => fun q hq =>
    (stageSeq P0 n k).next_conn (n + k) (stageSeq_conn hP0 k) q (by push_cast at hq; omega)

theorem tower_map_succ (k : ℕ) : (tower P0 n).map (homOfLE (Nat.le_add_right k 1)) = stageMap P0 n k :=
  Functor.ofSequence_map_homOfLE_succ _ k

theorem tower_map_cof (k : ℕ) : genI.rlp.llp ((tower P0 n).map (homOfLE (Nat.le_succ k))) := by
  rw [tower_map_succ]
  exact genI.rlp.llp.comp_mem _ _ (attachedBase_cof _ (wedge_cof _ _)) (uJp_cof p _)

theorem towerColim_cof : IsCof (colimit (tower P0 n)) := by
  have h := omega_llp (genI.rlp) (tower P0 n) (tower_map_cof P0 n)
  change genI.rlp.llp (initial.to _)
  rw [show initial.to (colimit (tower P0 n)) = initial.to P0.obj ≫ colimit.ι (tower P0 n) 0 from
    initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ P0.cof h

/-- **The colimit of the tower is `p`-locally acyclic.** -/
theorem towerColim_PV (hP0 : ∀ q < n, Subsingleton ((trueGroups q).obj P0.obj)) (q : ℤ) :
    PV p q (colimit (tower P0 n)) := by
  let D := tower P0 n
  have hc' := isColimit_piSeq_Lc_colimit p D q
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, q < n + k0 := ⟨(q - n + 1).toNat, by omega⟩
  have hst : ∀ k : ℕ, k0 ≤ k → PV p q (D.obj k) := fun k hk =>
    (PV_iff_true p q (omegaRep_local_of_rlp_Jp p (stageSeq P0 n k).fib)).2
      (stageSeq_conn P0 n hP0 k q (by omega))
  have hz : ∀ z : (piSeq q).obj (Lc p (colimit D)), z = 0 := by
    intro z
    obtain ⟨k, z', hz'⟩ := Concrete.isColimit_exists_rep (D ⋙ LcFun p ⋙ piSeq q) hc' z
    have hw := ((LcFun p ⋙ piSeq q).mapCocone (colimit.cocone D)).w (homOfLE (le_max_left k k0))
    rw [← hz', ← hw, ConcreteCategory.comp_apply,
      @Subsingleton.elim _ (hst (max k k0) (le_max_right _ _)) ((D ⋙ LcFun p ⋙ piSeq q).map _ z') 0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem tensor_towerColim_PV (M : CofSp) (hP0 : ∀ q < n, Subsingleton ((trueGroups q).obj P0.obj)) (i : ℤ) :
    PV p i (M.obj ⊗ colimit (tower P0 n)) := by
  have hz : WJp p (0 : colimit (tower P0 n) ⟶ (0 : SymmetricSpectrum)) := by
    rw [StableAdams.PLocalPicardGroup.LocalSphere.WJp_iff_isIso_piSeq_Lc]
    intro q
    rw [ConcreteCategory.isIso_iff_bijective]
    have h1 := towerColim_PV P0 n hP0 q
    have h2 : PV p q (0 : SymmetricSpectrum) := PV_of_isZero p q (isZero_zero _)
    exact ⟨fun a b _ => @Subsingleton.elim _ h1 a b, fun b => ⟨0, @Subsingleton.elim _ h2 _ _⟩⟩
  have hw := whiskerLeft_WJp_of_cof p M.property (0 : colimit (tower P0 n) ⟶ 0) (towerColim_cof P0 n) zero_cof hz
  exact (PV_iff_of_WJp p _ hw i).2 (PV_of_isZero p i (TensorCone.tensor_zero_isZero M.obj))

/-- **A sequential diagram of `p`-local spectra with injective `π_i` transition maps and `p`-locally acyclic colimit
has vanishing `π_i` at its start.** -/
theorem seq_start_subsingleton (F : ℕ ⥤ SymmetricSpectrum) (i : ℤ) (hF : ∀ k, IsPLoc p (F.obj k))
    (hc : PV p i (colimit F)) (hinj : ∀ k, Function.Injective ((trueGroups i).map (F.map (homOfLE (Nat.zero_le k))))) :
    Subsingleton ((trueGroups i).obj (F.obj 0)) := by
  have hz : ∀ x : (trueGroups i).obj (F.obj 0), x = 0 := by
    intro x
    obtain ⟨k', a, ha⟩ := filtered_kill p F i hF hc 0 x
    rw [show a = homOfLE (Nat.zero_le k') from Subsingleton.elim _ _] at ha
    exact (injective_iff_map_eq_zero ((trueGroups i).map (F.map (homOfLE (Nat.zero_le k')))).hom).1 (hinj k') x ha
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- **Smash connectivity at a stage.** -/
theorem stage_smash_conn (M : CofSp) (hML : ∀ Y : SymmetricSpectrum, IsCof Y → IsPLoc p (M.obj ⊗ Y)) (c : ℤ)
    (hM : ∀ j ≤ c, Subsingleton ((trueGroups j).obj M.obj))
    (hP0 : ∀ q < n, Subsingleton ((trueGroups q).obj P0.obj)) (i : ℤ) (hi : i ≤ n + c) :
    Subsingleton ((trueGroups i).obj (M.obj ⊗ P0.obj)) := by
  haveI : PreservesColimitsOfSize.{0, 0} (tensorLeft M.obj) := (ihom.adjunction M.obj).leftAdjoint_preservesColimits
  have hstep : ∀ k : ℕ, Function.Injective
      ((trueGroups i).map (M.obj ◁ (tower P0 n).map (homOfLE (Nat.le_add_right k 1)))) := by
    intro k
    rw [tower_map_succ]
    have h0 : Subsingleton ((trueGroups i).obj (M.obj ⊗ (stageSeq P0 n k).W (n + k))) :=
      tensor_wedge_subsingleton p M hML _ (hM _ (by omega))
    have hb := cone_tensor_base_injective M.property (wedge_cof _ _) (stageSeq P0 n k).cof
      ((stageSeq P0 n k).w (n + k)) i h0
    have hCcof : IsCof (cA ((stageSeq P0 n k).w (n + k))) := attached_cof _ (wedge_cof _ _) (stageSeq P0 n k).cof
    have hu : WJp p (M.obj ◁ (u (arrJpAll p)).app (cA ((stageSeq P0 n k).w (n + k)))) :=
      whiskerLeft_WJp_of_cof p M.property _ hCcof ((stageSeq P0 n k).next (n + k)).cof (uJp_WJp p _)
    have huΩ : WOmega (M.obj ◁ (u (arrJpAll p)).app (cA ((stageSeq P0 n k).w (n + k)))) :=
      WOmega_of_WJp_of_local p _ hu (hML _ hCcof) (hML _ ((stageSeq P0 n k).next (n + k)).cof)
    have hub := Hom.trueGroups_bij _ huΩ i
    intro x y hxy
    change (trueGroups i).map (M.obj ◁ (bA ((stageSeq P0 n k).w (n + k)) ≫ (u (arrJpAll p)).app _)) x =
      (trueGroups i).map (M.obj ◁ (bA ((stageSeq P0 n k).w (n + k)) ≫ (u (arrJpAll p)).app _)) y at hxy
    rw [MonoidalCategory.whiskerLeft_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply] at hxy
    exact hb (hub.1 hxy)
  have hall : ∀ k : ℕ, Function.Injective
      ((trueGroups i).map (M.obj ◁ (tower P0 n).map (homOfLE (Nat.zero_le k)))) := by
    intro k
    induction k with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from Subsingleton.elim _ _, (tower P0 n).map_id,
        MonoidalCategory.whiskerLeft_id, (trueGroups i).map_id]
      intro x y h
      simpa using h
    | succ k ih =>
      rw [show homOfLE (Nat.zero_le (k + 1)) = homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_add_right k 1) from
        Subsingleton.elim _ _, (tower P0 n).map_comp, MonoidalCategory.whiskerLeft_comp, Functor.map_comp]
      intro x y hxy
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hxy
      exact ih (hstep k hxy)
  have hc : PV p i (colimit (tower P0 n ⋙ tensorLeft M.obj)) :=
    (PV_iff_of_iso p (preservesColimitIso (tensorLeft M.obj) (tower P0 n)) i).1 (tensor_towerColim_PV P0 n M hP0 i)
  exact seq_start_subsingleton (tower P0 n ⋙ tensorLeft M.obj) i (fun k => hML _ (stageSeq P0 n k).cof) hc hall

/-- **`p`-local smash connectivity**: if `π_q^{(p)} E = 0` for `q < n` and `M` is cofibrant with `π_j M = 0` for
`j ≤ c`, `M ⊗ -` landing in `p`-local spectra on cofibrant inputs, then `π_i(M ⊗ QE) = 0` for `i ≤ n + c`. -/
theorem smash_conn (M : CofSp) (hML : ∀ Y : SymmetricSpectrum, IsCof Y → IsPLoc p (M.obj ⊗ Y)) (c : ℤ)
    (hM : ∀ j ≤ c, Subsingleton ((trueGroups j).obj M.obj)) (E : SymmetricSpectrum)
    (hE : ∀ q < n, Subsingleton (lpi p q E)) (i : ℤ) (hi : i ≤ n + c) :
    Subsingleton ((trueGroups i).obj (M.obj ⊗ cofRep.obj E)) := by
  have hQE := cofRep_cofibrant E
  let P : Stage p :=
    { obj := (Q (arrJpAll p)).obj (cofRep.obj E)
      cof := by
        change genI.rlp.llp (initial.to _)
        rw [show initial.to ((Q (arrJpAll p)).obj (cofRep.obj E)) =
          initial.to (cofRep.obj E) ≫ (u (arrJpAll p)).app _ from initial.hom_ext _ _]
        exact genI.rlp.llp.comp_mem _ _ hQE (uJp_cof p _)
      fib := QJp_rlp p _ }
  have hP : ∀ q < n, Subsingleton ((trueGroups q).obj P.obj) := fun q hq =>
    (PV_iff_true p q (omegaRep_local_of_rlp_Jp p P.fib)).1
      ((PV_iff_of_WJp p _ (uJp_WJp p _) q).1
        ((PV_iff_of_WJp p (cofRepπ.app E) (WOmega_le_WJp p _ (q_WOmega E)) q).2
          ((PV_iff_lpi p q E).2 (hE q hq))))
  have h := stage_smash_conn P n M hML c hM hP i hi
  have hu : WJp p (M.obj ◁ (u (arrJpAll p)).app (cofRep.obj E)) :=
    whiskerLeft_WJp_of_cof p M.property _ hQE P.cof (uJp_WJp p _)
  have huΩ : WOmega (M.obj ◁ (u (arrJpAll p)).app (cofRep.obj E)) :=
    WOmega_of_WJp_of_local p _ hu (hML _ hQE) (hML _ P.cof)
  exact subsingleton_of_bijective_inv _ (Hom.trueGroups_bij _ huΩ i) h

end StableAdams.PLocalPicardGroup.InvertibleSpectra
