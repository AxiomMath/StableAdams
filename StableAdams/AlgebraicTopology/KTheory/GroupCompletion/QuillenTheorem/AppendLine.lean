module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.StabilizationHomology
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.StageHomology
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The append-line action on `B_sing 𝒰` and the prepend-unit localization

* **`preU`**: prepend a line on `𝒰`, `n ↦ 1 + n`, `u ↦ 1 ⊕ u`;
* **`symNat : trU 1 ⇒ preU`**: the continuous natural transformation with components the block symmetries
  `symU n 1 : n + 1 → 1 + n`. Naturality is the permutative symmetry law `sym_natural`. Hence
  **`symHomotopy`**: `B_sing(trU 1) ≃ B_sing(preU)`. This is the explicit permutation comparison between appending and
  prepending the unit;
* **`mext_pre`**: `diag(1, A)` in value form is `blk 1 (idV 1) A`; **`barInc_preU`**: on each summand `B U(n)`,
  `preU` is the prepend-unit homomorphism `sU n` followed by the inclusion at `n + 1`;
  **`stabU_sigmaU`**: `stabU ≫ sigmaU = sigmaU ≫ B_sing(preU)` for `sigmaUIso : ∐ singBar U(n) ≅ B_sing 𝒰`;
* **`uLineH_eq`**: on integral homology, `H(trU 1)` is `H(stabU)` transported along `sigmaUIso`;
* **`uLineLoc`**, **`seqData_uLineLoc`**: in **every degree `q`**, the map
  `H_q(B_sing 𝒰) → H_q(Sing T)`, obtained from `unitU` (through the frame zigzag) and `sigmaUIso`,
  satisfies the sequential-colimit conditions `SeqData` for the line `H(trU 1)` on `H_q(B_sing 𝒰)`
  and the line `lineTelH` on `H_q(Sing T)`. This is `seqData_unitU`, transported.

So `H_q(B𝒰)[line⁻¹] ≅ H_q(Tel)` for the source of the telescope cone. The localization theorem for
`S⁻¹𝒰` in degree `q` then amounts to identifying `H_q(B_sing S⁻¹𝒰)` with this localization.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Polynomial Module StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Prepending a line and the symmetry homotopy -/

/-- **Prepend a line** on `𝒰`: `n ↦ 1 + n`, `u ↦ 1 ⊕ u`. -/
def preU : ContArrowFunctor uContPermCat.toContArrowCat uContPermCat.toContArrowCat where
  obMap a := 1 + (show ℕ from a)
  morMap f := tensorMorU (mkU 1 1) f
  continuous_obMap := (continuous_of_discreteTopology : Continuous fun a : ℕ => 1 + a)
  continuous_morMap := continuous_tensorMorU.comp (continuous_const.prodMk continuous_id)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := uContPermCat.tensor_ident (1 : ℕ) a
  morMap_comp f g h := by
    have h' : uContPermCat.tgt (uContPermCat.ident (1 : ℕ)) = uContPermCat.src (uContPermCat.ident (1 : ℕ)) :=
      (uContPermCat.tgt_ident (1 : ℕ)).trans (uContPermCat.src_ident (1 : ℕ)).symm
    have e := uContPermCat.tensor_comp (uContPermCat.ident (1 : ℕ)) (uContPermCat.ident (1 : ℕ)) f g h' h
    have hj : uContPermCat.comp (uContPermCat.ident (1 : ℕ)) (uContPermCat.ident (1 : ℕ)) h' = uContPermCat.ident (1 : ℕ) :=
      ArrowCat.comp_ident' _ _ _ _
    rw [hj] at e
    exact e

/-- **The block symmetries** `trU 1 ⇒ preU`. -/
def symNat : ContArrowFunctor.ContNatTrans (trU 1) preU where
  app a := symU (show ℕ from a) 1
  continuous_app := continuous_of_discreteTopology
  src_app _ := rfl
  tgt_app _ := Nat.add_comm _ _
  naturality f := uContPermCat.sym_natural f (uContPermCat.ident (1 : ℕ))

/-- **Appending and prepending a line are homotopic on `B_sing 𝒰`.** -/
noncomputable def symHomotopy : SSet.Homotopy (trU 1).singNerveMap preU.singNerveMap := symNat.singHomotopy

/-! ### Summandwise comparison with the prepend-unit stabilization -/

theorem mext_pre {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    mext (KGeom.pre A) = Graded.blk 1 (idV 1) (mext A) := by
  funext k l
  unfold mext Graded.blk idV
  rcases k with _ | k <;> rcases l with _ | l
  · split_ifs <;> first | rfl | (exfalso; omega)
  · split_ifs <;> first | rfl | (exfalso; omega)
  · split_ifs <;> first | rfl | (exfalso; omega)
  · by_cases h : k + 1 < n + 1 ∧ l + 1 < n + 1
    · rw [dite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
      beta_reduce
      rw [dite_eq_left (by omega)]
      exact KGeom.pre_succ_succ A ⟨k, by omega⟩ ⟨l, by omega⟩
    · rw [dite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]
      beta_reduce
      rw [dite_eq_right (by omega)]

/-- **On each summand, prepending a line is the prepend-unit homomorphism.** -/
theorem barInc_preU (n : ℕ) :
    (barInc n).comp preU = (barFunctor (sU n) (continuous_sU n)).comp (barInc (n + 1)) := by
  refine ContArrowFunctor.ext' (funext fun _ => Nat.add_comm 1 n) (funext fun p => ?_)
  change tensorMorU (mkU 1 1) (⟨n, (show PUnit × UG (Fin n) from p).2⟩ : UMor) =
    (⟨n + 1, sU n (show PUnit × UG (Fin n) from p).2⟩ : UMor)
  refine morExtU (Nat.add_comm 1 n) ?_
  change valU (blockUnitary 1 n (1, (show PUnit × UG (Fin n) from p).2)) = valU (sU n _)
  rw [valU_block, valU_one]
  change _ = mext ((sU n (show PUnit × UG (Fin n) from p).2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
  rw [sU_coe, mext_pre]
  rfl

/-- **`stabU` is `B_sing(preU)` along `sigmaUIso`.** -/
theorem stabU_sigmaU : stabU ≫ sigmaU = sigmaU ≫ preU.singNerveMap := by
  ext K ⟨n, x⟩
  have h := congrArg (fun Φ => (ContArrowFunctor.singNerveMap Φ).app K x) (barInc_preU n)
  simp only [ContArrowFunctor.singNerveMap_comp, NatTrans.comp_app] at h
  exact h.symm

/-! ### Integral homology -/

/-- `H_q(B_sing 𝒰) ≃ H_q(∐ singBar U(n))` along `sigmaUIso`. -/
def eSig (q : ℕ) : (uNerve.homology (ModuleCat.of ℤ ℤ) q : ModuleCat ℤ) ≃ₗ[ℤ] KGeom.HU q :=
  (asIso (SSet.homologyMap sigmaU (ModuleCat.of ℤ ℤ) q)).symm.toLinearEquiv

/-- The line action on `H_q(B_sing 𝒰)` in every degree. -/
def uLineHq (q : ℕ) : (uNerve.homology (ModuleCat.of ℤ ℤ) q : ModuleCat ℤ) →ₗ[ℤ]
    (uNerve.homology (ModuleCat.of ℤ ℤ) q : ModuleCat ℤ) :=
  (SSet.homologyMap (trU 1).singNerveMap (ModuleCat.of ℤ ℤ) q).hom

/-- **On homology, the append-line action is the prepend-unit action.** -/
theorem uLineH_eq (q : ℕ) :
    SSet.homologyMap sigmaU (ModuleCat.of ℤ ℤ) q ≫ SSet.homologyMap (trU 1).singNerveMap (ModuleCat.of ℤ ℤ) q =
      SSet.homologyMap stabU (ModuleCat.of ℤ ℤ) q ≫ SSet.homologyMap sigmaU (ModuleCat.of ℤ ℤ) q := by
  rw [SSet.Homotopy.congr_homologyMap symHomotopy, ← SSet.homologyMap_comp, ← SSet.homologyMap_comp,
    stabU_sigmaU]

theorem eSig_line (q : ℕ) (x) : eSig q (uLineHq q x) = stabUH q (eSig q x) := by
  have e : SSet.homologyMap (trU 1).singNerveMap (ModuleCat.of ℤ ℤ) q ≫ inv (SSet.homologyMap sigmaU (ModuleCat.of ℤ ℤ) q) =
      inv (SSet.homologyMap sigmaU (ModuleCat.of ℤ ℤ) q) ≫ SSet.homologyMap stabU (ModuleCat.of ℤ ℤ) q := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← uLineH_eq, IsIso.inv_hom_id_assoc]
  exact congrArg (fun F => ModuleCat.Hom.hom F x) e

/-- **The localization map** `H_q(B_sing 𝒰) → H_q(Sing T)`. -/
def uLineLoc (q : ℕ) : (uNerve.homology (ModuleCat.of ℤ ℤ) q : ModuleCat ℤ) →ₗ[ℤ] HT q :=
  unitU q ∘ₗ (eSig q).toLinearMap

/-- **The sequential-colimit data of the line on `H_q(B_sing 𝒰)`**, transported from
`seqData_unitU`. -/
theorem seqData_uLineLoc (q : ℕ) : SeqData (uLineHq q) (lineTelH q) (uLineLoc q) := by
  obtain ⟨h1, h2, h3, h4⟩ := seqData_unitU q
  have hE : (eSig q : _ →ₗ[ℤ] KGeom.HU q) ∘ₗ uLineHq q = stabUH q ∘ₗ (eSig q : _ →ₗ[ℤ] KGeom.HU q) :=
    LinearMap.ext (eSig_line q)
  refine ⟨?_, h2, fun y => ?_, fun x x' hx => ?_⟩
  · apply LinearMap.ext
    intro x
    change unitU q (eSig q (uLineHq q x)) = lineTelH q (unitU q (eSig q x))
    rw [eSig_line]
    exact LinearMap.congr_fun h1 (eSig q x)
  · obtain ⟨k, x, hx⟩ := h3 y
    exact ⟨k, (eSig q).symm x, by simp [uLineLoc, hx]⟩
  · obtain ⟨k, hk⟩ := h4 (eSig q x) (eSig q x') hx
    refine ⟨k, (eSig q).injective ?_⟩
    exact (SeqLoc.u_pow_apply (eSig q : _ →ₗ[ℤ] KGeom.HU q) hE k x).trans
      (hk.trans (SeqLoc.u_pow_apply (eSig q : _ →ₗ[ℤ] KGeom.HU q) hE k x').symm)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
