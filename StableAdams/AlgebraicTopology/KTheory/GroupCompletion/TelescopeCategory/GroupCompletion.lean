module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LowFiltrationColimit
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.SequentialColimitCriterion
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# group-completion theorem for the telescope subcategory `𝒯`, in every degree

* **`lowIncLE h`**: `𝒯_{≤i} ⊂ 𝒯_{≤j}` for `i ≤ j`, and **`lowDiag_map`**: it is the transition map of the
  sequence `lowDiag` (the legs of the colimit cocone are monomorphisms);
* **`trU_zero`**, **`trU_succ`**, **`homology_trU`**: appending `K` lines is the `K`-th power of the line on
  `H_q(B_sing 𝒰)`;
* **`stage0Low`**: stage `0` into `𝒯_{≤0}`; **`transport_stage0`**: stage `0`, then the inclusion into
  `𝒯_{≤K}`, then the transport to level `K`, is exactly `trU K` (append `K` lines);
* **`tel_injCond`**: if two classes of `H_q(B_sing 𝒰)` have equal unit images in `H_q(B_sing 𝒯)`, they agree after
  finitely many lines. Equality in the colimit is realised in some `𝒯_{≤K}`, and the transport turns it into an
  equality after `K` lines;
* **`tLineH_bijective`**: the line acts bijectively on `H_q(B_sing 𝒯)`, from level support and `tel_injCond`;
* **`tDesc_bijective`**: **for every `q`, the canonical comparison `tDesc q : H_q(Sing T; ℤ) → H_q(B_sing 𝒯; ℤ)`
  is bijective.** This is group-completion statement for `𝒯` (`tDesc_bijective_iff`), with all three
  conditions proved.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### General inclusions and the transition maps -/

/-- `𝒯_{≤i} ⊂ 𝒯_{≤j}`. -/
def lowIncLE {i j : ℕ} (h : i ≤ j) : ContArrowFunctor (lowCat i) (lowCat j) where
  obMap a := (⟨(show lowSet i from a).1, lowSet_mono h (show lowSet i from a).2⟩ : lowSet j)
  morMap F := (⟨(show subMor telCat (lowSet i) from F).1,
    lowSet_mono h (show subMor telCat (lowSet i) from F).2.1,
    lowSet_mono h (show subMor telCat (lowSet i) from F).2.2⟩ : subMor telCat (lowSet j))
  continuous_obMap := by
    have := (lowCat i).cgOb
    have h1 : Continuous fun a : (lowCat i).Ob => (show lowSet i from a) := continuous_kspace_val
    exact continuous_toKSpace_of ((continuous_subtype_val.comp h1).subtype_mk _)
  continuous_morMap := by
    have := (lowCat i).cgMor
    have h1 : Continuous fun F : (lowCat i).Mor => (show subMor telCat (lowSet i) from F) :=
      continuous_kspace_val
    exact continuous_toKSpace_of ((continuous_subtype_val.comp h1).subtype_mk _)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

theorem lowIncLE_sing {i j : ℕ} (h : i ≤ j) :
    (lowIncLE h).singNerveMap ≫ (subValF telCat (lowSet j)).singNerveMap =
      (subValF telCat (lowSet i)).singNerveMap := by
  rw [← ContArrowFunctor.singNerveMap_comp]
  rfl

theorem lowLeg_mono (j : ℕ) {X : SSet.{0}} (a b : X ⟶ lowDiag.obj j)
    (h : a ≫ (subValF telCat (lowSet j)).singNerveMap = b ≫ (subValF telCat (lowSet j)).singNerveMap) :
    a = b := by
  ext Δ x
  exact singNerveMap_subValF_injective Δ (congrArg (fun φ => φ.app Δ x) h)

/-- **The transition maps of the sequence are the inclusions.** -/
theorem lowDiag_map {i j : ℕ} (f : i ⟶ j) : lowDiag.map f = (lowIncLE (leOfHom f)).singNerveMap := by
  apply lowLeg_mono j
  have w := lowCocone.w f
  rw [lowCocone_ι, lowCocone_ι] at w
  exact w.trans (lowIncLE_sing _).symm

/-! ### Appending lines -/

theorem trU_zero : trU 0 = ContArrowFunctor.id uContPermCat.toContArrowCat := by
  refine ContArrowFunctor.ext' rfl (funext fun f => ?_)
  change tensorMorU f (mkU 0 1) = f
  refine morExtU (Nat.add_zero _) ?_
  change valU (blockUnitary f.1 0 (f.2, 1)) = valU f.2
  rw [valU_block, valU_one, blk_eq_blk2]
  exact blk2_zero_right (valU_supp f.2) _ idV_zero_apply

theorem trU_succ (K : ℕ) : trU (K + 1) = (trU K).comp (trU 1) := by
  refine ContArrowFunctor.ext' rfl (funext fun f => ?_)
  change tensorMorU f (mkU (K + 1) 1) = tensorMorU (tensorMorU f (mkU K 1)) (mkU 1 1)
  refine morExtU (Nat.add_assoc _ _ _).symm ?_
  change valU (blockUnitary f.1 (K + 1) (f.2, 1)) =
    valU (blockUnitary (f.1 + K) 1 ((blockUnitary f.1 K (f.2, 1)), 1))
  rw [valU_block, valU_block, valU_block, valU_one, valU_one, valU_one, blk_eq_blk2, blk_eq_blk2,
    blk_eq_blk2, idV_add_eq_blk2, blk2_assoc]

/-- **Appending `K` lines is the `K`-th power of the line on homology.** -/
theorem homology_trU (q K : ℕ) :
    (SSet.homologyMap (trU K).singNerveMap (ModuleCat.of ℤ ℤ) q).hom = uLineH q ^ K := by
  induction K with
  | zero =>
    rw [trU_zero, ContArrowFunctor.singNerveMap_id, SSet.homologyMap_id, pow_zero]
    rfl
  | succ K ih =>
    rw [trU_succ, ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp, pow_succ', ← ih]
    rfl

/-! ### The transport of the unit -/

/-- **Stage `0` into `𝒯_{≤0}`.** -/
abbrev stage0Low : ContArrowFunctor uContPermCat.toContArrowCat (lowCat 0) := (stageL 0).comp (levelInLow 0)

theorem stage0Low_comp : stage0Low.comp (subValF telCat (lowSet 0)) = stageT 0 := ContArrowFunctor.ext' rfl rfl

theorem telUnitV_of_level (f : SMor) (_hβ : f.β = idV f.n) (hN : f.N = f.n) : telUnitV f = f.α := by
  have hM := telArr_M_eq f hN
  funext a l
  unfold telUnitV
  split_ifs with hl
  · rfl
  · rw [colS f.sφ a _ (by omega), colS f.sα a l (by omega)]

/-- **Stage `0`, the inclusion into `𝒯_{≤K}` and the transport to level `K` append `K` lines.** -/
theorem transport_stage0 (K : ℕ) :
    (stage0Low.comp (lowIncLE (Nat.zero_le K))).comp (transportF K) = trU K := by
  refine ContArrowFunctor.ext' (funext fun n => ?_) (funext fun u => ?_)
  · change (show ℕ from n) + 0 + (K - (0 + 0)) = (show ℕ from n) + K
    omega
  · change transportArr K ⟨stageArr 0 u, (stageArr_mem 0 u).1⟩ = tensorMorU u (mkU K 1)
    refine morExtU (by change u.1 + 0 + (K - (0 + 0)) = u.1 + K; omega) ?_
    rw [valU_transportArr]
    change ctV (blk2 (stageArr 0 u).M (stageArr 0 u).M (telUnitV (stageArr 0 u)) (idV (K - (stageArr 0 u).N))) =
      valU (blockUnitary u.1 K (u.2, 1))
    rw [telUnitV_of_level _ (stageArr_mem 0 u).1 (levelArr_N _ (stageArr_mem 0 u)),
      stageArr_alpha 0 (show UMor from u),
      valU_block, valU_one, blk_eq_blk2, ctV_blk2, ctV_ctV, ctV_idV]
    change blk2 (u.1 + 0) (u.1 + 0) (valU u.2) (idV (K - (0 + 0))) = blk2 u.1 u.1 (valU u.2) (idV K)
    rw [Nat.add_zero, Nat.zero_add, Nat.sub_zero]

theorem transportH_stage0 (q K : ℕ) (x : HU q) :
    transportH K q ((SSet.homologyMap (lowIncLE (Nat.zero_le K)).singNerveMap (ModuleCat.of ℤ ℤ) q).hom
      ((SSet.homologyMap stage0Low.singNerveMap (ModuleCat.of ℤ ℤ) q).hom x)) = (uLineH q ^ K) x := by
  rw [← homology_trU, ← transport_stage0]
  simp only [ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp]
  rfl

theorem tLeg_zero_eq (q : ℕ) (x : HU q) :
    tLeg q 0 x = lowIncH 0 q ((SSet.homologyMap stage0Low.singNerveMap (ModuleCat.of ℤ ℤ) q).hom x) := by
  unfold tLeg lowIncH
  rw [← stage0Low_comp, ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp]
  rfl

/-! ### theorem for `𝒯` -/

/-- **The injectivity condition**: unit-equal classes agree after finitely many lines. -/
theorem tel_injCond (q : ℕ) (x x' : HU q) (h : tLeg q 0 x = tLeg q 0 x') :
    ∃ k, (uLineH q ^ k) x = (uLineH q ^ k) x' := by
  rw [tLeg_zero_eq, tLeg_zero_eq] at h
  obtain ⟨K, f, hf⟩ := HomFilt.mc_eq (lowHomologyIsColimit q) _ _ h
  have hK : (0 : ℕ) ≤ K := Nat.zero_le K
  have e : f = homOfLE hK := Subsingleton.elim _ _
  subst e
  refine ⟨K, ?_⟩
  rw [← transportH_stage0, ← transportH_stage0]
  congr 1
  have hm := lowDiag_map (homOfLE hK)
  change (SSet.homologyMap (lowDiag.map (homOfLE hK)) (ModuleCat.of ℤ ℤ) q).hom _ =
    (SSet.homologyMap (lowDiag.map (homOfLE hK)) (ModuleCat.of ℤ ℤ) q).hom _ at hf
  rw [hm] at hf
  exact hf

theorem tLeg_shift (q k j : ℕ) (x : HU q) : tLeg q k x = tLeg q (k + j) ((uLineH q ^ j) x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ih, pow_succ', Module.End.mul_apply, ← Nat.add_assoc]
    exact LinearMap.congr_fun (tLeg_succ q (k + j)) ((uLineH q ^ j) x)

theorem tLeg_shift' (q k j N : ℕ) (h : k + j = N) (x : HU q) : tLeg q k x = tLeg q N ((uLineH q ^ j) x) := by
  rw [tLeg_shift q k j x, h]

theorem tLine_tLeg_succ_apply (q k : ℕ) (x : HU q) : tLineH q (tLeg q (k + 1) x) = tLeg q k x :=
  LinearMap.congr_fun (tLine_tLeg_succ q k) x

/-- **The line acts bijectively on `H_q(B_sing 𝒯)`.** -/
theorem tLineH_bijective (q : ℕ) : Function.Bijective (tLineH q) := by
  constructor
  · intro a b hab
    obtain ⟨k, x, rfl⟩ := tel_level_support q a
    obtain ⟨k', x', rfl⟩ := tel_level_support q b
    rw [tLeg_shift' q k (k' + 1) (k + k' + 1) (by omega) x,
      tLeg_shift' q k' (k + 1) (k + k' + 1) (by omega) x'] at hab ⊢
    rw [tLine_tLeg_succ_apply, tLine_tLeg_succ_apply] at hab
    have h0 := congrArg (tLineH q ^ (k + k')) hab
    rw [tLine_pow_tLeg, tLine_pow_tLeg] at h0
    obtain ⟨m, hm⟩ := tel_injCond q _ _ h0
    rw [tLeg_shift q (k + k' + 1) m, tLeg_shift q (k + k' + 1) m ((uLineH q ^ (k + 1)) x'), hm]
  · intro z
    obtain ⟨k, x, rfl⟩ := tel_level_support q z
    exact ⟨tLeg q (k + 1) x, tLine_tLeg_succ_apply q k x⟩

/-- **group-completion theorem for `𝒯`, in every degree**: the canonical comparison
`H_q(Sing T; ℤ) → H_q(B_sing 𝒯; ℤ)` is bijective. -/
theorem tDesc_bijective (q : ℕ) : Function.Bijective (tDesc q) :=
  (tDesc_bijective_iff q).2 ⟨tLineH_bijective q, tel_surjCond q, tel_injCond q⟩

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
