module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.CommaAcyclic
import Mathlib.Tactic.Basify
import StableAdams.Topology.Homotopy.Connectivity.SequentialColimitContractible
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.WeakEquivalence
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LowFiltrationColimit
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `B_sing 𝒯 → B_sing S⁻¹𝒰` is a weak equivalence

* **`cE_null`**: the inclusion of the fixed-`β` fibre into `tComma b` is null-homotopic after realization (its
  continuous initial contraction realizes to a contraction);
* **`leg_null`**: every leg `|B_sing(cLow b k)| → |B_sing(tComma b)|` of the index filtration is null-homotopic: it is
  homotopic to the push to level `k + b₂` (`commaPushNat`), then along the rotation path (`rotPath`), into the fibre;
* **`wcontr_tComma`**: so every comma category `b ↓ (𝒯 ⊂ S⁻¹𝒰)` has a weakly contractible singular nerve
  (`wcontr_of_seq` on the filtration, `gLowCoconeIsColimit`);
* **`telValF_weak`**: by the weak Theorem A (`weak_singNerveMap_of_wcontr`), `B_sing 𝒯 → B_sing S⁻¹𝒰` is a weak
  equivalence (its geometric realization is a weak homotopy equivalence).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification Topology unitInterval StableAdams.ConnectiveComplexKTheory.Graded
open StableAdams.ConnectiveComplexKTheory.HomologicalFibre
open scoped Topology.Homotopy

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- The realized map. -/
abbrev rH {X Y : SSet.{0}} (f : X ⟶ Y) : C(SSet.toTop.obj X, SSet.toTop.obj Y) := (SSet.toTop.map f).hom

theorem rH_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) : rH (f ≫ g) = (rH g).comp (rH f) := by
  simp [rH]

theorem rH_singNerve_comp {A B C : ContArrowCat.{0}} (F : ContArrowFunctor A B) (G : ContArrowFunctor B C) :
    rH (F.comp G).singNerveMap = (rH G.singNerveMap).comp (rH F.singNerveMap) := by
  rw [ContArrowFunctor.singNerveMap_comp, rH_comp]

variable {b : sContPermCat.toContArrowCat.Ob}

/-- **The realized inclusion of the fixed-`β` fibre is null-homotopic.** -/
theorem cE_null {k : ℕ} (e₀ : (cE b k).Ob) : ∃ y : SSet.toTop.obj (tComma b).singNerve,
    (rH (subValF (tComma b) (sE b k)).singNerveMap).Homotopic (ContinuousMap.const _ y) := by
  let τ : ContArrowFunctor.ContNatTrans (constF e₀) (ContArrowFunctor.id (cE b k)) :=
    { app := ιE e₀
      continuous_app := continuous_ιE e₀
      src_app := ιE_src e₀
      tgt_app := ιE_tgt e₀
      naturality := fun f => (ident_comp' _ _ (ιE_src e₀ _) _).trans (ιE_nat e₀ f _).symm }
  have h1 : (rH (constF e₀).singNerveMap).Homotopic (rH (ContArrowFunctor.id (cE b k)).singNerveMap) :=
    realHomotopic τ.singHomotopy
  rw [ContArrowFunctor.singNerveMap_id, singNerveMap_constF] at h1
  have hS := subsingleton_toTop_zero
  let p : SSet.toTop.obj (Δ[0] : SSet.{0}) :=
    (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.stdSimplexHomeo 0) ⟨fun _ => 1, by simp, by simp⟩
  let y₀ := rH (constPt e₀) p
  have hc : rH (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt (cE b k).singNerve ≫ constPt e₀) = ContinuousMap.const _ y₀ := by
    ext z
    rw [rH_comp]
    change rH (constPt e₀) _ = rH (constPt e₀) p
    rw [Subsingleton.elim (rH (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt (cE b k).singNerve) z) p]
  rw [hc] at h1
  have hid : rH (𝟙 (cE b k).singNerve) = ContinuousMap.id _ := by simp [rH]
  rw [hid] at h1
  refine ⟨rH (subValF (tComma b) (sE b k)).singNerveMap y₀, ?_⟩
  have := (ContinuousMap.Homotopic.refl (rH (subValF (tComma b) (sE b k)).singNerveMap)).comp h1.symm
  simpa using this

/-- **The legs of the index filtration at levels `k ≥ b₂` are null-homotopic.** -/
theorem leg_null_of_le {k : ℕ} (hk : (show ℕ × ℕ from b).2 ≤ k) : ∃ y : SSet.toTop.obj (tComma b).singNerve,
    (rH (cLowI b k).singNerveMap).Homotopic (ContinuousMap.const _ y) := by
  let G' := fullLift (cPush b k) (cPush_mem b k)
  let e₀ := (rotOneF b k).obMap (G'.obMap (baseLow b hk))
  obtain ⟨y, hy⟩ := cE_null e₀
  refine ⟨y, ?_⟩
  have h1 : (rH (cLowI b k).singNerveMap).Homotopic (rH (cPush b k).singNerveMap) :=
    realHomotopic (commaPushNat (cLowI b k) (cPushK b k) (cPushT b k)).singHomotopy
  have e1 : cPush b k = G'.comp (subValF (tComma b) (sD b k)) := (fullLift_comp _ _).symm
  rw [e1, rH_singNerve_comp, ← rotF_zero b k] at h1
  have h2 : (rH ((rotPath b k).F 0).singNerveMap).Homotopic (rH ((rotPath b k).F 1).singNerveMap) :=
    realHomotopic (rotPath b k).homotopy
  have e2 : (rotPath b k).F 1 = (rotOneF b k).comp (subValF (tComma b) (sE b k)) := (fullLift_comp _ _).symm
  rw [e2, rH_singNerve_comp] at h2
  have h3 := (h2.comp (ContinuousMap.Homotopic.refl (rH G'.singNerveMap)))
  have h4 := (hy.comp (ContinuousMap.Homotopic.refl ((rH (rotOneF b k).singNerveMap).comp (rH G'.singNerveMap))))
  refine h1.trans (h3.trans ?_)
  rw [ContinuousMap.comp_assoc]
  simpa using h4

/-- **Every leg of the index filtration is null-homotopic.** -/
theorem leg_null (k : ℕ) : ∃ y : SSet.toTop.obj (tComma b).singNerve,
    (rH (cLowI b k).singNerveMap).Homotopic (ContinuousMap.const _ y) := by
  have hs : gLowSet (tComma b) (cIdx b) k ⊆ gLowSet (tComma b) (cIdx b) (k + (show ℕ × ℕ from b).2) :=
    gLowSet_mono _ _ (Nat.le_add_right _ _)
  obtain ⟨y, hy⟩ := leg_null_of_le (b := b) (Nat.le_add_left (show ℕ × ℕ from b).2 k)
  refine ⟨y, ?_⟩
  have e : cLowI b k = (fullIncl hs).comp (cLowI b (k + (show ℕ × ℕ from b).2)) := (fullIncl_comp hs).symm
  rw [e, rH_singNerve_comp]
  simpa using hy.comp (ContinuousMap.Homotopic.refl (rH (fullIncl hs).singNerveMap))

variable (b)

theorem mono_lowLeg (k : ℕ) : Mono (cLowI b k).singNerveMap := by
  refine ⟨fun a c h => ?_⟩
  ext Δ x
  exact singNerveMap_subValF_injective Δ (congrArg (fun φ => φ.app Δ x) h)

theorem mono_lowTrans (n : ℕ) : Mono ((gLowDiag (tComma b) (cIdx b)).map (homOfLE n.le_succ)) := by
  rw [Functor.ofSequence_map_homOfLE_succ]
  have hm := mono_lowLeg b (n + 1)
  have : Mono ((gLowIncF (tComma b) (cIdx b) n).singNerveMap ≫ (cLowI b (n + 1)).singNerveMap) := by
    rw [gLowIncF_sing]; exact mono_lowLeg b n
  exact @mono_of_mono _ _ _ _ _ _ (cLowI b (n + 1)).singNerveMap this

/-- **Every comma category `b ↓ (𝒯 ⊂ S⁻¹𝒰)` is weakly contractible.** -/
theorem wcontr_tComma : StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.WContr (tComma b).singNerve :=
  wcontr_of_seq (mono_lowTrans b) (gLowCoconeIsColimit (continuous_cIdx b)) (constPt (baseOb b))
    fun k => leg_null k

/-- **`B_sing 𝒯 → B_sing S⁻¹𝒰` is a weak equivalence.** -/
theorem telValF_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence telValF.singNerveMap := by
  have : DiscreteTopology sContPermCat.toContArrowCat.Ob := inferInstanceAs (DiscreteTopology (ℕ × ℕ))
  exact weak_singNerveMap_of_wcontr telValF fun b => wcontr_comCol_of_commaCat telValF b (wcontr_tComma b)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
