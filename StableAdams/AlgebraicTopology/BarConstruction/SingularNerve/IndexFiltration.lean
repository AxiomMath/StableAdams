module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.InverseImageLift
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeHomology
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LowFiltrationColimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Index filtrations of internal categories

Generic, for a continuous internal category `A` and a continuous index `idx : A.Ob → ℕ`:

* **`gLowSet A idx k`**, **`gLowCat A idx k := fullSub A (gLowSet A idx k)`**: the objects of index `≤ k`;
  **`gLowIncF`**, **`gLowDiag`**, **`gLowCocone`** (legs: the inclusions);
* **`gLowCoconeIsColimit`**: `B_sing A` is the sequential colimit of the `B_sing(gLowCat A idx k)` in `SSet`
  (a compact family of strings has bounded indices, **`exists_gBound`**; inclusions are injective);
* **`gLowHomologyIsColimit q`**, **`exists_gLowIncH`**: every class of `H_q(B_sing A; ℤ)` comes from
  some stage.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- Integral homology of the singular nerve. -/
abbrev gHom (C : ContArrowCat.{0}) (q : ℕ) : ModuleCat ℤ := C.singNerve.homology (ModuleCat.of ℤ ℤ) q

section Generic

variable (A : ContArrowCat.{0}) (idx : A.Ob → ℕ)

/-- Objects of index at most `k`. -/
def gLowSet (k : ℕ) : Set A.Ob := {a | idx a ≤ k}

/-- **The part of `A` of index at most `k`.** -/
abbrev gLowCat (k : ℕ) : ContArrowCat.{0} := fullSub A (gLowSet A idx k)

theorem gLowSet_mono {j k : ℕ} (h : j ≤ k) : gLowSet A idx j ⊆ gLowSet A idx k :=
  fun _ (ha : _ ≤ j) => le_trans ha h

/-- `A_{≤k} ⊂ A_{≤k+1}`. -/
def gLowIncF (k : ℕ) : ContArrowFunctor (gLowCat A idx k) (gLowCat A idx (k + 1)) where
  obMap a := (⟨(show gLowSet A idx k from a).1,
    gLowSet_mono A idx (Nat.le_succ k) (show gLowSet A idx k from a).2⟩ : gLowSet A idx (k + 1))
  morMap F := (⟨(show subMor A (gLowSet A idx k) from F).1,
    gLowSet_mono A idx (Nat.le_succ k) (show subMor A (gLowSet A idx k) from F).2.1,
    gLowSet_mono A idx (Nat.le_succ k) (show subMor A (gLowSet A idx k) from F).2.2⟩ :
      subMor A (gLowSet A idx (k + 1)))
  continuous_obMap := by
    have := (gLowCat A idx k).cgOb
    have h1 : Continuous fun a : (gLowCat A idx k).Ob => (show gLowSet A idx k from a) := continuous_kspace_val
    exact continuous_toKSpace_of ((continuous_subtype_val.comp h1).subtype_mk _)
  continuous_morMap := by
    have := (gLowCat A idx k).cgMor
    have h1 : Continuous fun F : (gLowCat A idx k).Mor => (show subMor A (gLowSet A idx k) from F) :=
      continuous_kspace_val
    exact continuous_toKSpace_of ((continuous_subtype_val.comp h1).subtype_mk _)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

theorem gLowIncF_sing (k : ℕ) :
    (gLowIncF A idx k).singNerveMap ≫ (subValF A (gLowSet A idx (k + 1))).singNerveMap =
      (subValF A (gLowSet A idx k)).singNerveMap := by
  rw [← ContArrowFunctor.singNerveMap_comp]
  rfl

/-- **The sequence** `B_sing(A_{≤0}) → B_sing(A_{≤1}) → ⋯`. -/
abbrev gLowDiag : ℕ ⥤ SSet.{0} := Functor.ofSequence fun k => (gLowIncF A idx k).singNerveMap

/-- **The inclusions into `B_sing A`.** -/
def gLowCocone : Cocone (gLowDiag A idx) where
  pt := A.singNerve
  ι := NatTrans.ofSequence (F := gLowDiag A idx) (G := (Functor.const ℕ).obj _)
    (fun k => (subValF A (gLowSet A idx k)).singNerveMap) fun k => by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (gLowIncF_sing A idx k).trans (Category.comp_id _).symm

theorem gLowCocone_ι (k : ℕ) : (gLowCocone A idx).ι.app k = (subValF A (gLowSet A idx k)).singNerveMap := rfl

variable {A idx}

/-- **A compact family of strings has bounded indices.** -/
theorem exists_gBound (hidx : Continuous idx) {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    (g : C(X, A.Level n)) : ∃ K, ∀ x i, idx ((g x).obj i) ≤ K := by
  have hc : Continuous fun x => fun i : Fin (n + 1) => idx ((g x).obj i) := by
    refine continuous_pi fun i => ?_
    exact hidx.comp ((continuous_apply i).comp (continuous_fst.comp ((A.continuous_coords n).comp g.continuous)))
  obtain ⟨K, hK⟩ := (isCompact_range hc).finite_of_discrete.bddAbove
  exact ⟨Finset.univ.sup K, fun x i => le_trans (hK ⟨x, rfl⟩ i) (Finset.le_sup (Finset.mem_univ i))⟩

/-- **`B_sing A` is the sequential colimit of the `B_sing(A_{≤k})`.** -/
def gLowCoconeIsColimit (hidx : Continuous idx) : IsColimit (gLowCocone A idx) :=
  evaluationJointlyReflectsColimits _ fun Δ => Types.FilteredColimit.isColimitOf _ _
    (fun x => by
      let g := (TopCat.of (A.Level Δ.unop.len)).toSSetObjEquivSet Δ x
      obtain ⟨K, hK⟩ := exists_gBound hidx g
      have hs : ∀ t i, (g t).obj i ∈ gLowSet A idx K := fun t i => hK t i
      let g' : C(stdSimplex ℝ (Fin (Δ.unop.len + 1)), (gLowCat A idx K).Level Δ.unop.len) :=
        ⟨fun t => liftStr (g t) (hs t), continuous_liftStr g g.continuous hs⟩
      refine ⟨K, ((TopCat.of ((gLowCat A idx K).Level Δ.unop.len)).toSSetObjEquivSet Δ).symm g', ?_⟩
      apply ((TopCat.of (A.Level Δ.unop.len)).toSSetObjEquivSet Δ).injective
      change _ = (TopCat.of (A.Level Δ.unop.len)).toSSetObjEquivSet Δ
        ((TopCat.toSSet.map ((subValF A (gLowSet A idx K)).nerveMap.app Δ)).app Δ _)
      refine ContinuousMap.ext fun t => ?_
      change (subValF A (gLowSet A idx K)).levelMap Δ.unop.len
          (((TopCat.of ((gLowCat A idx K).Level Δ.unop.len)).toSSetObjEquivSet Δ
            (((TopCat.of ((gLowCat A idx K).Level Δ.unop.len)).toSSetObjEquivSet Δ).symm g')) t) = g t
      rw [Equiv.apply_symm_apply]
      exact levelMap_liftStr (g t) (hs t))
    (fun i j xi xj h => by
      refine ⟨i + j, homOfLE (Nat.le_add_right i j), homOfLE (Nat.le_add_left j i), ?_⟩
      have wi := congrArg (fun φ => φ.app Δ xi) ((gLowCocone A idx).w (homOfLE (Nat.le_add_right i j)))
      have wj := congrArg (fun φ => φ.app Δ xj) ((gLowCocone A idx).w (homOfLE (Nat.le_add_left j i)))
      simp only [NatTrans.comp_app] at wi wj
      have hk : ((gLowCocone A idx).ι.app (i + j)).app Δ
            (((gLowDiag A idx).map (homOfLE (Nat.le_add_right i j))).app Δ xi) =
          ((gLowCocone A idx).ι.app (i + j)).app Δ
            (((gLowDiag A idx).map (homOfLE (Nat.le_add_left j i))).app Δ xj) :=
        wi.trans (h.trans wj.symm)
      exact singNerveMap_subValF_injective Δ hk)

/-- **Integral homology of `B_sing A` is the colimit over the index filtration**, in every degree. -/
def gLowHomologyIsColimit (hidx : Continuous idx) (q : ℕ) :
    IsColimit ((SSet.homologyFunctor (ModuleCat.of ℤ ℤ) q).mapCocone (gLowCocone A idx)) :=
  HomFilt.hc_homology_isColimit (isColimitOfPreserves chZ (gLowCoconeIsColimit hidx)) q

/-- **Every class of `H_q(B_sing A)` comes from some `A_{≤k}`.** -/
theorem exists_gLowIncH (hidx : Continuous idx) (q : ℕ) (z : gHom A q) :
    ∃ k, ∃ y : gHom (gLowCat A idx k) q,
      (SSet.homologyMap (subValF A (gLowSet A idx k)).singNerveMap (ModuleCat.of ℤ ℤ) q).hom y = z := by
  obtain ⟨k, y, hy⟩ := HomFilt.mc_surj (gLowHomologyIsColimit hidx q) z
  exact ⟨k, y, hy⟩

end Generic

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
