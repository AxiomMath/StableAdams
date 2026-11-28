module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Translation
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.TranslationWeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope cone from `B_sing 𝒰` to `B_sing S⁻¹𝒰`

The comparison map `hocolim (B𝒰 →⊕1 B𝒰 →⊕1 ⋯) → B(S⁻¹𝒰)` is given by stage maps and specified
homotopies between consecutive stages. Here:

* `whiskerNat Φ τ`: left whiskering of a continuous natural transformation by a continuous internal functor
  (generic);
* **`trU j`**: translation `(−) ⊕ ℂ^j` on the unitary category `𝒰`, `n ↦ n + j`, `u ↦ u ⊕ 1_j`;
* `unitA`: the unit functor `𝒰 → S⁻¹𝒰` as a continuous internal functor (fields of `unitF`);
  **`unitA_trU`**: the strict square `trU 1 ⋙ unitA = unitA ⋙ trF (1, 0)`;
* **`stageF k := unitA ⋙ trF (0, k)`**: the `k`-th telescope stage, `n ↦ (n, k)`;
* **`stageF_succ`**: `trU 1 ⋙ stageF (k+1) = stageF k ⋙ trF (1, 1)`;
* **`stageHomotopy k`**: a simplicial homotopy
  `B_sing(stageF k) ≃ B_sing(trU 1) ≫ B_sing(stageF (k+1))`, coming from the stabilization transformation
  `stabNat`. So the stage maps form a homotopy-coherent cone on the line-translation telescope of `B_sing 𝒰`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-! ### Whiskering continuous natural transformations -/

section Whisker

variable {A C D : ContArrowCat.{0}}

theorem comp_congr_left' (D : ContArrowCat.{0}) {f f' g : D.Mor} (e : f = f') (h : D.tgt f = D.src g)
    (h' : D.tgt f' = D.src g) : D.comp f g h = D.comp f' g h' := by
  subst e; rfl

theorem comp_congr_right' (D : ContArrowCat.{0}) {f g g' : D.Mor} (e : g = g') (h : D.tgt f = D.src g)
    (h' : D.tgt f = D.src g') : D.comp f g h = D.comp f g' h' := by
  subst e; rfl

/-- **Left whiskering** of a continuous natural transformation. -/
def whiskerNat (Φ : ContArrowFunctor A C) {F G : ContArrowFunctor C D} (τ : ContArrowFunctor.ContNatTrans F G) :
    ContArrowFunctor.ContNatTrans (Φ.comp F) (Φ.comp G) where
  app c := τ.app (Φ.obMap c)
  continuous_app := τ.continuous_app.comp Φ.continuous_obMap
  src_app c := τ.src_app _
  tgt_app c := τ.tgt_app _
  naturality f := by
    refine (comp_congr_right' D (congrArg τ.app (Φ.tgt_morMap f).symm) _ ?_).trans
      ((τ.naturality (Φ.morMap f)).trans (comp_congr_left' D (congrArg τ.app (Φ.src_morMap f)) _ ?_))
    all_goals first
      | (change D.tgt (F.morMap (Φ.morMap f)) = _; rw [F.tgt_morMap, τ.src_app])
      | (change _ = D.src (G.morMap (Φ.morMap f)); rw [τ.tgt_app, G.src_morMap, Φ.src_morMap])

end Whisker

/-! ### Translation on the unitary category -/

/-- **Translation by `ℂ^j`** on `𝒰`: `n ↦ n + j`, `u ↦ u ⊕ 1_j`. -/
def trU (j : ℕ) : ContArrowFunctor uContPermCat.toContArrowCat uContPermCat.toContArrowCat where
  obMap a := (show ℕ from a) + j
  morMap f := tensorMorU f (mkU j 1)
  continuous_obMap := (continuous_of_discreteTopology : Continuous fun a : ℕ => a + j)
  continuous_morMap := continuous_tensorMorU.comp (continuous_id.prodMk continuous_const)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := uContPermCat.tensor_ident a j
  morMap_comp f g h := by
    have h' : uContPermCat.tgt (uContPermCat.ident j) = uContPermCat.src (uContPermCat.ident j) :=
      (uContPermCat.tgt_ident j).trans (uContPermCat.src_ident j).symm
    have e := uContPermCat.tensor_comp f g (uContPermCat.ident j) (uContPermCat.ident j) h h'
    have hj : uContPermCat.comp (uContPermCat.ident j) (uContPermCat.ident j) h' = uContPermCat.ident j :=
      ArrowCat.comp_ident' _ _ _ _
    rw [hj] at e
    exact e

/-- The unit functor `𝒰 → S⁻¹𝒰` as a continuous internal functor. -/
def unitA : ContArrowFunctor uContPermCat.toContArrowCat sContPermCat.toContArrowCat where
  obMap := unitF.obMap
  morMap := unitF.morMap
  continuous_obMap := unitF.continuous_obMap
  continuous_morMap := unitF.continuous_morMap
  src_morMap := unitF.src_morMap
  tgt_morMap := unitF.tgt_morMap
  morMap_ident := unitF.morMap_ident
  morMap_comp := unitF.morMap_comp

/-- **The unit intertwines the two line translations.** -/
theorem unitA_trU : (trU 1).comp unitA = unitA.comp (trF (1, 0)) :=
  ContArrowFunctor.ext'
    (funext fun a => by
      change (((show ℕ from a) + 1, 0) : ℕ × ℕ) = ((show ℕ from a) + 1, 0 + 0)
      rfl)
    (funext fun f => by
      change uMorS (tensorMorU (show UMor from f) (mkU 1 1)) = sTen (uMorS (show UMor from f)) (sId (1, 0))
      exact (uMorS_tensor _ (mkU 1 1)).trans (congrArg (sTen _) (uMorS_ident 1)))

/-! ### The telescope stages -/

/-- **The `k`-th telescope stage** `𝒰 → S⁻¹𝒰`, `n ↦ (n, k)`. -/
def stageF (k : ℕ) : ContArrowFunctor uContPermCat.toContArrowCat sContPermCat.toContArrowCat :=
  unitA.comp (trF (0, k))

/-- **Consecutive stages differ by stabilization.** -/
theorem stageF_succ (k : ℕ) : (trU 1).comp (stageF (k + 1)) = (stageF k).comp (trF (1, 1)) := by
  have e1 : (trU 1).comp (stageF (k + 1)) = unitA.comp ((trF (1, 0)).comp (trF (0, k + 1))) := by
    change ((trU 1).comp unitA).comp (trF (0, k + 1)) = _
    rw [unitA_trU]; rfl
  have e2 : (stageF k).comp (trF (1, 1)) = unitA.comp ((trF (0, k)).comp (trF (1, 1))) := rfl
  rw [e1, e2, trF_comp, trF_comp]
  congr 2
  exact Prod.ext rfl (by change 0 + (k + 1) = k + 1; omega)

/-- **The stage homotopy** `B_sing(stageF k) ≃ B_sing(trU 1) ≫ B_sing(stageF (k+1))`. -/
noncomputable def stageHomotopy (k : ℕ) :
    SSet.Homotopy (stageF k).singNerveMap ((trU 1).singNerveMap ≫ (stageF (k + 1)).singNerveMap) := by
  rw [← ContArrowFunctor.singNerveMap_comp, stageF_succ]
  exact (whiskerNat (stageF k) stabNat).singHomotopy

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
