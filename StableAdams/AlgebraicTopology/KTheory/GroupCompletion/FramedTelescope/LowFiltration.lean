module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.NerveLevel
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LowFiltrationColimit
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.CommaAcyclic
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The parts `𝒯fr_{≤k}` of the framed telescope category

* **`frIdx`**: the level `n` of a framed object `(n, V)`; **`frLow k`**: the full subcategory of level `≤ k` (the
  generic `gLowCat`);
* **`frLowForget k : 𝒯fr_{≤k} → 𝒯_{≤k}`**, the restriction of `𝒯fr → 𝒯`;
* **`frLift_mem`**: lifting a string of `𝒯` of level `≤ k` keeps every framed object at level `≤ k`; so the level
  section `frLift` and the contraction `frH` restrict to the parts (`frLowInv`, `frLowH`);
* **`frLowHE k p`**: every level of `frLowForget k` is a homotopy equivalence; **`frLowForget_weak`**:
  `B_sing(𝒯fr_{≤k}) → B_sing(𝒯_{≤k})` is a weak equivalence.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification Simplicial StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.HomologicalFibre

/-- The level of a framed object. -/
def frIdx (x : frCat.Ob) : ℕ := (show FrOb from x).1

theorem continuous_frIdx : Continuous frIdx := continuous_fst.comp (continuous_kspace_val (Y := FrOb))

/-- Framed objects of level at most `k`. -/
abbrev frLowSet (k : ℕ) : Set frCat.Ob := gLowSet frCat frIdx k

/-- **The part of `𝒯fr` of level at most `k`.** -/
abbrev frLow (k : ℕ) : ContArrowCat.{0} := gLowCat frCat frIdx k

instance frLowLevelTop (k p : ℕ) : TopologicalSpace ((frLow k).Level p) :=
  ContArrowCat.instTopologicalSpaceLevel _ p

instance frLowLevelUcg (k p : ℕ) : UCompactlyGeneratedSpace.{0} ((frLow k).Level p) :=
  ContArrowCat.instUCompactlyGeneratedSpaceLevel _ p

instance ucg_I_frLow (k p : ℕ) : UCompactlyGeneratedSpace.{0} (unitInterval × (frLow k).Level p) :=
  ucg_I_level (frLow k) p

theorem frForget_low (k : ℕ) (c : (frLow k).Ob) :
    ((subValF frCat (frLowSet k)).comp frForget).obMap c ∈ lowSet k :=
  (show frLowSet k from c).2

/-- **`𝒯fr_{≤k} → 𝒯_{≤k}`.** -/
def frLowForget (k : ℕ) : ContArrowFunctor (frLow k) (lowCat k) :=
  fullLift ((subValF frCat (frLowSet k)).comp frForget) (frForget_low k)

variable (k p : ℕ)

/-- Strings of `𝒯fr_{≤k}` as strings of `𝒯fr`. -/
abbrev sF : (frLow k).Level p → frCat.Level p := (subValF frCat (frLowSet k)).levelMap p

/-- Strings of `𝒯_{≤k}` as strings of `𝒯`. -/
abbrev sT : (lowCat k).Level p → telCat.Level p := (subValF telCat (lowSet k)).levelMap p

theorem sT_forget (G : (frLow k).Level p) : sT k p ((frLowForget k).levelMap p G) = frForget.levelMap p (sF k p G) :=
  rfl

variable {k p}

theorem frLift_mem (F : telCat.Level p) (hF : ∀ i, (F.obj i : ℕ × ℕ).2 ≤ k) (V : FSig)
    (hV : V.1 = (F.obj 0 : ℕ × ℕ).1) (i : Fin (p + 1)) : (frLift F V hV).obj i ∈ frLowSet k := by
  change (a0 F i).1.N ≤ k
  rw [show (a0 F i).1.N = (F.obj i : ℕ × ℕ).2 from congrArg Prod.snd (a0_MN F i)]
  exact hF i

theorem sT_mem (F : (lowCat k).Level p) (i : Fin (p + 1)) : ((sT k p F).obj i : ℕ × ℕ).2 ≤ k :=
  (show lowSet k from F.obj i).2

theorem sF_mem (G : (frLow k).Level p) (i : Fin (p + 1)) :
    ((frForget.levelMap p (sF k p G)).obj i : ℕ × ℕ).2 ≤ k :=
  (show frLowSet k from G.obj i).2

theorem liftStr_congr {A : ContArrowCat.{0}} {s : Set A.Ob} {F F' : A.Level p} (h : F = F') (hF : ∀ i, F.obj i ∈ s)
    (hF' : ∀ i, F'.obj i ∈ s) : liftStr F hF = liftStr F' hF' := by
  subst h; rfl

variable (k p)

/-- The level section of `𝒯fr_{≤k} → 𝒯_{≤k}`. -/
def frLowInv (F : (lowCat k).Level p) : (frLow k).Level p :=
  liftStr (frLift (sT k p F) (cFr ((sT k p F).obj 0 : ℕ × ℕ).1) rfl) (frLift_mem _ (sT_mem F) _ _)

theorem continuous_frLowInv : Continuous (frLowInv k p) := by
  have hs : Continuous (sT k p) := (subValF telCat (lowSet k)).continuous_levelMap p
  refine continuous_liftStr _ (continuous_frLift hs ((continuous_of_discreteTopology
    (f := fun a : ℕ × ℕ => cFr a.1)).comp ((ContArrowCat.continuous_obj (A := telCat) 0).comp hs)) fun _ => rfl) _

/-- The contraction of source frames on `𝒯fr_{≤k}`. -/
def frLowH (q : unitInterval × (frLow k).Level p) : (frLow k).Level p :=
  liftStr (frH p (q.1, sF k p q.2)) (frLift_mem _ (sF_mem q.2) _ _)

theorem continuous_frLowH : Continuous (frLowH k p) := by
  have hs : Continuous (sF k p) := (subValF frCat (frLowSet k)).continuous_levelMap p
  exact continuous_liftStr _ ((continuous_frH p).comp (continuous_fst.prodMk (hs.comp continuous_snd))) _

/-- **Every level of `𝒯fr_{≤k} → 𝒯_{≤k}` is a homotopy equivalence.** -/
def frLowHE : ContinuousMap.HomotopyEquiv ((frLow k).internalNerve.obj (Opposite.op ⦋p⦌))
    ((lowCat k).internalNerve.obj (Opposite.op ⦋p⦌)) where
  toFun := ((frLowForget k).nerveMap.app (Opposite.op ⦋p⦌)).hom
  invFun := ⟨frLowInv k p, continuous_frLowInv k p⟩
  left_inv := ⟨{
    toFun := frLowH k p
    continuous_toFun := continuous_frLowH k p
    map_zero_left := fun _ => liftStr_congr (frLift_congr _ (hS_zero _) _ _) _ _
    map_one_left := fun G => levelMap_subValF_injective p ((levelMap_liftStr _ _).trans
      ((frLift_congr _ (hS_one _) _ rfl).trans (frLift_forget (sF k p G)))) }⟩
  right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun F =>
    levelMap_subValF_injective (A := telCat) (s := lowSet k) p
      ((congrArg (frForget.levelMap p) (levelMap_liftStr (s := frLowSet k) _ (frLift_mem _ (sT_mem F) _ _))).trans
        (forget_frLift _ _ _)))⟩

/-- **`B_sing(𝒯fr_{≤k}) → B_sing(𝒯_{≤k})` is a weak equivalence.** -/
theorem frLowForget_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (frLowForget k).singNerveMap :=
  isWeakEquivalence_singNerveMap_of_level (frLowForget k) (frLowHE k) fun _ => rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
