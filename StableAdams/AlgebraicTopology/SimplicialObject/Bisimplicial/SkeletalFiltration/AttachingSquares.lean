module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.BoundaryAttachingSquare
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.LatchingMapSharp
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanGluing
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SequentialUnion
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.FiniteDirectCocone
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanBaseComparison
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The attaching squares of the skeletal step

For `N = n + 1`, with
`B_N = p_N × ∂Δ[N]`, `D_N = L_N p × Δ[N]`, `I_N = L_N p × ∂Δ[N]`:

* `dl_hc`: the degeneracy square `D_N → F_n p` (proper-cut cube times `Δ[N]`; each cut leg is the
  affine simplex map `Δ[N] → Δ[k]` followed by the degree-`k` chart, a strict pullback pasted with
  a chart square; fixed-base comparison over `F_n p`);
* `Pp_sharp`: `P_N p` is sharp (sharp mono-span gluing on the latching pushout);
* `attach_hc`: the first attaching square `P_N p → F_n p` (span base comparison);
* `incl_hc`: the second attaching square `P_N p → p_N × Δ[N]` (span base comparison over the
  sharp map `p_N × 1`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MorphismProperty
  HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
  StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelFilt StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelPush
  StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

attribute [local instance] KanQuillen.modelCategory

variable {E Y : BisSet.{u}} (p : E ⟶ Y)

/-! ### The degeneracy leg `L_N E × Δ[N] ⟶ F_n E` -/

variable (E) in
/-- The degeneracy leg of the attaching map. -/
noncomputable def dl (n : ℕ) : outerLatch E (n + 1) ⊗ Δ[n + 1] ⟶ skelF E n :=
  (SSet.Subcomplex.toRange (outerLatchMap E (n + 1)) ▷ Δ[n + 1] ≫
    SSet.Subcomplex.unionProd.ι₂ (latchSub E (n + 1)) ∂Δ[n + 1]) ≫ attach E n

variable (E) in
lemma dl_ιF (n : ℕ) :
    dl E n ≫ ιF E n = (outerLatchMap E (n + 1) ▷ Δ[n + 1]) ≫ comp E ⦋n + 1⦌ := by
  unfold dl
  rw [Category.assoc, attach_ιF]
  simp only [Category.assoc]
  erw [SSet.Subcomplex.unionProd.ι₂_ι_assoc, ← comp_whiskerRight_assoc]

lemma dl_Fp (n : ℕ) :
    dl E n ≫ Fp p n = (latchFMap reedyOp p (op ⦋n + 1⦌) ▷ Δ[n + 1]) ≫ dl Y n := by
  unfold dl
  rw [Category.assoc, attach_Fp, ← Category.assoc, ι₂_Pp, Category.assoc]

/-! ### The proper-cut diagram times `Δ[N]` -/

section Cut

variable (N : ℕ)

variable (E) in
/-- `T ↦ E_{|T|} × Δ[N]`. -/
noncomputable def cubeD : PL.{u} (PS N) ⥤ SSet.{u} := cubeU N E ⋙ tensorRight Δ[N]

variable (E) in
theorem mono_latchMap_cubeD (x : PL.{u} (PS N)) :
    Mono (latchMap (SimplicialModelFunctionComplex.directReedy (cdeg N) (cdeg_lt N)) (cubeD E N) x) :=
  mono_latchMap_of_final _ _ _ x (belowFunOf x (belowIso N x))
    (mono_cubeLatchMap_tensor N E x.down.1 Δ[N])

variable (E) in
noncomputable def cubeDCocone : Cocone (cubeD E N) :=
  (tensorRight Δ[N]).mapCocone (cubeUCocone N E)

variable (E) in
noncomputable def cubeDIsColimit : IsColimit (cubeDCocone E N) :=
  isColimitOfPreserves _ (cubeUIsColimit N E)

noncomputable def cubeDMap : cubeD E N ⟶ cubeD Y N :=
  Functor.whiskerRight (cubeUMap N p) (tensorRight Δ[N])

lemma cubeDCocone_nat (x : PL.{u} (PS N)) :
    (cubeDCocone E N).ι.app x ≫ (latchFMap reedyOp p (op ⦋N⦌) ▷ Δ[N]) =
      (cubeDMap p N).app x ≫ (cubeDCocone Y N).ι.app x := by
  exact (comp_whiskerRight _ _ _).symm.trans
    ((congrArg (· ▷ Δ[N]) (cubeUCocone_ι_latchFMap N p x)).trans (comp_whiskerRight _ _ _))

end Cut

section CutLeg

variable (E) in
/-- The cube leg `E_{|T|} ⟶ L_N E`. -/
noncomputable def cubeLeg (N : ℕ) (T : PL.{u} (PS N)) : E.obj (op ⦋T.down.1.card⦌) ⟶ outerLatch E N :=
  (cubeUCocone N E).ι.app T

variable (E) in
lemma cubeLeg_latchMap (N : ℕ) (T : PL.{u} (PS N)) :
    cubeLeg E N T ≫ outerLatchMap E N = E.map (sig T.down.1).op :=
  cubeUCocone_ι_latchMap N E T

lemma cubeLeg_latchFMap (N : ℕ) (T : PL.{u} (PS N)) :
    cubeLeg E N T ≫ latchFMap reedyOp p (op ⦋N⦌) = p.app (op ⦋T.down.1.card⦌) ≫ cubeLeg Y N T :=
  cubeUCocone_ι_latchFMap N p T

variable {n : ℕ} (T : PL.{u} (PS (n + 1)))

variable (E) in
/-- The cut leg `E_{|T|} × Δ[N] ⟶ F_n E`. -/
noncomputable def cutLeg : E.obj (op ⦋T.down.1.card⦌) ⊗ Δ[n + 1] ⟶ skelF E n :=
  (cubeLeg E (n + 1) T ▷ Δ[n + 1]) ≫ dl E n

lemma card_le (T : PL.{u} (PS (n + 1))) : T.down.1.card ≤ n := by
  have := card_lt (n + 1) T.down
  omega

variable (E) in
lemma cutLeg_eq : cutLeg E T = (E.obj (op ⦋T.down.1.card⦌) ◁ SSet.stdSimplex.map (sig T.down.1)) ≫
    chart E n _ (card_le T) := by
  rw [← cancel_mono (ιF E n), Category.assoc, chart_ιF]
  unfold cutLeg
  rw [Category.assoc, dl_ιF, ← comp_whiskerRight_assoc, cubeLeg_latchMap]
  have hw := comp_cowedge E (sig T.down.1)
  exact hw

lemma cutLeg_nat : (p.app (op ⦋T.down.1.card⦌) ▷ Δ[n + 1]) ≫ cutLeg Y T = cutLeg E T ≫ Fp p n := by
  unfold cutLeg
  rw [Category.assoc, dl_Fp, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    cubeLeg_latchFMap]

lemma cutLeg_hc (hp : ∀ q, IsSharp (p.app q)) (hch : ChartHC p n) :
    IsHomotopyCartesian sSetFact (cutLeg Y T) (Fp p n) (p.app (op ⦋T.down.1.card⦌) ▷ Δ[n + 1])
      (cutLeg E T) (cutLeg_nat p T) := by
  have h1 : IsHomotopyCartesian sSetFact
      (Y.obj (op ⦋T.down.1.card⦌) ◁ SSet.stdSimplex.map (sig T.down.1))
      (p.app (op ⦋T.down.1.card⦌) ▷ Δ[T.down.1.card]) (p.app (op ⦋T.down.1.card⦌) ▷ Δ[n + 1])
      (E.obj (op ⦋T.down.1.card⦌) ◁ SSet.stdSimplex.map (sig T.down.1))
      (whisker_exchange _ _).symm :=
    isHomotopyCartesian_of_isPullback_of_isSharp (isPullback_whiskerLeft_sq _ _)
      (IsSharp.whiskerRight (hp _) _)
  have h2 := hch _ (card_le T)
  have h12 := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _ h1 h2
  exact HammockTwoSidedGrothendieck.Seq.hc_congr (cutLeg_eq Y T).symm (cutLeg_eq E T).symm h12

end CutLeg

/-- **The degeneracy square `D_N → F_n p` is homotopy cartesian.** -/
theorem dl_hc {n : ℕ} (hp : ∀ q, IsSharp (p.app q)) (hFp : IsSharp (Fp p n))
    (hch : ChartHC p n) :
    IsHomotopyCartesian sSetFact (dl Y n) (Fp p n) (latchFMap reedyOp p (op ⦋n + 1⦌) ▷ Δ[n + 1])
      (dl E n) (dl_Fp p n).symm :=
  baseCmp (cdeg (n + 1)) (cdeg_lt (n + 1)) (cubeDMap p (n + 1))
    (mono_latchMap_cubeD E (n + 1)) (mono_latchMap_cubeD Y (n + 1)) (cubeDIsColimit E (n + 1))
    (cubeDIsColimit Y (n + 1)) _ (cubeDCocone_nat p (n + 1)) (Fp p n) hFp
    ((cubeDCocone E (n + 1)).ι ≫ (Functor.const _).map (dl E n))
    ((cubeDCocone Y (n + 1)).ι ≫ (Functor.const _).map (dl Y n))
    (fun T => cutLeg_nat p T) (fun T => cutLeg_hc p T hp hch) _ _ (fun _ => rfl) (fun _ => rfl) _

/-! ### The latching pushout pieces -/

section Pieces

variable {N : ℕ}

/-- The latching square `L_N p → p_N`, as an assumption. -/
def LatchHC (N : ℕ) : Prop :=
  IsHomotopyCartesian sSetFact (outerLatchMap Y N) (p.app (op ⦋N⦌))
    (latchFMap reedyOp p (op ⦋N⦌)) (outerLatchMap E N) (latchMap_comm reedyOp p (op ⦋N⦌)).symm

lemma latch_w_bd (N : ℕ) :
    (latchFMap reedyOp p (op ⦋N⦌) ▷ (∂Δ[N] : SSet.{u})) ≫ (outerLatchMap Y N ▷ _) =
      (outerLatchMap E N ▷ _) ≫ (p.app (op ⦋N⦌) ▷ _) := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, latchMap_comm]

/-- **`P_N p` is sharp.** -/
theorem Pp_sharp (hp : ∀ q, IsSharp (p.app q)) (hL : IsSharp (latchFMap reedyOp p (op ⦋N⦌)))
    (hLc : LatchHC p N) : IsSharp (Pp p N) := by
  have : Mono (outerLatch E N ◁ (∂Δ[N]).ι) := mono_whiskerLeft_sset _ _
  have : Mono (outerLatch Y N ◁ (∂Δ[N]).ι) := mono_whiskerLeft_sset _ _
  exact (HammockTwoSidedGrothendieck.simplicial_sharp_mono_span_gluing (latchPushout E N) (latchPushout Y N)
    (ι₁_Pp p N) (ι₂_Pp p N) (latch_w_bd p N) (whisker_exchange _ _).symm
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_whiskerRight _ _ _ _ _ hLc _)
    (isHomotopyCartesian_of_isPullback_of_isSharp (isPullback_whiskerLeft_sq _ _)
      (IsSharp.whiskerRight hL _))
    (IsSharp.whiskerRight hL _) (IsSharp.whiskerRight (hp _) _) (IsSharp.whiskerRight hL _)).1

/-- **The first attaching square `P_N p → F_n p`.** -/
theorem attach_hc {n : ℕ} (hp : ∀ q, IsSharp (p.app q))
    (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) (hFp : IsSharp (Fp p n))
    (hch : ChartHC p n) (hLc : LatchHC p (n + 1)) :
    IsHomotopyCartesian sSetFact (attach Y n) (Fp p n) (Pp p (n + 1)) (attach E n)
      (attach_Fp p n).symm := by
  have : Mono (outerLatch E (n + 1) ◁ (∂Δ[n + 1]).ι) := mono_whiskerLeft_sset _ _
  have : Mono (outerLatch Y (n + 1) ◁ (∂Δ[n + 1]).ι) := mono_whiskerLeft_sset _ _
  have hB := bd_hc p hp hsq hFp hch
  have hI := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_whiskerRight _ _ _ _ _ hLc (∂Δ[n + 1] : SSet.{u})) hB
  exact spanBase (latchPushout E (n + 1)) (latchPushout Y (n + 1)) (ι₁_Pp p (n + 1))
    (ι₂_Pp p (n + 1)) (latch_w_bd p (n + 1)) (whisker_exchange _ _).symm (Fp p n) hFp
    (attach E n) (attach Y n) (attach_Fp p n).symm hI hB (dl_hc p hp hFp hch)

/-- **The second attaching square `P_N p → p_N × Δ[N]`.** -/
theorem incl_hc (hp : ∀ q, IsSharp (p.app q)) (hLc : LatchHC p N) :
    IsHomotopyCartesian sSetFact (P Y N).ι (p.app (op ⦋N⦌) ▷ Δ[N]) (Pp p N) (P E N).ι
      (Pp_ι p N) := by
  have : Mono (outerLatch E N ◁ (∂Δ[N]).ι) := mono_whiskerLeft_sset _ _
  have : Mono (outerLatch Y N ◁ (∂Δ[N]).ι) := mono_whiskerLeft_sset _ _
  have hs : IsSharp (p.app (op ⦋N⦌) ▷ Δ[N]) := IsSharp.whiskerRight (hp _) _
  have hB : IsHomotopyCartesian sSetFact (Y.obj (op ⦋N⦌) ◁ (∂Δ[N]).ι) (p.app (op ⦋N⦌) ▷ Δ[N])
      (p.app (op ⦋N⦌) ▷ _) (E.obj (op ⦋N⦌) ◁ (∂Δ[N]).ι) (whisker_exchange _ _).symm :=
    isHomotopyCartesian_of_isPullback_of_isSharp (isPullback_whiskerLeft_sq _ _) hs
  have hI := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_whiskerRight _ _ _ _ _ hLc (∂Δ[N] : SSet.{u})) hB
  have hD := PointedSimplicialSetModel.sSet_isHomotopyCartesian_whiskerRight _ _ _ _ _ hLc Δ[N]
  refine spanBase (latchPushout E N) (latchPushout Y N) (ι₁_Pp p N) (ι₂_Pp p N) (latch_w_bd p N)
    (whisker_exchange _ _).symm (p.app (op ⦋N⦌) ▷ Δ[N]) hs (P E N).ι (P Y N).ι (Pp_ι p N)
    hI hB ?_
  refine HammockTwoSidedGrothendieck.Seq.hc_congr ?_ ?_ hD
  · erw [Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight]
    rfl
  · erw [Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight]
    rfl

end Pieces

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement
