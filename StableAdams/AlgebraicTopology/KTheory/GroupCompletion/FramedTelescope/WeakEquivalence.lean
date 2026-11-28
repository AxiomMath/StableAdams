module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.LowFiltration
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LowFiltrationEquiv
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Stage
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.InclusionWeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `B_sing 𝒯fr → Sing T` is a weak equivalence

* **`stageLow_weak`**: `B_sing 𝒰 → B_sing(𝒯_{≤k})` is weak: it is a retract of `B(transportF) ≫ B(stageLow)`, which is
  homotopic to the identity (`stabLowHomotopy`), since `stageLow ⋙ transportF = 𝟭`;
* **`frStageLow k : ∐ W_n → B_sing(𝒯fr_{≤k})`**, the framed stages, with **`frStageLow_forget`** and
  **`frStageLow_weak`** (two-out-of-three against `frLowForget_weak`, `leftSig`, `sigmaU`, `stageLow_weak`);
* **`frLowM k : 𝒯fr_{≤k} → idCat M`**: `(n, V) ↦ shift^{k−n} ⟨m, q∞ V⟩`, constant along arrows, lying over the
  stage-`k` inclusion `M → T` (**`stgT_frMS`**); **`frLowMap k : B_sing(𝒯fr_{≤k}) → Sing M`**, with
  **`frStageLow_M`**: `frStageLow k ≫ frLowMap k = rightM`; hence **`frLowMap_weak`**;
* **`frLowNat`**: the map of sequences `(B_sing 𝒯fr_{≤k})_k → telDiag` (shift transitions, **`frLowMap_succ`**);
* **`frTelMap_weak`**: by homotopy invariance of sequential colimits along monomorphisms
  (`isWeakEquivalence_colimMap_nat`), `gLowCoconeIsColimit` and `telCoconeIsColimit`, the colimit map is `frTelMap`.
  So the zigzag `Sing T ← B_sing 𝒯fr → B_sing 𝒯 → B_sing S⁻¹𝒰` consists of weak equivalences
  (**`frZigzag_weak`**).
-/

noncomputable section

open CategoryTheory Limits Topology StableAdams.SectionedFibrationClassification Simplicial StableAdams.ConnectiveComplexKTheory.Graded StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.HomologicalFibre

/-! ### Stage `k` into `𝒯_{≤k}` is weak -/

theorem stageLow_weak (k : ℕ) : SSetW.IsWeakEquivalence (stageLow k).singNerveMap := by
  have hST : (stageLow k).singNerveMap ≫ (transportF k).singNerveMap = 𝟙 _ := by
    rw [← ContArrowFunctor.singNerveMap_comp, stageLow_transportF, ContArrowFunctor.singNerveMap_id]
  have hTS : SSetW.IsWeakEquivalence ((transportF k).singNerveMap ≫ (stageLow k).singNerveMap) := by
    have h := (StableAdams.ArithmeticFractureSquare.SimplicialModel.SSetHomotopy.isWeakEquivalence_iff (stabLowHomotopy k)).1
      (by rw [ContArrowFunctor.singNerveMap_id]; exact SSetW.isWeakEquivalence_id _)
    rwa [ContArrowFunctor.singNerveMap_comp] at h
  have : (SSetW.weakEquivalences.{0}).IsStableUnderRetracts := by
    rw [← KanQuillen.weakEquivalences_eq]; infer_instance
  have R : RetractArrow (stageLow k).singNerveMap ((transportF k).singNerveMap ≫ (stageLow k).singNerveMap) :=
    { i := Arrow.homMk (stageLow k).singNerveMap (𝟙 _) (by
        change (stageLow k).singNerveMap ≫ (transportF k).singNerveMap ≫ (stageLow k).singNerveMap =
          (stageLow k).singNerveMap ≫ 𝟙 _
        rw [← Category.assoc, hST, Category.id_comp, Category.comp_id])
      r := Arrow.homMk (transportF k).singNerveMap (𝟙 _) (Category.comp_id _).symm
      retract := by
        apply Arrow.hom_ext
        · exact hST
        · exact Category.id_comp _ }
  exact (SSetW.weakEquivalences.{0}).of_retract R hTS

/-! ### The framed stages into `𝒯fr_{≤k}` -/

theorem frStage_low (k n : ℕ) (V : (frameAction n).actionCat.Ob) : (frStage k n).obMap V ∈ frLowSet k :=
  le_of_eq (Nat.zero_add k)

/-- The framed stage into `𝒯fr_{≤k}`. -/
def frStageL (k n : ℕ) : ContArrowFunctor (frameAction n).actionCat (frLow k) := fullLift (frStage k n) (frStage_low k n)

/-- **The framed stages into `𝒯fr_{≤k}`, summed over the rank.** -/
def frStageLow (k : ℕ) : WSig ⟶ (frLow k).singNerve where
  app K := TypeCat.ofHom fun p => (frStageL k p.1).singNerveMap.app K p.2
  naturality K L θ := by
    ext ⟨n, x⟩
    exact (NatTrans.naturality_apply (frStageL k n).singNerveMap θ x).symm

theorem frStageL_forget (k n : ℕ) :
    (frStageL k n).comp (frLowForget k) = ((StableAdams.ConnectiveComplexKTheory.actionProj (frameAction n)).comp (barInc n)).comp (stageLow k) :=
  ContArrowFunctor.ext' rfl rfl

theorem frStageLow_forget (k : ℕ) :
    frStageLow k ≫ (frLowForget k).singNerveMap = leftSig ≫ sigmaU ≫ (stageLow k).singNerveMap := by
  ext K ⟨n, x⟩
  have h := congrArg (fun Φ => (ContArrowFunctor.singNerveMap Φ).app K x) (frStageL_forget k n)
  simp only [ContArrowFunctor.singNerveMap_comp, NatTrans.comp_app] at h
  exact h

theorem frStageLow_weak (k : ℕ) : SSetW.IsWeakEquivalence (frStageLow k) := by
  refine SSetW.IsWeakEquivalence.of_comp_left (frLowForget_weak k) ?_
  rw [frStageLow_forget]
  exact levelOneZigzag.2.1.comp ((SSetW.isWeakEquivalence_of_isIso sigmaU).comp (stageLow_weak k))

/-! ### `𝒯fr_{≤k}` over `M` -/

/-- The point of `M` of a framed object, at stage `k`. -/
def frMS (k : ℕ) (y : FrOb) : MSig := shiftT^[k - y.1] ⟨y.2.1, qInf y.2.2⟩

theorem continuous_frMS (k : ℕ) : Continuous (frMS k) :=
  continuous_prod_of_discrete_left.2 fun n => (shItC (k - n)).continuous.comp
    (continuous_sigma fun _ => (continuous_sigmaMk (σ := fun i => Ginf i)).comp continuous_qInf)

theorem stgT_frMS {k : ℕ} (y : FrOb) (h : y.1 ≤ k) : stgT k (frMS k y) = telPt y := stgT_shIt' h _

/-- The underlying framed object of an object of `𝒯fr_{≤k}`. -/
abbrev lowVal (k : ℕ) (x : (frLow k).Ob) : FrOb := (show frLowSet k from x).1

/-- The underlying framed arrow of an arrow of `𝒯fr_{≤k}`. -/
abbrev lowArr (k : ℕ) (p : (frLow k).Mor) : PushDom := (show subMor frCat (frLowSet k) from p).1

theorem continuous_lowVal (k : ℕ) : Continuous (lowVal k) :=
  (continuous_kspace_val (Y := FrOb)).comp (continuous_subtype_val.comp (continuous_kspace_val (Y := frLowSet k)))

/-- The underlying arrow of `𝒯fr`. -/
abbrev lowArrM (k : ℕ) (p : (frLow k).Mor) : frCat.Mor := (show subMor frCat (frLowSet k) from p).1

theorem continuous_lowArrM (k : ℕ) : Continuous (lowArrM k) :=
  continuous_subtype_val.comp (continuous_kspace_val (Y := subMor frCat (frLowSet k)))

theorem frMS_src_tgt {k : ℕ} (a : PushDom) (h1 : (frSrc a).1 ≤ k) (h2 : (frTgt a).1 ≤ k) :
    frMS k (frSrc a) = frMS k (frTgt a) :=
  stgT_injective k ((stgT_frMS _ h1).trans ((telPt_src_tgt a).symm.trans (stgT_frMS _ h2).symm))

/-- **`𝒯fr_{≤k} → idCat M`.** -/
def frLowM (k : ℕ) : ContArrowFunctor (frLow k) (idCat MSig) where
  obMap x := frMS k (lowVal k x)
  morMap p := frMS k (frSrc (lowArr k p))
  continuous_obMap := (continuous_frMS k).comp (continuous_lowVal k)
  continuous_morMap := (continuous_frMS k).comp ((continuous_kspace_val (Y := FrOb)).comp
    (frCat.continuous_src.comp (continuous_lowArrM k)))
  src_morMap _ := rfl
  tgt_morMap p := frMS_src_tgt (lowArr k p) (show subMor frCat (frLowSet k) from p).2.1
    (show subMor frCat (frLowSet k) from p).2.2
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- **`B_sing(𝒯fr_{≤k}) → Sing M`.** -/
def frLowMap (k : ℕ) : (frLow k).singNerve ⟶ TopCat.toSSet.obj (TopCat.of MSig) :=
  (frLowM k).singNerveMap ≫ (idSingIso (Y := MSig)).hom

theorem frMS_stage (k n : ℕ) (V : Finf n) : frMS k ((0 + k, ⟨n, V⟩) : FrOb) = ⟨n, qInf V⟩ :=
  stgT_injective k ((stgT_frMS _ (le_of_eq (Nat.zero_add k))).trans (by
    change stgT (0 + k) _ = _
    rw [Nat.zero_add]))

theorem frStageL_M (k n : ℕ) :
    (frStageL k n).comp (frLowM k) = (qFunctor n).comp (idMap (ContinuousMap.sigmaMk (X := fun i => Ginf i) n)) :=
  ContArrowFunctor.ext' (funext fun V => frMS_stage k n V)
    (funext fun p => frMS_stage k n (show Finf n × UG (Fin n) from p).1)

theorem frStageLow_M (k : ℕ) : frStageLow k ≫ frLowMap k = rightM := by
  ext K ⟨n, x⟩
  have h := congrArg (fun Φ => (ContArrowFunctor.singNerveMap Φ ≫ (idSingIso (Y := MSig)).hom).app K x)
    (frStageL_M k n)
  simp only [ContArrowFunctor.singNerveMap_comp, Category.assoc, idSingIso_natural] at h
  refine h.trans ?_
  apply (TopCat.toSSetObjEquiv (TopCat.of MSig) K).injective
  exact ContinuousMap.ext fun _ => rfl

theorem rightM_weak : SSetW.IsWeakEquivalence rightM :=
  levelOneZigzag.2.2.1.comp (SSetW.isWeakEquivalence_of_isIso _)

theorem frLowMap_weak (k : ℕ) : SSetW.IsWeakEquivalence (frLowMap k) := by
  refine SSetW.IsWeakEquivalence.of_comp_right (frStageLow_weak k) ?_
  rw [frStageLow_M]
  exact rightM_weak

/-! ### The map of sequences -/

theorem frMS_succ (k : ℕ) (y : FrOb) (h : y.1 ≤ k) : frMS (k + 1) y = shiftT (frMS k y) :=
  stgT_injective (k + 1) ((stgT_frMS y (by omega)).trans ((stgT_frMS y h).symm.trans (stgT_shiftT k _).symm))

theorem frLowInc_M (k : ℕ) : (gLowIncF frCat frIdx k).comp (frLowM (k + 1)) = (frLowM k).comp (idMap (shItC 1)) :=
  ContArrowFunctor.ext' (funext fun x => frMS_succ k _ (show frLowSet k from x).2)
    (funext fun p => frMS_succ k _ (show subMor frCat (frLowSet k) from p).2.1)

theorem frLowMap_succ (k : ℕ) : (gLowIncF frCat frIdx k).singNerveMap ≫ frLowMap (k + 1) =
    frLowMap k ≫ TopCat.toSSet.map (TopCat.ofHom (shItC 1)) := by
  unfold frLowMap
  rw [← Category.assoc, ← ContArrowFunctor.singNerveMap_comp, frLowInc_M, ContArrowFunctor.singNerveMap_comp,
    Category.assoc, idSingIso_natural, Category.assoc]

/-- **The map of sequences `B_sing(𝒯fr_{≤•}) → Sing M` (shift transitions).** -/
def frLowNat : gLowDiag frCat frIdx ⟶ telDiag :=
  NatTrans.ofSequence (fun k => frLowMap k) fun k => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    change _ = frLowMap k ≫ TopCat.toSSet.map (TopCat.ofHom (shItC (k + 1 - k)))
    rw [Nat.add_sub_cancel_left]
    exact frLowMap_succ k

theorem mono_frLowInc (k : ℕ) : Mono ((gLowDiag frCat frIdx).map (homOfLE (Nat.le_succ k))) := by
  rw [Functor.ofSequence_map_homOfLE_succ]
  have hm : ∀ j, Mono (subValF frCat (frLowSet j)).singNerveMap := fun j =>
    ⟨fun a c h => by
      ext Δ x
      exact singNerveMap_subValF_injective Δ (congrArg (fun φ => φ.app Δ x) h)⟩
  have : Mono ((gLowIncF frCat frIdx k).singNerveMap ≫ (subValF frCat (frLowSet (k + 1))).singNerveMap) := by
    rw [gLowIncF_sing]; exact hm k
  exact @mono_of_mono _ _ _ _ _ _ (subValF frCat (frLowSet (k + 1))).singNerveMap this

theorem shiftT_injective : Function.Injective shiftT := fun p q h =>
  stgT_injective 0 ((stgT_shiftT 0 p).symm.trans ((congrArg (stgT 1) h).trans (stgT_shiftT 0 q)))

theorem mono_toSSet_of_injective {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (hf : Function.Injective f) : Mono (TopCat.toSSet.map (TopCat.ofHom f)) :=
  ⟨fun a c h => by
    ext K x
    apply ((TopCat.of A).toSSetObjEquiv K).injective
    refine ContinuousMap.ext fun t => hf ?_
    have := congrArg (fun φ => (TopCat.of B).toSSetObjEquiv K (φ.app K x)) h
    exact congrArg (fun g : C(_, B) => g t) this⟩

theorem mono_telDiag (k : ℕ) : Mono (telDiag.map (homOfLE (Nat.le_succ k))) :=
  mono_toSSet_of_injective (shItC (k + 1 - k)) (shiftT_injective.iterate _)

/-! ### The colimit -/

theorem frLowM_tel (k : ℕ) : (frLowM k).comp (idMap (stgTCs k)) = (subValF frCat (frLowSet k)).comp telFun :=
  ContArrowFunctor.ext' (funext fun x => stgT_frMS _ (show frLowSet k from x).2)
    (funext fun p => stgT_frMS _ (show subMor frCat (frLowSet k) from p).2.1)

theorem frLowMap_tel (k : ℕ) : frLowMap k ≫ TopCat.toSSet.map (TopCat.ofHom (stgTCs k)) =
    (subValF frCat (frLowSet k)).singNerveMap ≫ frTelMap := by
  unfold frLowMap frTelMap
  rw [Category.assoc, ← idSingIso_natural, ← Category.assoc, ← ContArrowFunctor.singNerveMap_comp, frLowM_tel,
    ContArrowFunctor.singNerveMap_comp, Category.assoc]

/-- **`B_sing 𝒯fr → Sing T` is a weak equivalence.** -/
theorem frTelMap_weak : SSetW.IsWeakEquivalence frTelMap := by
  have hF := gLowCoconeIsColimit (A := frCat) (idx := frIdx) continuous_frIdx
  have hc := SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_nat mono_frLowInc mono_telDiag frLowNat frLowMap_weak
  let eF : colimit (gLowDiag frCat frIdx) ≅ frCat.singNerve :=
    (colimit.isColimit (gLowDiag frCat frIdx)).coconePointUniqueUpToIso hF
  let eG : colimit telDiag ≅ TopCat.toSSet.obj (TopCat.of Tel) :=
    (colimit.isColimit telDiag).coconePointUniqueUpToIso telCoconeIsColimit
  have hFk : ∀ k, colimit.ι (gLowDiag frCat frIdx) k ≫ eF.hom = (subValF frCat (frLowSet k)).singNerveMap :=
    fun k => IsColimit.comp_coconePointUniqueUpToIso_hom _ _ k
  have hGk : ∀ k, colimit.ι telDiag k ≫ eG.hom = TopCat.toSSet.map (TopCat.ofHom (stgTCs k)) :=
    fun k => IsColimit.comp_coconePointUniqueUpToIso_hom _ _ k
  have e1 : eF.hom ≫ frTelMap = colimMap frLowNat ≫ eG.hom := colimit.hom_ext fun k => by
    rw [← Category.assoc, hFk, ι_colimMap_assoc, hGk]
    exact (frLowMap_tel k).symm
  have h2 : SSetW.IsWeakEquivalence (colimMap frLowNat ≫ eG.hom) :=
    hc.comp (@SSetW.isWeakEquivalence_of_isIso _ _ eG.hom (Iso.isIso_hom eG))
  rw [← e1] at h2
  exact SSetW.IsWeakEquivalence.of_comp_right (@SSetW.isWeakEquivalence_of_isIso _ _ eF.hom (Iso.isIso_hom eF)) h2

/-- **The zigzag `Sing T ← B_sing 𝒯fr → B_sing S⁻¹𝒰` consists of weak equivalences.** -/
theorem frZigzag_weak : SSetW.IsWeakEquivalence frTelMap ∧
    SSetW.IsWeakEquivalence (frForget.comp telValF).singNerveMap := by
  refine ⟨frTelMap_weak, ?_⟩
  rw [ContArrowFunctor.singNerveMap_comp]
  exact frForget_weak.comp telValF_weak

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
