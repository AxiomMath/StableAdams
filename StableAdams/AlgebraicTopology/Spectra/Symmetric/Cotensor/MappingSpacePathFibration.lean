module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.MapIntoOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.PathFibration
import Mathlib.CategoryTheory.Adjunction.ParametrizedLimits
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.CircleFiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The based path fibration of mapping spaces and `π₀ Map(P, [F₀S¹, Y])`

* `δ0_anodyne`, `δ0_weak`: the based point `δ⁰ : Δ[0] ⟶ Δ[1]` is anodyne (the horn `Λ[1,1]` factors
  through it, `horn11_ι_eq`), hence weak;
* `isPullback_cot_circle`: `[F₀S¹, Y]` is the pullback of `[F₀Δ[1], Y] ⟶ [F₀∂Δ[1], Y] ⟵ [F₀*, Y]`
  (`cotAdj₂` applied to `circlePushout`), and `isPullback_map_cot_circle` its image under
  `Map(P, -)`;
* `fibration_map_cot`: `Map(P, [F₀Δ[1], Y]) ⟶ Map(P, [F₀∂Δ[1], Y])` is a Kan fibration;
  `rlp_I_map_cot_interval`: `Map(P, [F₀Δ[1], Y])` is contractible (injective SM7);
* **`subsingleton_π₀_map_cotCircle`**: if `π₁(Map(P, [F₀∂Δ[1], Y]), *)` is trivial, then
  `π₀ Map(P, [F₀S¹, Y])` is trivial (connecting map of the based path fibration,
  `connecting_bijective`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath

noncomputable section

/-! ### `δ⁰ : Δ[0] ⟶ Δ[1]` is anodyne -/

lemma horn11_ι_eq : (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).ι =
    stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
  ext n ⟨s, hs⟩
  induction n using Opposite.rec with | op n => ?_
  apply stdSimplex.objEquiv.injective
  ext k
  exact (congrArg Fin.val ((mem_horn₁₁ s).1 hs k)).trans rfl

lemma δ0_anodyne : anodyneExtensions (stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  rw [anodyneExtensions_eq_llp_rlp]
  intro E B p hp
  refine ⟨fun {e b} sq => ?_⟩
  have hJm : SSet.modelCategoryQuillen.J (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).ι := by
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]; exact ⟨0, ⟨1⟩⟩
  have := hp _ hJm
  have sq' : CommSq (stdSimplex.isTerminalObj₀.from _ ≫ e) (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).ι
      p b := ⟨by rw [horn11_ι_eq, Category.assoc, Category.assoc, sq.w]⟩
  refine ⟨⟨{ l := sq'.lift, fac_left := ?_, fac_right := sq'.fac_right }⟩⟩
  rw [← horn.ι_ι (n := 0) 1 0 (by decide), Category.assoc, sq'.fac_left, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (horn.ι (n := 0) 1 0 (by decide) ≫ _) (𝟙 _), Category.id_comp]

lemma δ0_weak : SSetW.IsWeakEquivalence (stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :=
  anodyneExtensions_le_weakEquivalences _ δ0_anodyne

/-! ### The based circle as a pullback of cotensors -/

/-- `K ↦ F₀K ⊗ W` is `F₀ ⋙ tensorRight W`. -/
def tkcIso (W : SymmetricSpectrum) : freeSpectrum 0 ⋙ tensorRight W ≅ TKc.flip.obj W :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp)

theorem tkc_pres (W : SymmetricSpectrum) :
    PreservesColimitsOfShape WalkingCospanᵒᵖ (TKc.flip.obj W) := by
  have : PreservesColimitsOfSize.{0, 0} (freeSpectrum 0) :=
    (freeSpectrumAdj 0).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft W) :=
    (ihom.adjunction W).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0} (tensorRight W) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight W)
  exact preservesColimitsOfShape_of_natIso (tkcIso W)

theorem cot_pres (Y : SymmetricSpectrum) : PreservesLimitsOfShape WalkingCospan (Gc.flip.obj Y) :=
  haveI := tkc_pres
  cotAdj₂.preservesLimitsOfShape_flip_obj WalkingCospan Y

/-- Restriction of cotensors. -/
abbrev cot (Y : SymmetricSpectrum) {K L : PointedSSet.{0}} (f : K ⟶ L) :=
  (Gc.map f.op).app Y

theorem isPullback_cot_circle (Y : SymmetricSpectrum) :
    IsPullback (cot Y ptc) (cot Y PointedSSet.circleQuotient) (cot Y bdc) (cot Y bdι) := by
  have := cot_pres Y
  exact circlePushout.op.map (Gc.flip.obj Y)

/-- `Map(P, -)` of the circle pullback. -/
theorem isPullback_map_cot_circle (P Y : SymmetricSpectrum) :
    IsPullback ((MapG.obj (op P)).map (cot Y ptc)).right
      ((MapG.obj (op P)).map (cot Y PointedSSet.circleQuotient)).right
      ((MapG.obj (op P)).map (cot Y bdc)).right ((MapG.obj (op P)).map (cot Y bdι)).right := by
  have := (mapAdj₂.adj P).rightAdjoint_preservesLimits
  have := plusAdj.rightAdjoint_preservesLimits.{0, 0}
  exact ((isPullback_cot_circle Y).map (MapG.obj (op P))).map (Under.forget _)

/-! ### Fibration and contractible total space -/

theorem fibration_map_cot (P : SymmetricSpectrum) {Y : SymmetricSpectrum} (hY : IsInjectiveFibrant Y) :
    Fibration ((MapG.obj (op P)).map (cot Y bdι)).right := by
  letI := injLevelModel
  have : Cofibration (initial.to P) := (HomotopicalAlgebra.cofibration_iff _).2 (levelMono_initial P)
  have : Mono bdι.right := inferInstanceAs (Mono (SSet.boundary 1).ι)
  have : Fibration (cot Y bdι) := (HomotopicalAlgebra.fibration_iff _).2 (injFib_cotMap bdι this hY)
  have h := (mapU_sm7 (initial.to P) (cot Y bdι)
    (Functor.PullbackObjObj.ofIsInitial MapU (initial.to P) (cot Y bdι) initialIsInitial)).1
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 h

/-- `Map(P, [F₀*, Y])` is terminal. -/
def map_cotPt_terminal (P Y : SymmetricSpectrum) :
    IsTerminal ((MapG.obj (op P)).obj ((Gc.obj (op ptS)).obj Y)).right :=
  IsTerminal.isTerminalObj (MapU.obj (op P)) _ (cot_initial_terminal Under.mkIdInitial Y)

theorem rlp_I_map_cot_interval (P : SymmetricSpectrum) {Y : SymmetricSpectrum}
    (hY : IsInjectiveFibrant Y) :
    I.rlp (stdSimplex.isTerminalObj₀.from
      ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.interval)).obj Y)).right) := by
  letI := injLevelModel
  have hT := cot_initial_terminal Under.mkIdInitial Y
  have hr := levelMono_rlp_cotMap (ptTo PointedSSet.interval)
    (initial_to_right_mono _) δ0_weak hY
  have hq : levelMono.rlp (terminal.from ((Gc.obj (op PointedSSet.interval)).obj Y)) := by
    have e : terminal.from ((Gc.obj (op PointedSSet.interval)).obj Y) =
        cot Y (ptTo PointedSSet.interval) ≫ terminal.from _ := (terminal.comp_from _).symm
    rw [e]
    have := isIso_of_isTerminal hT terminalIsTerminal (terminal.from ((Gc.obj (op ptS)).obj Y))
    exact MorphismProperty.comp_mem (W := levelMono.rlp) _ _ hr (MorphismProperty.rlp_of_isIso _ _)
  have : Fibration (terminal.from ((Gc.obj (op PointedSSet.interval)).obj Y)) :=
    (HomotopicalAlgebra.fibration_iff _).2 (levelMono_rlp_le_injFib _ hq)
  have : WeakEquivalence (terminal.from ((Gc.obj (op PointedSSet.interval)).obj Y)) :=
    (HomotopicalAlgebra.weakEquivalence_iff _).2 (levelMono_rlp_le_levelW _ hq)
  have := inj_isCofibrant P
  have h := StableAdams.SectionedFibrationClassification.MapInv.rlpI_map_of_trivialFibration (Map := MapU) mapU_sm7 P
    (terminal.from ((Gc.obj (op PointedSSet.interval)).obj Y))
  have hT' : IsTerminal ((MapU.obj (op P)).obj (⊤_ SymmetricSpectrum)) :=
    IsTerminal.isTerminalObj (MapU.obj (op P)) _ terminalIsTerminal
  have e : stdSimplex.isTerminalObj₀.from
      ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.interval)).obj Y)).right =
      (MapU.obj (op P)).map (terminal.from ((Gc.obj (op PointedSSet.interval)).obj Y)) ≫
        stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  have := isIso_of_isTerminal hT' stdSimplex.isTerminalObj₀
    (stdSimplex.isTerminalObj₀.from ((MapU.obj (op P)).obj (⊤_ SymmetricSpectrum)))
  exact MorphismProperty.comp_mem (W := SSet.modelCategoryQuillen.I.rlp) _ _ h
    (MorphismProperty.rlp_of_isIso _ _)

/-! ### `π₀` of `Map(P, [F₀S¹, Y])` -/

/-- **Degree-zero delooping.** If `π₁(Map(P, [F₀∂Δ[1], Y]), *)` is trivial, then
`π₀ Map(P, [F₀S¹, Y])` is trivial. -/
theorem subsingleton_π₀_map_cotCircle (P : SymmetricSpectrum) {Y : SymmetricSpectrum}
    (hY : IsInjectiveFibrant Y)
    [KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj Y)).right]
    (h1 : ∀ x : KanCx.π ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj Y)).right 1 (CofRed.bp _), x = 1) :
    Subsingleton ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.circle)).obj Y)).right.π₀ := by
  have hpb := isPullback_map_cot_circle P Y
  have hT := map_cotPt_terminal P Y
  have := fibration_map_cot P hY
  have hcI := rlp_I_map_cot_interval P hY
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.interval)).obj Y)).right :=
    Milnor.kanComplex_of_rlp_I hcI
  let g := ((MapG.obj (op P)).map (cot Y bdι)).right
  let e := CofRed.bp ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.interval)).obj Y))
  have hge : g.app _ e = CofRed.bp _ := CofRed.bp_map _
  have hτ : ((MapG.obj (op P)).map (cot Y bdc)).right.app _ (CofRed.bp _) = g.app _ e :=
    (CofRed.bp_map _).trans hge.symm
  have hiso := isIso_toFibre hpb hT e _ hτ
  have hcontr : ∀ n, Subsingleton (KanCx.π ((MapG.obj (op P)).obj
      ((Gc.obj (op PointedSSet.interval)).obj Y)).right n e) :=
    fun n => Milnor.subsingleton_π_of_rlp_I hcI n e
  have hb := connecting_bijective (p := g) (e := e) hcontr 0
  have h1' : ∀ x : KanCx.π ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj Y)).right 1 (g.app _ e),
      x = 1 := by
    rw [hge]; exact h1
  have hF : Subsingleton (KanCx.π (fibre g (g.app _ e) : SSet.{0}) 0 (fibreBase g e)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := hb.2 a
    obtain ⟨y, rfl⟩ := hb.2 b
    rw [h1' x, h1' y]
  have hF0 : Subsingleton (fibre g (g.app _ e) : SSet.{0}).π₀ :=
    (Milnor.π0Equiv (fibreBase g e)).symm.subsingleton
  have hbij := StableAdams.GammaSpaceHomotopyTheory.Models.mapπ₀_bijective_of_iso (asIso (toFibre hpb hT e _ hτ))
  exact ⟨fun a b => hbij.1 (Subsingleton.elim _ _)⟩

end

end StableAdams.ConnectiveComplexKTheory.SymStab.Deloop
