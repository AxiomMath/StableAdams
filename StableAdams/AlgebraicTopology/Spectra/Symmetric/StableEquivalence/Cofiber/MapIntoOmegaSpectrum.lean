module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.EnrichedAdjunction
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.CategoryTheory.Adjunction.ParametrizedLimits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.FibrationWeakFiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvarianceCovariant
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping a cofiber sequence into an injective `Ω`-spectrum

Let `P --i--> E` be a level monomorphism, `T` a terminal (= zero) spectrum and `C = E ⊔_P T` the strict
cofiber, `j : E ⟶ C`. For an injective-fibrant `Z`:

* `isPullback_mapG`, `isPullback_mapPre`: `Map(-, Z)` sends the pushout square to a pullback (pointed,
  and of underlying simplicial sets): `MapG(-, Z)` preserves pullbacks by the parametrized
  adjunction `mapAdj₂ : TK ⊣₂ MapG`, since `- ∧ F₀K = tensorRight (F₀K)` preserves colimits;
* `isInitial_of_isTerminal`: a terminal spectrum is initial (`F₀(*)` is both);
* `fibration_mapPre`: `Map(i, Z)` is a Kan fibration (injective SM7 `mapU_sm7`);
* **`pi_succ_mapPre_trivial`**: if `Map(j, Z)` is a weak equivalence, then every group
  `π_{n+1}(Map(P, Z), *)` at the base point is trivial — `Map(C, Z)` is the fibre of `Map(i, Z)` over
  the base point and the fibre inclusion is `Map(j, Z)` (`FibreLES.pi_succ_trivial_of_fibre_kanW`).

This is the contravariant half of the stable fiber-sequence argument: once the cofiber comparison
puts `j` in `W_Ω`, every positive homotopy group of `Map(P, Z)` vanishes.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab.CofRed

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- The base vertex of a pointed simplicial set. -/
def bp (X : PointedSSet.{0}) : X.right _⦋0⦌ := yonedaEquiv X.hom

lemma bp_map {X Y : PointedSSet.{0}} (f : X ⟶ Y) : f.right.app _ (bp X) = bp Y := by
  simp only [bp]
  rw [← yonedaEquiv_comp, Under.w f]

/-- A terminal spectrum is initial (it is isomorphic to `F₀(*)`, which is both). -/
def isInitial_of_isTerminal {T : SymmetricSpectrum} (hT : IsTerminal T) : IsInitial T :=
  (freeZero_isInitial (K := ⊥_ PointedSSet.{0}) initialIsInitial).ofIso
    ((freeZero_isTerminal (K := ⊥_ PointedSSet.{0}) initialIsInitial).uniqueUpToIso hT)

/-- `- ∧ F₀K` is `tensorRight (F₀K)`. -/
def tkIso (K : PointedSSet.{0}) : tensorRight ((freeSpectrum 0).obj K) ≅ TK.flip.obj K :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp)

theorem tk_preservesColimitsOfShape (K : PointedSSet.{0}) :
    PreservesColimitsOfShape WalkingCospanᵒᵖ (TK.flip.obj K) :=
  preservesColimitsOfShape_of_natIso (tkIso K)

/-- `Map(-, Z)` preserves pullbacks (from the parametrized adjunction `TK ⊣₂ MapG`). -/
theorem mapG_flip_preservesPullbacks (Z : SymmetricSpectrum) :
    PreservesLimitsOfShape WalkingCospan (MapG.flip.obj Z) :=
  haveI := tk_preservesColimitsOfShape
  mapAdj₂.preservesLimitsOfShape_flip_obj WalkingCospan Z

variable {P E T C : SymmetricSpectrum} {i : P ⟶ E} {t : P ⟶ T} {j : E ⟶ C} {c : T ⟶ C}

theorem isPullback_op (h : IsPushout i t j c) : IsPullback c.op j.op t.op i.op := h.op

theorem isPullback_mapG_flip (h : IsPullback c.op j.op t.op i.op) (Z : SymmetricSpectrum) :
    IsPullback ((MapG.flip.obj Z).map c.op) ((MapG.flip.obj Z).map j.op)
      ((MapG.flip.obj Z).map t.op) ((MapG.flip.obj Z).map i.op) := by
  have := mapG_flip_preservesPullbacks Z
  exact h.map (MapG.flip.obj Z)

/-- `Map(-, Z)` sends a pushout to a pullback (pointed). -/
theorem isPullback_mapG (h : IsPushout i t j c) (Z : SymmetricSpectrum) :
    IsPullback ((MapG.map c.op).app Z) ((MapG.map j.op).app Z) ((MapG.map t.op).app Z)
      ((MapG.map i.op).app Z) := isPullback_mapG_flip (isPullback_op h) Z

/-- `Map(-, Z)` sends a pushout to a pullback of underlying simplicial sets. -/
theorem isPullback_mapPre (h : IsPushout i t j c) (Z : SymmetricSpectrum) :
    IsPullback ((MapG.map c.op).app Z).right ((MapG.map j.op).app Z).right
      ((MapG.map t.op).app Z).right ((MapG.map i.op).app Z).right := by
  have := plusAdj.rightAdjoint_preservesLimits.{0, 0}
  exact (isPullback_mapG h Z).map (Under.forget _)

/-- Restriction along a level monomorphism into an injective-fibrant spectrum is a Kan fibration. -/
theorem fibration_mapPre {A A' : SymmetricSpectrum} (f : A ⟶ A') (hf : levelMono f)
    (Z : SymmetricSpectrum) (hZ : IsInjectiveFibrant Z) : Fibration ((MapG.map f.op).app Z).right := by
  letI := injLevelModel
  have : IsFibrant Z := (isFibrant_iff_injFib Z).2 hZ
  have : Cofibration f := (HomotopicalAlgebra.cofibration_iff f).2 hf
  have h := StableAdams.SectionedFibrationClassification.MapInv.rlpJ_map_of_cofibration (Map := MapU) mapU_sm7 Z f
  rw [MapU_map_app] at h
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 h

/-- **Positive groups of `Map(P, Z)` vanish** when `Map(j, Z)` is weak, for the strict cofiber
`j : E ⟶ E ⊔_P T` of a level monomorphism `i`. -/
theorem pi_succ_mapPre_trivial (hi : levelMono i) (h : IsPushout i t j c) (hT : IsTerminal T)
    (Z : SymmetricSpectrum) (hZ : IsInjectiveFibrant Z)
    (hj : SSetW.IsWeakEquivalence ((MapG.map j.op).app Z).right) (n : ℕ)
    [KanComplex ((MapG.obj (op P)).obj Z).right] :
    ∀ x : KanCx.π ((MapG.obj (op P)).obj Z).right (n + 1) (bp _), x = 1 := by
  have : KanComplex ((MapG.obj (op E)).obj Z).right := (injLevel_mapping_complex_kan E Z hZ).2
  have := fibration_mapPre i hi Z hZ
  have hpb := isPullback_mapPre h Z
  have hMT : IsTerminal ((MapG.obj (op T)).obj Z).right :=
    mapU_initial_isTerminal (isInitial_of_isTerminal hT) Z
  let p := ((MapG.map i.op).app Z).right
  let e₀ := bp ((MapG.obj (op E)).obj Z)
  have hy : p.app _ e₀ = bp ((MapG.obj (op P)).obj Z) := bp_map ((MapG.map i.op).app Z)
  have ht : ((MapG.map t.op).app Z).right.app _ (bp ((MapG.obj (op T)).obj Z)) = p.app _ e₀ :=
    (bp_map ((MapG.map t.op).app Z)).trans hy.symm
  have hcT : ((MapG.map c.op).app Z).right = SSet.const (bp ((MapG.obj (op T)).obj Z)) := hMT.hom_ext _ _
  have hφ : ((MapG.map j.op).app Z).right ≫ p = SSet.const (p.app _ e₀) := by
    rw [← hpb.w, hcT, SSet.const_comp, ht]
  let φ := liftFibre (p := p) (p.app _ e₀) ((MapG.map j.op).app Z).right hφ
  let ψ : (fibre p (p.app _ e₀) : SSet.{0}) ⟶ ((MapG.obj (op C)).obj Z).right :=
    hpb.lift (SSet.const (bp ((MapG.obj (op T)).obj Z))) (fibre p (p.app _ e₀)).ι
      (by rw [SSet.const_comp, ht, fibre_ι_comp])
  have hψ : ψ ≫ ((MapG.map j.op).app Z).right = (fibre p (p.app _ e₀)).ι := hpb.lift_snd _ _ _
  have hiso : IsIso ψ := by
    refine ⟨φ, ?_, ?_⟩
    · rw [← cancel_mono (fibre p (p.app _ e₀)).ι, Category.assoc, liftFibre_ι, hψ,
        Category.id_comp]
    · apply hpb.hom_ext
      · exact hMT.hom_ext _ _
      · rw [Category.assoc, hψ, liftFibre_ι, Category.id_comp]
  have hw : SSetW.IsWeakEquivalence (fibre p (p.app _ e₀)).ι := by
    rw [← hψ]
    exact (SSetW.isWeakEquivalence_of_isIso ψ).comp hj
  have hk := FibreLES.pi_succ_trivial_of_fibre_kanW p e₀
    ((SimplicialModelFunctionComplex.riouW_iff_kanW _).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).2 hw)) n
  rw [← hy]
  exact hk

end

end StableAdams.ConnectiveComplexKTheory.SymStab.CofRed
