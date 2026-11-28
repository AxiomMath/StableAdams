module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DegreeSquare
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Simplicial
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.FiberComparison
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvariance
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed mapping invariance, `J_p`-fibrancy invariance and `J_p` detection over `J_p`-fibrant targets

* `isPullback_bIncl`, `fibration_pre_hom`, `ihom_map_weak`: the based mapping complex `Map_*(A, X)`
  is the fibre over the constant map of the restriction `Map(A, X) → Map(*, X)`, so `Map_*(A, -)`
  preserves weak equivalences between Kan complexes, for every pointed `A`.
* `isDegSquareHC_terminal_iff`, `pre_weak_iff_of_levelW`: over the terminal spectrum a degree square
  is homotopy cartesian iff precomposition with `d` is weak on that level; this is invariant under
  level weak maps of level-Kan spectra.
* `rlp_genJp_terminal_iff_of_levelW`: `J_p`-fibrancy is invariant under level weak maps of level-Kan
  spectra.
* `WJp p`: weak on mapping complexes into every injective-fibrant `J_p`-fibrant spectrum.
  `wJp_of_fac`: closure under replacement squares.
* `levelT_of_rlp_genJp_of_WJp_of_rlp_terminal`: a `J_p`-injective map in `WJp p` with
  `J_p`-fibrant target is a level trivial fibration.
-/

set_option linter.style.haveILetI false

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

section PtIhom

open SSet SSet.modelCategoryQuillen

variable (A : PointedSSet.{0})

/-- The constant map at the basepoint of `X`, as a vertex of `Map(Δ[0], X)`. -/
def basePt (X : PointedSSet.{0}) : (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[0] : SSet.{0})).obj X.right where
  app m := TypeCat.ofHom fun _ =>
    { app := fun k _ => TypeCat.ofHom fun _ => X.point k
      naturality := fun {k l} θ α => by ext; exact (X.map_point θ).symm }
  naturality m m' ρ := rfl

/-- The inclusion of based maps into the unpointed function complex. -/
abbrev bIncl (X : PointedSSet.{0}) :
    ((PointedSSet.basedMaps A X : SSet.{0})) ⟶ (ihom A.right).obj X.right :=
  (PointedSSet.basedMaps A X).ι

/-- **`Map_*(A, X)` is the fibre over the constant map of the restriction along the basepoint.** -/
theorem isPullback_bIncl (X : PointedSSet.{0}) :
    IsPullback (bIncl A X) (stdSimplex.isTerminalObj₀.from _) ((pre A.hom).app X.right)
      (basePt X) := by
  have hw : bIncl A X ≫ (pre A.hom).app X.right =
      stdSimplex.isTerminalObj₀.from _ ≫ basePt X := by
    ext m φ
    apply Functor.HomObj.ext
    funext k α
    ext p
    change ((((pre A.hom).app X.right).app m ((bIncl A X).app m φ)).app k α) p = _
    rw [StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.pre_app_app_app]
    change φ.1.app k α (A.hom.app k p) = X.point k
    have hp : A.hom.app k p = A.point k := by
      change A.hom.app k p = A.hom.app k _
      congr 1
      exact StableAdams.SectionedFibrationClassification.SymStab.stdSimplex_zero_eq _ _
    rw [hp]
    exact φ.2 k α
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s => ?_) ?_ ?_ ?_⟩⟩
  · refine (PointedSSet.basedMaps A X).lift s.fst ?_
    rintro m _ ⟨x, rfl⟩ k α
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition m) x
    have h2 := ConcreteCategory.congr_hom (Functor.HomObj.congr_app h1 k α)
      (SSet.stdSimplex.const 0 0 k)
    change ((((pre A.hom).app X.right).app m (s.fst.app m x)).app k α) _ = _ at h2
    rw [StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.pre_app_app_app] at h2
    exact h2
  · intro s
    rfl
  · intro s
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro s g hg _
    apply (cancel_mono (bIncl A X)).1
    rw [hg]
    rfl

instance mono_hom : Mono A.hom := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [CategoryTheory.mono_iff_injective]
  intro x y _
  exact StableAdams.SectionedFibrationClassification.SymStab.stdSimplex_zero_eq x y

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- The restriction along the basepoint is a Kan fibration. -/
lemma fibration_pre_hom (X : PointedSSet.{0}) [KanComplex X.right] :
    Fibration ((pre A.hom).app X.right) := by
  have : Cofibration A.hom := (modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have h := (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.SimplicialModelData.sm7_terminal StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.sSetSimplicialModelData X.right
    A.hom).1
  rw [StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.sHomFunctor_map_app] at h
  exact (modelCategoryQuillen.fibration_iff _).2 h

lemma basePt_comp {X Y : PointedSSet.{0}} (f : X ⟶ Y) :
    basePt X ≫ (ihom (Δ[0] : SSet.{0})).map f.right = basePt Y := by
  ext m x
  apply Functor.HomObj.ext
  funext k α
  ext p
  exact (PointedSSet.app_point f k)

lemma bIncl_natural {X Y : PointedSSet.{0}} (f : X ⟶ Y) :
    ((ihom A).map f).right ≫ bIncl A Y = bIncl A X ≫ (ihom A.right).map f.right := rfl

/-- **`Map_*(A, -)` preserves weak equivalences between Kan complexes**, for every pointed `A`. -/
theorem ihom_map_weak {X Y : PointedSSet.{0}} [KanComplex X.right] [KanComplex Y.right]
    (f : X ⟶ Y) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((ihom A).map f).right := by
  have := fibration_pre_hom A X
  have := fibration_pre_hom A Y
  have sq' := isPullback_bIncl A Y
  rw [← basePt_comp f] at sq'
  exact StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_of_fibre_squares _ _ ((ihom A.right).map f.right)
    ((ihom (Δ[0] : SSet.{0})).map f.right) ((pre A.hom).naturality f.right).symm
    (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_ihom_map _ _ hf)
    (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_ihom_map _ _ hf) (basePt X) (isPullback_bIncl A X) sq'
    ((ihom A).map f).right (bIncl_natural A f) (stdSimplex.isTerminalObj₀.hom_ext _ _)


end PtIhom

/-- **`J_p` mapping class**: weak on mapping complexes into every injective-fibrant `J_p`-fibrant
spectrum. -/
def WJp (p : ℕ) : MorphismProperty SymmetricSpectrum := fun _ _ f =>
  ∀ Z : SymmetricSpectrum, IsInjectiveFibrant Z → (Jp p).rlp (terminal.from Z) →
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre f Z).right

lemma WJp.weak {p : ℕ} {X Y : SymmetricSpectrum} {q : X ⟶ Y} (h : WJp p q) (Z : SymmetricSpectrum)
    (hZ : IsInjectiveFibrant Z) (hZp : (Jp p).rlp (terminal.from Z)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map q.op).app Z).right := h Z hZ hZp

/-- `W_{J_p}` is closed under the replacement square with level weak verticals. -/
lemma wJp_of_fac {p : ℕ} {E B RE RB : SymmetricSpectrum} {q : E ⟶ B} {jE : E ⟶ RE} {jB : B ⟶ RB}
    {q' : RE ⟶ RB} (hfac : jE ≫ q' = q ≫ jB) (hjE : levelW jE) (hjB : levelW jB)
    (hw : WJp p q) : WJp p q' := fun Z hZ hZp => by
  have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map (jE ≫ q').op).app Z).right := by
    rw [hfac, mapG_comp_right']
    exact (injLevel_map_invariance Z hZ jB hjB).comp (hw.weak Z hZ hZp)
  rw [mapG_comp_right'] at h1
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map q'.op).app Z).right :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (injLevel_map_invariance Z hZ jE hjE) h1
  exact h2


section Inv

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- Over the terminal spectrum, the degree square along `d` is homotopy cartesian iff
precomposition with `d` is weak on the level. -/
theorem isDegSquareHC_terminal_iff {A B : PointedSSet.{0}} (d : A ⟶ B) (Z : SymmetricSpectrum)
    (n : ℕ) : IsDegSquareHC d (terminal.from Z) n ↔
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MonoidalClosed.pre d).app ((evSpectrum n).obj Z)).right := by
  haveI : IsIso ((MonoidalClosed.pre d).app ((evSpectrum n).obj (⊤_ SymmetricSpectrum))).right :=
    isIso_of_isTerminal (isTerminal_ihom_lev_terminal B n) (isTerminal_ihom_lev_terminal A n) _
  exact hc_iff_of_weak_right _ _ _ _ _ (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

/-- Precomposition with `d` on levels is invariant under level weak maps of level-Kan spectra. -/
theorem pre_weak_iff_of_levelW {A B : PointedSSet.{0}} (d : A ⟶ B) {Z Z' : SymmetricSpectrum}
    (f : Z ⟶ Z') (hf : levelW f) (hZ : IsLevelKan Z) (hZ' : IsLevelKan Z') (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MonoidalClosed.pre d).app ((evSpectrum n).obj Z)).right ↔
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MonoidalClosed.pre d).app ((evSpectrum n).obj Z')).right := by
  haveI := kanComplex_of_isLevelKan hZ n
  haveI := kanComplex_of_isLevelKan hZ' n
  have hA := ihom_map_weak A ((evSpectrum n).map f) (hf n)
  have hB := ihom_map_weak B ((evSpectrum n).map f) (hf n)
  have sq : ((MonoidalClosed.pre d).app ((evSpectrum n).obj Z)).right ≫ ((ihom A).map ((evSpectrum n).map f)).right =
      ((ihom B).map ((evSpectrum n).map f)).right ≫ ((MonoidalClosed.pre d).app ((evSpectrum n).obj Z')).right := by
    rw [← Under.comp_right, ← Under.comp_right, pre_nat_right]
  constructor
  · intro h
    have := h.comp hA
    rw [sq] at this
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right hB this
  · intro h
    have := hB.comp h
    rw [← sq] at this
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hA this

/-- **`J_p`-fibrancy is invariant under level weak maps of level-Kan spectra.** -/
theorem rlp_genJp_terminal_iff_of_levelW (p : ℕ) {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z')
    (hf : levelW f) (hZ : IsLevelKan Z) (hZ' : IsLevelKan Z') :
    (Jp p).rlp (terminal.from Z) ↔ (Jp p).rlp (terminal.from Z') := by
  rw [rlp_genJp_iff_deg_of_levelKan p _ isLevelKan_terminal,
    rlp_genJp_iff_deg_of_levelKan p _ isLevelKan_terminal,
    ← rlp_genJ_iff_hc_of_levelKan _ isLevelKan_terminal,
    ← rlp_genJ_iff_hc_of_levelKan _ isLevelKan_terminal,
    rlp_genJ_terminal_iff_omega, rlp_genJ_terminal_iff_omega]
  refine and_congr ⟨fun h => ⟨hZ', (isOmegaSpectrum_iff_of_levelW f hf hZ hZ').1 h.2⟩,
    fun h => ⟨hZ, (isOmegaSpectrum_iff_of_levelW f hf hZ hZ').2 h.2⟩⟩
    (forall_congr' fun n => forall_congr' fun s => ?_)
  rw [isDegSquareHC_terminal_iff, isDegSquareHC_terminal_iff]
  exact pre_weak_iff_of_levelW _ f hf hZ hZ' n

end Inv

/-- **`J_p` detection over `J_p`-fibrant targets**: a `J_p`-injective map in the `J_p` mapping class
whose target is `J_p`-fibrant is a level trivial fibration. -/
theorem levelT_of_rlp_genJp_of_WJp_of_rlp_terminal (p : ℕ) {E B : SymmetricSpectrum} (q : E ⟶ B)
    (hq : (Jp p).rlp q) (hw : WJp p q) (hB : (Jp p).rlp (terminal.from B)) : levelT q := by
  have hE : (Jp p).rlp (terminal.from E) := by
    rw [show terminal.from E = q ≫ terminal.from B from terminal.hom_ext _ _]
    exact (Jp p).rlp.comp_mem _ _ hq hB
  have hJE : J.rlp (terminal.from E) := MorphismProperty.antitone_rlp (J_le_Jp' p) _ hE
  have hJB : J.rlp (terminal.from B) := MorphismProperty.antitone_rlp (J_le_Jp' p) _ hB
  obtain ⟨hEK, -⟩ := (rlp_genJ_terminal_iff_omega E).1 hJE
  obtain ⟨hBK, -⟩ := (rlp_genJ_terminal_iff_omega B).1 hJB
  obtain ⟨RE, jE, hjEm, hjEw, hRE⟩ := injLevel_replacement E
  obtain ⟨RB, jB, hjBm, hjBw, hRB⟩ := injLevel_replacement B
  have hREK : IsLevelKan RE := IsInjectiveFibrant.isLevelKan hRE
  have hRBK : IsLevelKan RB := IsInjectiveFibrant.isLevelKan hRB
  have hREp : (Jp p).rlp (terminal.from RE) := (rlp_genJp_terminal_iff_of_levelW p jE hjEw hEK hREK).1 hE
  have hRBp : (Jp p).rlp (terminal.from RB) := (rlp_genJp_terminal_iff_of_levelW p jB hjBw hBK hRBK).1 hB
  have hlift : HasLiftingProperty jE (terminal.from RB) := hRB jE ⟨hjEm, hjEw⟩
  have sq : CommSq (q ≫ jB) jE (terminal.from RB) (terminal.from RE) := ⟨terminal.hom_ext _ _⟩
  have hfac : jE ≫ sq.lift = q ≫ jB := sq.fac_left
  have hq'w : WJp p sq.lift := wJp_of_fac hfac hjEw hjBw hw
  have hq'W : levelW sq.lift := levelW_of_bijective_mapπ₀ sq.lift
    (hq'w RE hRE hREp).bijective_mapπ₀ (hq'w RB hRB hRBp).bijective_mapπ₀
  have hqW : levelW q := by
    have : levelW (q ≫ jB) := by rw [← hfac]; exact levelW_comp hjEw hq'W
    exact levelW_of_comp_left hjBw this
  exact levelT_of_levelF_levelW ((rlp_genJ_iff q).1 (MorphismProperty.antitone_rlp (J_le_Jp' p) _ hq)).1 hqW

end StableAdams.ConnectiveComplexKTheory.SymStab
