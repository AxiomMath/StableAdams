module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvariance
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Detection of level triviality over `J`-fibrant targets

* `Ωs_map_weak`: `Map_*(C, -)` preserves weak equivalences of Kan complexes (via `theta` and
  `PuncturedCellRetraction.isWeakEquivalence_mapObjMap`).
* `isOmegaSpectrum_iff_of_levelW`: the `Ω` condition is invariant under level weak equivalences of
  level-Kan spectra.
* `wOmega_of_fac`: `W_Ω` passes along a replacement square.
* **`levelT_of_rlp_genJ_of_WOmega_of_rlp_terminal`**: `J.rlp q → W_Ω q → J.rlp (B ⟶ *) → levelT q`.
  Route: `E` and `B` are level-Kan `Ω`-spectra (`rlp_genJ_terminal_iff_omega`); replace both
  injectively (`injLevel_replacement`), lift `q` to `q'` between the replacements, which are
  injective-fibrant level-Kan `Ω`-spectra; `q' ∈ W_Ω`, so `Map(q', R E)` and `Map(q', R B)` are
  bijective on components, and `levelW_of_bijective_mapπ₀` makes `q'` level weak; two-out-of-three
  and Kan–Quillen (`keyFacts`) finish.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj

lemma levelT_of_levelF_levelW {E B : SymmetricSpectrum} {q : E ⟶ B} (hF : levelF q)
    (hW : levelW q) : levelT q :=
  fun n => StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts.trivialFibration_of_fibration _ (hF n) (hW n)

lemma functor_op_comp_right' {C : Type*} [Category C] {D : Type*} [Category D]
    (G : Cᵒᵖ ⥤ D ⥤ PointedSSet.{0}) {A A' A'' : C} (i : A ⟶ A') (j : A' ⟶ A'') (X : D) :
    ((G.map (i ≫ j).op).app X).right = ((G.map j.op).app X).right ≫ ((G.map i.op).app X).right := by
  rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app]
  rfl

lemma mapG_comp_right' {X Y W : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ W) (Z : SymmetricSpectrum) :
    ((MapG.map (f ≫ g).op).app Z).right =
      ((MapG.map g.op).app Z).right ≫ ((MapG.map f.op).app Z).right :=
  functor_op_comp_right' MapG f g Z

lemma WOmega.weak {X Y : SymmetricSpectrum} {q : X ⟶ Y} (h : WOmega q) (Z : SymmetricSpectrum)
    (hZ : IsInjectiveFibrant Z) (hZK : IsLevelKan Z) (hZΩ : IsOmegaSpectrum Z) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map q.op).app Z).right := h Z hZ hZK hZΩ

/-- `W_Ω` is closed under the replacement square `jE ≫ q' = q ≫ jB` with level weak `jE`, `jB`. -/
lemma wOmega_of_fac {E B RE RB : SymmetricSpectrum} {q : E ⟶ B} {jE : E ⟶ RE} {jB : B ⟶ RB}
    {q' : RE ⟶ RB} (hfac : jE ≫ q' = q ≫ jB) (hjE : levelW jE) (hjB : levelW jB)
    (hw : WOmega q) : WOmega q' := fun Z hZ hZK hZΩ => by
  have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map (jE ≫ q').op).app Z).right := by
    rw [hfac, mapG_comp_right']
    exact (injLevel_map_invariance Z hZ jB hjB).comp (hw.weak Z hZ hZK hZΩ)
  rw [mapG_comp_right'] at h1
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map q'.op).app Z).right :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (injLevel_map_invariance Z hZ jE hjE) h1
  exact h2

section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

lemma theta_natural {X X' : PointedSSet.{0}} (g : X ⟶ X') :
    (Ωs.map g).right ≫ theta X' =
      theta X ≫ StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map
        (StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObjMap (A := StableAdams.GammaSpaceHomotopyTheory.ptCircle) (PointedSSet.toSimplicialPointed.map g)) := by
  ext K φ
  apply StableAdams.GammaSpaceHomotopyTheory.PtSSet.MapFam.ext
  funext k α
  apply Pointed.Hom.ext
  funext c
  rfl

/-- `Ωs` preserves weak equivalences between Kan complexes. -/
lemma Ωs_map_weak {X X' : PointedSSet.{0}} [SSet.KanComplex X.right] [SSet.KanComplex X'.right]
    (g : X ⟶ X') (hg : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g.right) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Ωs.map g).right := by
  have k1 : SSet.KanComplex (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj X)) :=
    ‹SSet.KanComplex X.right›
  have k2 : SSet.KanComplex (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj X')) :=
    ‹SSet.KanComplex X'.right›
  have hM := StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_mapObjMap StableAdams.GammaSpaceHomotopyTheory.ptCircle
    (PointedSSet.toSimplicialPointed.map g) hg
  have h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((Ωs.map g).right ≫ theta X') := by
    rw [theta_natural]
    exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp hM
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _) h

/-- **`Ω`-spectra are invariant under level weak equivalences of level-Kan spectra.** -/
theorem isOmegaSpectrum_iff_of_levelW {X X' : SymmetricSpectrum} (f : X ⟶ X') (hf : levelW f)
    (hX : IsLevelKan X) (hX' : IsLevelKan X') :
    IsOmegaSpectrum X ↔ IsOmegaSpectrum X' := by
  rw [isOmegaSpectrum_iff, isOmegaSpectrum_iff]
  refine forall_congr' fun n => ?_
  rw [← adjStruct_weak_iff_realAdjoint X hX n, ← adjStruct_weak_iff_realAdjoint X' hX' n]
  have k1 := kanComplex_of_isLevelKan hX (n + 1)
  have k2 := kanComplex_of_isLevelKan hX' (n + 1)
  have ha := Ωs_map_weak ((evSpectrum (n + 1)).map f) (hf (n + 1))
  have hb : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((evSpectrum n).map f).right := hf n
  have sq : (adjStruct X n).right ≫ (Ωs.map ((evSpectrum (n + 1)).map f)).right =
      ((evSpectrum n).map f).right ≫ (adjStruct X' n).right :=
    congrArg CommaMorphism.right (adjStruct_natural f n)
  constructor
  · intro h
    have := h.comp ha
    rw [sq] at this
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right hb this
  · intro h
    have := hb.comp h
    rw [← sq] at this
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left ha this


end

/-- **Detection over `J`-fibrant targets**: a `J`-injective map in `W_Ω` whose target is
`J`-fibrant (a level-Kan `Ω`-spectrum) is a level trivial fibration. -/
theorem levelT_of_rlp_genJ_of_WOmega_of_rlp_terminal {E B : SymmetricSpectrum} (q : E ⟶ B)
    (hq : J.rlp q) (hw : WOmega q) (hB : J.rlp (terminal.from B)) : levelT q := by
  have hE : J.rlp (terminal.from E) := by
    rw [show terminal.from E = q ≫ terminal.from B from terminal.hom_ext _ _]
    exact J.rlp.comp_mem _ _ hq hB
  obtain ⟨hEK, hEΩ⟩ := (rlp_genJ_terminal_iff_omega E).1 hE
  obtain ⟨hBK, hBΩ⟩ := (rlp_genJ_terminal_iff_omega B).1 hB
  obtain ⟨RE, jE, hjEm, hjEw, hRE⟩ := injLevel_replacement E
  obtain ⟨RB, jB, hjBm, hjBw, hRB⟩ := injLevel_replacement B
  have hREK : IsLevelKan RE := IsInjectiveFibrant.isLevelKan hRE
  have hRBK : IsLevelKan RB := IsInjectiveFibrant.isLevelKan hRB
  have hREΩ : IsOmegaSpectrum RE := (isOmegaSpectrum_iff_of_levelW jE hjEw hEK hREK).1 hEΩ
  have hRBΩ : IsOmegaSpectrum RB := (isOmegaSpectrum_iff_of_levelW jB hjBw hBK hRBK).1 hBΩ
  have hlift : HasLiftingProperty jE (terminal.from RB) := hRB jE ⟨hjEm, hjEw⟩
  have sq : CommSq (q ≫ jB) jE (terminal.from RB) (terminal.from RE) := ⟨terminal.hom_ext _ _⟩
  have hfac : jE ≫ sq.lift = q ≫ jB := sq.fac_left
  have hq'w : WOmega sq.lift := wOmega_of_fac hfac hjEw hjBw hw
  have hq'W : levelW sq.lift := levelW_of_bijective_mapπ₀ sq.lift
    (hq'w RE hRE hREK hREΩ).bijective_mapπ₀ (hq'w RB hRB hRBK hRBΩ).bijective_mapπ₀
  have hqW : levelW q := by
    have : levelW (q ≫ jB) := by rw [← hfac]; exact levelW_comp hjEw hq'W
    exact levelW_of_comp_left hjBw this
  exact levelT_of_levelF_levelW ((rlp_genJ_iff q).1 hq).1 hqW

end StableAdams.SectionedFibrationClassification.SymStab
