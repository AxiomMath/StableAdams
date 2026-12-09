module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.LevelFibrationComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductAxiom
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reflected sphere `R = L_p 𝕊` and the unit `Q E ⟶ R ∧ Q E`

`R = L_p 𝕊 = Lc p 𝟙` is the retained small-object central reflection of the sphere (not the geometric
telescope). `Q` is the functorial projective cofibrant replacement with level trivial fibration `q : Q ⟶ 𝟭`, and
`R ∧ᴸ E := R ∧ Q E`.

* `Rp_cof`, `Rp_local`: `R` is cofibrant and `J_p`-fibrant;
* `smashUnit p : Q ⟶ R ∧ Q(-)`, `Q E ≅ 𝕊 ∧ Q E ⟶ R ∧ Q E` (unit constraint and `centralUnit p 𝟙 ▷ Q E`), a natural
  transformation;
* `LcFun p`, `centralUnitN p`: the retained reflection as a functor with natural unit (`centralUnit p E` componentwise);
  `LcFun_map_levelW`: it sends `p`-local equivalences to level equivalences.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomotopicalAlgebra

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.SSetW

/-! ### The reflected sphere -/

/-- **The reflected sphere** `R = L_p 𝕊` (retained small-object central reflection of the unit). -/
abbrev Rp (p : ℕ) : SymmetricSpectrum := Lc p (𝟙_ SymmetricSpectrum)

theorem centralUnit_cof (p : ℕ) (E : SymmetricSpectrum) : genI.rlp.llp (centralUnit p E) := by
  letI := centralModelStructure p
  exact (cofibration_iff _).1 ((mem_trivialCofibrations_iff _).1 (central_unit_reflection p E).1).1

theorem centralUnit_WJp (p : ℕ) (E : SymmetricSpectrum) : WJp p (centralUnit p E) :=
  (central_unit_reflection p E).2.1

theorem Lc_local (p : ℕ) (E : SymmetricSpectrum) : (Jp p).rlp (terminal.from (Lc p E)) :=
  (central_unit_reflection p E).2.2.1

/-- `R` is cofibrant. -/
theorem Rp_cof (p : ℕ) : genI.rlp.llp (initial.to (Rp p)) := by
  have e : initial.to (Rp p) = initial.to (𝟙_ SymmetricSpectrum) ≫ centralUnit p (𝟙_ SymmetricSpectrum) :=
    initial.hom_ext _ _
  rw [e]
  exact genI.rlp.llp.comp_mem _ _ unit_cof (centralUnit_cof p _)

/-- `R` is `J_p`-fibrant. -/
theorem Rp_local (p : ℕ) : (Jp p).rlp (terminal.from (Rp p)) := Lc_local p _

/-! ### Functorial cofibrant replacement -/

/-- `X ↦ (⊥ ⟶ X)`. -/
def initArrow : SymmetricSpectrum ⥤ CategoryTheory.Arrow SymmetricSpectrum where
  obj X := CategoryTheory.Arrow.mk (initial.to X)
  map g := CategoryTheory.Arrow.homMk (𝟙 _) g (initial.hom_ext _ _)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> simp

/-- The projective functorial `(cofibration, trivial fibration)` factorization. -/
abbrev Dcof :
    MorphismProperty.FunctorialFactorizationData (genI.rlp.llp : MorphismProperty SymmetricSpectrum) genI.rlp :=
  MorphismProperty.functorialFactorizationData _ _

/-- **Functorial cofibrant replacement** `Q`. -/
def Q : SymmetricSpectrum ⥤ SymmetricSpectrum := initArrow ⋙ Dcof.Z

/-- `q : Q ⟶ 𝟭`. -/
def qN : Q ⟶ 𝟭 SymmetricSpectrum := Functor.whiskerLeft initArrow Dcof.p

theorem Q_cof (E : SymmetricSpectrum) : genI.rlp.llp (initial.to (Q.obj E)) := by
  have e : initial.to (Q.obj E) = Dcof.i.app (initArrow.obj E) := initial.hom_ext _ _
  rw [e]
  exact Dcof.hi _

theorem qN_levelW (E : SymmetricSpectrum) : levelW (qN.app E) := levelW_of_rlp_genI (Dcof.hp _)

/-! ### The unit `E ⟶ R ∧ᴸ E` -/

/-- `R ∧ᴸ (-) = R ∧ Q(-)`. -/
abbrev smashR (p : ℕ) : SymmetricSpectrum ⥤ SymmetricSpectrum := Q ⋙ tensorLeft (Rp p)

/-- `X ≅ 𝕊 ∧ X ⟶ R ∧ X`, natural in `X`. -/
def unitNat (p : ℕ) : 𝟭 SymmetricSpectrum ⟶ tensorLeft (Rp p) :=
  (leftUnitorNatIso SymmetricSpectrum).inv ≫ (tensoringLeft SymmetricSpectrum).map (centralUnit p (𝟙_ SymmetricSpectrum))

/-- **The unit** `Q E ≅ 𝕊 ∧ Q E ⟶ R ∧ Q E` (unit constraint, then `centralUnit p 𝟙 ▷ Q E`), natural in `E`. -/
def smashUnit (p : ℕ) : Q ⟶ smashR p := Functor.whiskerLeft Q (unitNat p)

theorem smashUnit_app (p : ℕ) (E : SymmetricSpectrum) :
    (smashUnit p).app E = (λ_ (Q.obj E)).inv ≫ centralUnit p (𝟙_ SymmetricSpectrum) ▷ Q.obj E := rfl

/-! ### The retained reflection as a functor -/

attribute [local instance] symSimplicial

/-- The retained central reflection as a functor. -/
def LcFun (p : ℕ) : SymmetricSpectrum ⥤ SymmetricSpectrum :=
  letI := centralModelStructure p
  termArrow ⋙ (centralSMD p).factTrivCof.Z

/-- Its natural unit. -/
def centralUnitN (p : ℕ) : 𝟭 SymmetricSpectrum ⟶ LcFun p :=
  letI := centralModelStructure p
  Functor.whiskerLeft termArrow (centralSMD p).factTrivCof.i

theorem LcFun_obj (p : ℕ) (E : SymmetricSpectrum) : (LcFun p).obj E = Lc p E := rfl

theorem centralUnitN_app (p : ℕ) (E : SymmetricSpectrum) : (centralUnitN p).app E = centralUnit p E := rfl

/-- **`Lc` sends `p`-local equivalences to level equivalences.** -/
theorem LcFun_map_levelW (p : ℕ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (hf : WJp p f) :
    levelW ((LcFun p).map f) := by
  have sq : f ≫ centralUnit p E' = centralUnit p E ≫ (LcFun p).map f := (centralUnitN p).naturality f
  have h1 : WJp p (centralUnit p E ≫ (LcFun p).map f) := by
    rw [← sq]
    exact (WJp p).comp_mem _ _ hf (centralUnit_WJp p E')
  exact levelW_of_WJp_of_rlp_terminal p _ ((WJp p).of_precomp _ _ (centralUnit_WJp p E) h1) (Lc_local p E)
    (Lc_local p E')

end StableAdams.SmashingLocalization
