module

public import StableAdams.AlgebraicTopology.SimplicialCategory.PathObjectCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.HigherStrings
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strictly simplicial comparison `Ψ : N_hc 𝓜_cf ⟶ L`

For a simplicial model category `M` with data `D`:

* `PQ M = PC (Q a)`: the path-object simplicial category of `Q a : Q H(𝓜_cf, W) ⥤ Q D(𝓜_cf, W)`
  (`P(X, Y) = Q H(X, Y) ×_{Q D, e₁} Q D(X, Y)^{Δ[1]}`), with `pA : P ⥤ Q H(𝓜_cf, W)` and
  `pQ : P ⥤ Q D(𝓜_cf, W)`; `N_hc(pQ)` lifts against every monomorphism (`hcPQ_rlp`);
* `LamD D`: a lift `N_hc(ULift 𝓜_cf) ⟶ N_hc P` of `N_hc(η) ≫ N_hc(Q e)` along `N_hc(pQ)`
  (`LamD_fac`, strict), and **`PsiD D := LamD D ≫ N_hc(pA) ≫ N_hc(Q H(I))`**, a map of simplicial sets
  `N_hc(ULift 𝓜_cf) ⟶ L = N_hc Q H(M, W)`;
* `psiF D φ`: for a string `X` of bifibrant objects, the `K`-family of `n`-simplices of `Ψ`
  given by a parameter `φ : K ⟶ AStr (xU X)`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace
  StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.Binerve
  StableAdams.SectionedFibrationClassification.FunComplex SSet StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]
  [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

/-! ### The path category of `Q a` -/

variable (M) in
/-- **`P`**: the path-object simplicial category of `Q a`. -/
abbrev PQ := PC (qaF M)

variable (M) in
/-- `N_hc P`. -/
abbrev LP : SSet.{u + 1} := hcNerve.{u + 1, u + 1} (PQ M)

variable (M) in
/-- `N_hc(pQ) : N_hc P ⟶ N_hc Q D(𝓜_cf, W)`. -/
abbrev hcPQ : LP M ⟶ hcNerve.{u + 1, u + 1} (QCat (DF M)) := DiscreteHc.hcMap (pQ (qaF M))

variable (M) in
/-- `N_hc(pA) : N_hc P ⟶ N_hc Q H(𝓜_cf, W)`. -/
abbrev hcPA : LP M ⟶ hcNerve.{u + 1, u + 1} (QCat (HC M)) := DiscreteHc.hcMap (pA (qaF M))

omit [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] in
lemma qaF_obj_bijective : Function.Bijective (qaF M).obj :=
  ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

/-- **`N_hc(pQ)` lifts against every monomorphism** (an actual trivial Kan fibration). -/
theorem hcPQ_rlp (D : SimplicialModelFunctionComplex.SimplicialModelData M) : (monomorphisms SSet.{u + 1}).rlp (hcPQ M) :=
  hc_pQ_rlp (qaF M) (fun _ _ => kan_hom _ _) (fun _ _ => kan_hom _ _)
    (fun x y => qa_weak D (show McfS M from x) (show McfS M from y)) qaF_obj_bijective

/-! ### The lift `Λ` and `Ψ` -/

variable (M) in
/-- `N_hc(η) ≫ N_hc(Q e) : N_hc(ULift 𝓜_cf) ⟶ N_hc Q D(𝓜_cf, W)`. -/
abbrev Fd : hcNerve.{u + 1, u + 1} (UF M) ⟶ hcNerve.{u + 1, u + 1} (QCat (DF M)) :=
  DiscreteHc.hcMap (unitU M) ≫ DiscreteHc.hcMap (qeF M)

lemma exists_LamD (D : SimplicialModelFunctionComplex.SimplicialModelData M) :
    ∃ Λ : hcNerve.{u + 1, u + 1} (UF M) ⟶ LP M, Λ ≫ hcPQ M = Fd M := by
  have : HasLiftingProperty (initial.to (hcNerve.{u + 1, u + 1} (UF M))) (hcPQ M) :=
    hcPQ_rlp D _ (monomorphisms.infer_property _)
  have sq : CommSq (initial.to (LP M)) (initial.to (hcNerve.{u + 1, u + 1} (UF M))) (hcPQ M) (Fd M) :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- **The lift `Λ : N_hc(ULift 𝓜_cf) ⟶ N_hc P`** of `N_hc(η) ≫ N_hc(Q e)` along `N_hc(pQ)`. -/
def LamD (D : SimplicialModelFunctionComplex.SimplicialModelData M) : hcNerve.{u + 1, u + 1} (UF M) ⟶ LP M :=
  (exists_LamD D).choose

theorem LamD_fac (D : SimplicialModelFunctionComplex.SimplicialModelData M) : LamD D ≫ hcPQ M = Fd M :=
  (exists_LamD D).choose_spec

/-- **The strictly simplicial comparison** `Ψ = Λ ≫ N_hc(pA) ≫ N_hc(Q H(I)) : N_hc(ULift 𝓜_cf) ⟶ L`. -/
def PsiD (D : SimplicialModelFunctionComplex.SimplicialModelData M) :
    hcNerve.{u + 1, u + 1} (UF M) ⟶ hcNerve.{u + 1, u + 1} (QCat (HM M)) :=
  LamD D ≫ hcPA M ≫ DiscreteHc.hcMap (qIota M)

/-! ### Vertices -/

/-- The vertex of `X` in `N_hc(ULift 𝓜_cf)`. -/
abbrev xu (X : McfS M) : (hcNerve.{u + 1, u + 1} (UF M)) _⦋0⦌ :=
  constSimplex (O := UF M) (ForgetEnrichment.of SSet.{u + 1} X) 0

/-- The vertex of `X` in `N_hc P`. -/
abbrev xp (X : McfS M) : (LP M) _⦋0⦌ := constSimplex (O := PQ M) (show PQ M from X) 0

/-! ### The composite `e ≫ η` -/

/-- `e ≫ η : ULift 𝓜(X, Y) ⟶ Q D(X, Y)`. -/
abbrev wD (X Y : McfS M) :
    SSet.uliftFunctor.{u + 1, u}.obj (sHom X.obj Y.obj) ⟶ ProperModelDerivedPullback.Qo.obj (dHom (Wc M) X Y) :=
  eHom (Wc M) X Y ≫ η.app (dHom (Wc M) X Y)

/-! ### Strings: the `n`-simplex families of `Ψ` -/

section Strings

variable {n : ℕ} (X : Fin (n + 1) → McfS M)

/-- The string in `P`. -/
abbrev xP : Fin (n + 1) → PQ M := fun i => (show PQ M from X i)

/-- **The `K`-family of `n`-simplices of `Ψ`**: `((φ × 1) ≫ Γ) ≫ Ψ : K ⊗ Δ[n] ⟶ L`. -/
abbrev psiF (D : SimplicialModelFunctionComplex.SimplicialModelData M) {K : SSet.{u + 1}} (φ : K ⟶ AStr (xU X)) :
    K ⊗ Δ[n] ⟶ hcNerve.{u + 1, u + 1} (QCat (HM M)) :=
  (φ ▷ Δ[n]) ≫ Gamma (xU X) ≫ PsiD D

end Strings

end StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
