module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.DiagonalSourceTriangle
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.SimplicialComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.CoreTestTwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Ψ` with an exact ordinary source triangle

Generic `M`, `D`.

* `nerveToCoherent_injective`: the canonical map `N(C) ⟶ N_hc(C)` of a simplicial category is
  injective on simplices (a chain is recovered from the vertices `eHomEquiv (x_{i ≤ j})` of its
  strictly composed coherent simplex);
* `iN M = N(uOf) ≫ (N UF ⟶ N_hc UF) : N(𝓜_cf) ⟶ N_hc(ULift 𝓜_cf)` is a **monomorphism**;
* `LamD' D`: a lift of `N_hc(η) ≫ N_hc(Q e)` along the trivial fibration `N_hc(pQ)` **relative to
  `iN`**, with prescribed value `ℓ_cf ≫ N_hc(pS)` on the ordinary nerve;
* **`PsiD' D = LamD' D ≫ N_hc(pA) ≫ N_hc(Q H(I))`**, a map of simplicial sets satisfying the
  ordinary source triangle **strictly**: `iN ≫ Ψ' = N(I) ≫ ℓ` (`psiD'_source`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonSourceTriangle

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
  StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CET StableAdams.SectionedFibrationClassification.FreeChain

/-! ### `N(C) ⟶ N_hc(C)` is injective -/

section Inj

/-- Maps out of the monoidal unit are determined by their value on the vertex. -/
lemma unit_hom_ext {Z : SSet.{v}} (φ ψ : 𝟙_ SSet.{v} ⟶ Z)
    (h : φ.app (op ⦋0⦌) PUnit.unit = ψ.app (op ⦋0⦌) PUnit.unit) : φ = ψ :=
  (SSet.unitHomEquiv Z).injective h

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

lemma eHomEquiv_heq {a a' b b' : C} (ha : a = a') (hb : b = b') (f : a ⟶ b) (g : a' ⟶ b')
    {K : SSet.{v}} (s : K _⦋0⦌)
    (h : HEq (toUnit K ≫ eHomEquiv SSet.{v} f) (toUnit K ≫ eHomEquiv SSet.{v} g)) :
    HEq f g := by
  subst ha hb
  have e := congrArg (fun φ => φ.app (op ⦋0⦌) s) (eq_of_heq h)
  exact heq_of_eq ((eHomEquiv SSet.{v}).injective (unit_hom_ext _ _ e))

/-- The interval path `[i, j]` of the simplicial thickening, a vertex of its hom. -/
def ivl {n : ℕ} (i j : ULift.{v} (Fin (n + 1))) (h : i ≤ j) :
    (sHom (SimplicialThickening.mk i) (SimplicialThickening.mk j) : SSet.{v}) _⦋0⦌ :=
  nerveEquiv.symm
    (show SimplicialThickening.mk i ⟶ SimplicialThickening.mk j from
      { I := Set.Icc i j
        left := ⟨le_refl _, h⟩
        right := ⟨h, le_refl _⟩
        left_le := fun _ hk => hk.1
        le_right := fun _ hk => hk.2 })

variable (C) in
/-- **`N(C) ⟶ N_hc(C)` is injective on simplices.** -/
theorem nerveToCoherent_injective (n : ℕ) :
    Function.Injective ((MappingComplexComponents.nerveToCoherent C).app (op ⦋n⦌)) := by
  intro x y h
  have hobj : ∀ i, x.obj i = y.obj i := fun i =>
    congrArg (fun F => EnrichedFunctor.obj F (SimplicialThickening.mk (ULift.up i))) h
  refine Functor.hext hobj fun i j f => ?_
  have hle : (ULift.up i : ULift.{v} (Fin (n + 1))) ≤ ULift.up j := show i ≤ j from leOfHom f
  have hm := congr_arg_heq (fun F => EnrichedFunctor.map F (SimplicialThickening.mk (ULift.up i))
    (SimplicialThickening.mk (ULift.up j))) h
  simp only at hm
  rw [MappingComplexComponents.nerveToCoherent_map x hle, MappingComplexComponents.nerveToCoherent_map y hle] at hm
  have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  rw [hf]
  exact eHomEquiv_heq (hobj i) (hobj j) _ _ (ivl _ _ hle) hm

end Inj

/-! ### `iN` is a monomorphism -/

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]

lemma uOf_map_injective {X Y : McfS M} (f g : X ⟶ Y) (h : (uOf M).map f = (uOf M).map g) : f = g := by
  have h1 : uPt f = uPt g := by
    exact h
  have h2 := congrArg (fun φ => (φ.app (op ⦋0⦌) PUnit.unit).down) h1
  exact (eHomEquiv SSet.{u}).injective (unit_hom_ext _ _ h2)

lemma nerveG_uOf_injective (n : ℕ) :
    Function.Injective ((nerveG (uOf M)).app (op ⦋n⦌)) := by
  intro x y h
  have h' : x ⋙ uOf M = y ⋙ uOf M := h
  have hobj : ∀ i, x.obj i = y.obj i := fun i =>
    congrArg (fun F : Fin (n + 1) ⥤ UF M => F.obj i) h'
  refine Functor.hext hobj fun i j f => ?_
  have hm := congr_arg_heq (fun F : Fin (n + 1) ⥤ UF M => F.map f) h'
  change HEq ((uOf M).map (x.map f)) ((uOf M).map (y.map f)) at hm
  revert hm
  generalize x.map f = a
  generalize y.map f = b
  revert a b
  rw [hobj i, hobj j]
  intro a b hm
  exact heq_of_eq (uOf_map_injective a b (eq_of_heq hm))

variable (M) in
/-- `iN : N(𝓜_cf) ⟶ N_hc(ULift 𝓜_cf)`. -/
abbrev iN : nerve (McfS M) ⟶ hcNerve.{u + 1, u + 1} (UF M) :=
  nerveG (uOf M) ≫ MappingComplexComponents.nerveToCoherent (UF M)

/-- **`iN` is a monomorphism.** -/
instance iN_mono : Mono (iN M) := by
  have : ∀ n, Mono ((iN M).app n) := fun n => (mono_iff_injective _).2 (by
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with
    | _ n => exact (nerveToCoherent_injective (UF M) n).comp (nerveG_uOf_injective n))
  exact NatTrans.mono_of_mono_app _

/-! ### The relative lift -/

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] (D : SimplicialModelFunctionComplex.SimplicialModelData M)

lemma sq_source :
    (ellC M ≫ DiscreteHc.hcMap (pS (qaF M))) ≫ hcPQ M = iN M ≫ Fd M := by
  have h2 : (ellC M ≫ DiscreteHc.hcMap (pS (qaF M))) ≫ hcPQ M = ellC M ≫ DiscreteHc.hcMap (qaF M) :=
    (Category.assoc _ _ _).trans (congrArg (ellC M ≫ ·) (hcMap_pS_pQ (qaF M)))
  exact h2.trans ((d_source_triangle M).trans (Category.assoc _ _ _).symm)

include D in
lemma exists_LamD' :
    ∃ Λ : hcNerve.{u + 1, u + 1} (UF M) ⟶ LP M,
      iN M ≫ Λ = ellC M ≫ DiscreteHc.hcMap (pS (qaF M)) ∧ Λ ≫ hcPQ M = Fd M := by
  have : HasLiftingProperty (iN M) (hcPQ M) := hcPQ_rlp D _ (monomorphisms.infer_property _)
  have sq : CommSq (ellC M ≫ DiscreteHc.hcMap (pS (qaF M))) (iN M) (hcPQ M) (Fd M) := ⟨sq_source⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- **The relative lift `Λ'`**: `Λ' ≫ N_hc(pQ) = N_hc(η) ≫ N_hc(Q e)` and `iN ≫ Λ' = ℓ_cf ≫ N_hc(pS)`. -/
def LamD' : hcNerve.{u + 1, u + 1} (UF M) ⟶ LP M := (exists_LamD' D).choose

theorem LamD'_source : iN M ≫ LamD' D = ellC M ≫ DiscreteHc.hcMap (pS (qaF M)) :=
  (exists_LamD' D).choose_spec.1

theorem LamD'_fac : LamD' D ≫ hcPQ M = Fd M := (exists_LamD' D).choose_spec.2

/-- **`Ψ' = Λ' ≫ N_hc(pA) ≫ N_hc(Q H(I))`.** -/
def PsiD' : hcNerve.{u + 1, u + 1} (UF M) ⟶ hcNerve.{u + 1, u + 1} (QCat (HM M)) :=
  LamD' D ≫ hcPA M ≫ DiscreteHc.hcMap (qIota M)

/-- **The ordinary source triangle, strictly**: `N(uOf) ≫ (N UF ⟶ N_hc UF) ≫ Ψ' = N(I) ≫ ℓ`. -/
theorem psiD'_source :
    nerveG (uOf M) ≫ MappingComplexComponents.nerveToCoherent (UF M) ≫ PsiD' D = nerveI M ≫ ellM M := by
  have e : iN M ≫ PsiD' D = ellC M ≫ DiscreteHc.hcMap (qIota M) :=
    calc iN M ≫ PsiD' D = (iN M ≫ LamD' D) ≫ hcPA M ≫ DiscreteHc.hcMap (qIota M) :=
          (Category.assoc _ _ _).symm
      _ = (ellC M ≫ DiscreteHc.hcMap (pS (qaF M))) ≫ hcPA M ≫ DiscreteHc.hcMap (qIota M) :=
          congrArg (· ≫ hcPA M ≫ DiscreteHc.hcMap (qIota M)) (LamD'_source D)
      _ = ellC M ≫ (DiscreteHc.hcMap (pS (qaF M)) ≫ hcPA M) ≫ DiscreteHc.hcMap (qIota M) :=
          (Category.assoc _ _ _).trans (congrArg (ellC M ≫ ·) (Category.assoc _ _ _).symm)
      _ = ellC M ≫ DiscreteHc.hcMap (qIota M) :=
          (congrArg (fun t => ellC M ≫ t ≫ DiscreteHc.hcMap (qIota M)) (hcMap_pS_pA (qaF M))).trans
            (congrArg (ellC M ≫ ·) (Category.id_comp _))
  exact (Category.assoc _ _ _).symm.trans (e.trans (source_triangle M).symm)

end StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonSourceTriangle
