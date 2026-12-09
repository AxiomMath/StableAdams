module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SmashLaxMonoidal
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.DerivedSmash
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

/-!
# The derived suspension spectrum of based CGWH spaces into the central `p`-local model

Built from the following inputs (universe `0`): the pointed singular functor `singFunctor : PtCGWH ⥤ PointedSSet` with its lax braided structure
`chi`/`eta`, the strong symmetric monoidal free-zero functor `freeSpectrum 0` (`freeZeroMonoidal`), cofibrancy of
free spectra (`free_cof_initial`), Ken Brown for `F₀` (`freeMap_levelW_of_weak`), and the monoidal `p`-local
localization `obPF r : CofSp ⥤ HP r`.

* `fzC : PointedSSet ⥤ CofSp`, the free-zero functor into cofibrant spectra, with **`fzC_monoidal`** (its strong
  monoidal structure, `μ = μ F₀`, `ε = ε F₀`, checked against `freeZeroMonoidal`);
* **`sigmaP r = singFunctor ⋙ fzC ⋙ obPF r : PtCGWH ⥤ HP r`**, `F = L_r F₀ Sing`, lax monoidal as a composite;
  `sigmaP_ε`: its unit map is the unit map of `fzC ⋙ obPF r` followed by the image of `eta`;
* **`sigmaP_map_isIso_of_weak`**: a map whose singular map is a weak equivalence goes to an isomorphism; in particular
  every (cubical) weak equivalence of based CGWH spaces (**`sigmaP_map_isIso_of_cubical`**);
* **`eta_isIso`**: the unit `S⁰ ⟶ Sing S⁰` is an isomorphism, so the unit map
  `𝟙_ (HP r) ⟶ F(S⁰)` of `sigmaP r` is an isomorphism (`sigmaP_ε_isIso`).

Every statement holds for every `r : ℕ` (every prime, including `2`).
-/

open CategoryTheory Limits MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.ConnectiveComplexKTheory.SingularSmash
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit StableAdams.SectionedFibrationClassification.PointedSingularSmash

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison

/-! ### The free-zero functor into cofibrant spectra -/

/-- `F₀` into cofibrant spectra. -/
abbrev fzC : PointedSSet.{0} ⥤ CofSp := ObjectProperty.lift IsCof (freeSpectrum 0) (fun K => free_cof_initial 0 K)

theorem cof_assoc_hom (X Y Z : CofSp) : (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom := rfl
theorem cof_rightUnitor_hom (X : CofSp) : (ρ_ X).hom.hom = (ρ_ X.obj).hom := rfl
theorem cof_leftUnitor_hom (X : CofSp) : (λ_ X).hom.hom = (λ_ X.obj).hom := rfl
theorem cof_whiskerRight_hom {X Y : CofSp} (f : X ⟶ Y) (Z : CofSp) : (f ▷ Z).hom = f.hom ▷ Z.obj := rfl
theorem cof_whiskerLeft_hom (Z : CofSp) {X Y : CofSp} (f : X ⟶ Y) : (Z ◁ f).hom = Z.obj ◁ f.hom := rfl
theorem fzC_map_hom {K L : PointedSSet.{0}} (f : K ⟶ L) : (fzC.map f).hom = (freeSpectrum 0).map f := rfl

abbrev fzMu (K L : PointedSSet.{0}) : fzC.obj K ⊗ fzC.obj L ≅ fzC.obj (K ⊗ L) :=
  IsCof.isoMk (Functor.Monoidal.μIso (freeSpectrum 0) K L)
abbrev fzEps : 𝟙_ CofSp ≅ fzC.obj (𝟙_ PointedSSet.{0}) := IsCof.isoMk (Functor.Monoidal.εIso (freeSpectrum 0))

theorem fzMu_hom (K L : PointedSSet.{0}) : (fzMu K L).hom.hom = Functor.LaxMonoidal.μ (freeSpectrum 0) K L := rfl
theorem fzEps_hom : fzEps.hom.hom = Functor.LaxMonoidal.ε (freeSpectrum 0) := rfl

theorem fz_assoc (K L M : PointedSSet.{0}) :
    (fzMu K L).hom ▷ fzC.obj M ≫ (fzMu (K ⊗ L) M).hom ≫ fzC.map (α_ K L M).hom =
      (α_ (fzC.obj K) (fzC.obj L) (fzC.obj M)).hom ≫ fzC.obj K ◁ (fzMu L M).hom ≫ (fzMu K (L ⊗ M)).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, cof_whiskerRight_hom, cof_whiskerLeft_hom, cof_assoc_hom,
    fzMu_hom, fzC_map_hom]
  have h := Functor.LaxMonoidal.associativity (freeSpectrum 0) K L M
  exact h

theorem fz_left (K : PointedSSet.{0}) :
    (λ_ (fzC.obj K)).hom = fzEps.hom ▷ fzC.obj K ≫ (fzMu (𝟙_ _) K).hom ≫ fzC.map (λ_ K).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, cof_whiskerRight_hom, cof_leftUnitor_hom, fzMu_hom, fzEps_hom,
    fzC_map_hom]
  exact Functor.LaxMonoidal.left_unitality (freeSpectrum 0) K

theorem fz_right (K : PointedSSet.{0}) :
    (ρ_ (fzC.obj K)).hom = fzC.obj K ◁ fzEps.hom ≫ (fzMu K (𝟙_ _)).hom ≫ fzC.map (ρ_ K).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, cof_whiskerLeft_hom, cof_rightUnitor_hom, fzMu_hom, fzEps_hom,
    fzC_map_hom]
  exact Functor.LaxMonoidal.right_unitality (freeSpectrum 0) K

theorem fz_natL {K K' : PointedSSet.{0}} (f : K ⟶ K') (L : PointedSSet.{0}) :
    fzC.map f ▷ fzC.obj L ≫ (fzMu K' L).hom = (fzMu K L).hom ≫ fzC.map (f ▷ L) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, cof_whiskerRight_hom, fzMu_hom, fzC_map_hom]
  exact Functor.LaxMonoidal.μ_natural_left (freeSpectrum 0) f L

theorem fz_natR {L L' : PointedSSet.{0}} (K : PointedSSet.{0}) (f : L ⟶ L') :
    fzC.obj K ◁ fzC.map f ≫ (fzMu K L').hom = (fzMu K L).hom ≫ fzC.map (K ◁ f) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, cof_whiskerLeft_hom, fzMu_hom, fzC_map_hom]
  exact Functor.LaxMonoidal.μ_natural_right (freeSpectrum 0) K f

instance fzC_monoidal : fzC.Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := fzEps
    μIso := fzMu
    μIso_hom_natural_left := fz_natL
    μIso_hom_natural_right := fz_natR
    associativity := fz_assoc
    left_unitality := fz_left
    right_unitality := fz_right }

/-! ### The derived suspension functor -/

variable (r : ℕ)

/-- **The derived suspension spectrum** `F = L_r F₀ Sing : PtCGWH ⥤ HP r`. -/
abbrev sigmaP : PtCGWH.{0} ⥤ HP r := singFunctor ⋙ fzC ⋙ obPF r

theorem sigmaP_ε :
    Functor.LaxMonoidal.ε (sigmaP r) = Functor.LaxMonoidal.ε (fzC ⋙ obPF r) ≫ (fzC ⋙ obPF r).map eta := by
  rw [Functor.LaxMonoidal.comp_ε, singFunctor_ε]
  rfl

instance fzC_obPF_ε_isIso : IsIso (Functor.LaxMonoidal.ε (fzC ⋙ obPF r)) := by
  rw [Functor.LaxMonoidal.comp_ε]
  have : IsIso (Functor.LaxMonoidal.ε (obPF r)) := (Functor.Monoidal.εIso (obPF r)).isIso_hom
  have : IsIso (Functor.LaxMonoidal.ε fzC) := (Functor.Monoidal.εIso fzC).isIso_hom
  infer_instance

instance fzC_obPF_μ_isIso (K L : PointedSSet.{0}) : IsIso (Functor.LaxMonoidal.μ (fzC ⋙ obPF r) K L) := by
  rw [Functor.LaxMonoidal.comp_μ]
  have : IsIso (Functor.LaxMonoidal.μ (obPF r) (fzC.obj K) (fzC.obj L)) :=
    (Functor.Monoidal.μIso (obPF r) _ _).isIso_hom
  have : IsIso (Functor.LaxMonoidal.μ fzC K L) := (Functor.Monoidal.μIso fzC K L).isIso_hom
  infer_instance

/-- `F₀` of a weak equivalence is a `p`-local equivalence of cofibrant spectra. -/
theorem fzC_map_mem {K L : PointedSSet.{0}} (f : K ⟶ L) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right) :
    cofLocW r (fzC.map f) :=
  WOmega_le_WJp r _ (levelW_le_WOmega _ (freeMap_levelW_of_weak 0 f hf))

theorem fzC_obPF_map_isIso {K L : PointedSSet.{0}} (f : K ⟶ L) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right) :
    IsIso ((fzC ⋙ obPF r).map f) :=
  obPF_inverts r _ (fzC_map_mem r f hf)

/-- **Weak invariance.** -/
theorem sigmaP_map_isIso_of_weak {A B : PtCGWH.{0}} (f : A ⟶ B)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singFunctor.map f).right) : IsIso ((sigmaP r).map f) :=
  fzC_obPF_map_isIso r _ hf

/-- **Every weak equivalence of based CGWH spaces goes to an isomorphism.** -/
theorem sigmaP_map_isIso_of_cubical {A B : PtCGWH.{0}} (f : A ⟶ B)
    (hf : StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence (PtCGWH.Hom.toFun f)) : IsIso ((sigmaP r).map f) :=
  sigmaP_map_isIso_of_weak r f
    ((StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).1 (realize_singMap_weak f hf))

/-! ### The unit -/

theorem sphereZero_one_ne_pt : (PtCGWH.one : (𝟙_ PtCGWH.{0} : PtCGWH.{0})) ≠ (𝟙_ PtCGWH.{0} : PtCGWH.{0}).pt := by
  intro h; cases h

theorem singS0_cases (n : SimplexCategoryᵒᵖ) (x : (sing (𝟙_ PtCGWH.{0})).right.obj n) :
    x = (sing (𝟙_ PtCGWH.{0})).point n ∨ x = oneSimplex n := by
  let e := (TopCat.of ((𝟙_ PtCGWH.{0} : PtCGWH.{0}) : Type)).toSSetObjEquiv n
  obtain ⟨t₀⟩ : Nonempty (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) := inferInstance
  have : DiscreteTopology (TopCat.of ((𝟙_ PtCGWH.{0} : PtCGWH.{0}) : Type)) :=
    inferInstanceAs (DiscreteTopology (PUnit.{1} ⊕ PUnit.{1}))
  have hc : ∀ t, e x t = e x t₀ := fun t => PreconnectedSpace.constant inferInstance (e x).continuous
  rcases PtCGWH.sphereZero_cases (e x t₀) with h | h
  · right
    apply e.injective
    ext t; rw [hc, h]; rfl
  · left
    apply e.injective
    ext t; rw [hc, h]; rfl

theorem etaRight_bijective (n : SimplexCategoryᵒᵖ) : Function.Bijective (eta.right.app n) := by
  let e := (TopCat.of ((𝟙_ PtCGWH.{0} : PtCGWH.{0}) : Type)).toSSetObjEquiv n
  obtain ⟨t₀⟩ : Nonempty (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) := inferInstance
  have hne : (sing (𝟙_ PtCGWH.{0})).point n ≠ oneSimplex n := fun h =>
    sphereZero_one_ne_pt (congrArg (fun y => e y t₀) h).symm
  constructor
  · intro s s' hs
    rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl <;>
      rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s' with rfl | rfl
    · rfl
    · exact (hne hs).elim
    · exact (hne hs.symm).elim
    · rfl
  · intro x
    rcases singS0_cases n x with rfl | rfl
    · exact ⟨_, eta_point n⟩
    · exact ⟨_, eta_tensorUnitSimplex n⟩

instance eta_right_isIso : IsIso eta.right := by
  have : ∀ n, IsIso (eta.right.app n) := fun n => (isIso_iff_bijective _).2 (etaRight_bijective n)
  exact NatIso.isIso_of_isIso_app _

/-- **The unit `S⁰ ⟶ Sing S⁰` is an isomorphism.** -/
instance eta_isIso : IsIso eta := by
  have : IsIso ((Under.forget _).map eta) := (inferInstance : IsIso eta.right)
  exact isIso_of_reflects_iso eta (Under.forget _)

instance sigmaP_ε_isIso : IsIso (Functor.LaxMonoidal.ε (sigmaP r)) := by
  rw [sigmaP_ε]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (fzC_obPF_ε_isIso r) (Functor.map_isIso _ _)

end StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison
