module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology

@[expose] public section

/-!
# Normalized relative chains of simplicial pairs

For a monomorphism `i : A ⟶ X` of simplicial sets, `nPairSC R i` is the short exact sequence
`0 ⟶ N(A) ⟶ N(X) ⟶ N(X)/N(A) ⟶ 0` of normalized chain complexes, the quotient being the
categorical cokernel.

* `quasiIso_normalizedChainComplexMap`: a map inducing isomorphisms on (unnormalized) simplicial
  homology `SSet.homologyMap` induces a quasi-isomorphism of normalized chains;
* `nPairMap`, `quasiIso_nPairMap_τ₃`: a commutative square of pairs whose two components are
  normalized quasi-isomorphisms induces a quasi-isomorphism of normalized relative chains
  (five lemma).
-/

open CategoryTheory Limits Opposite

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable (R : Type u) [CommRing R]

/-- A map of simplicial sets which is an isomorphism on simplicial homology in every degree
induces a quasi-isomorphism of normalized chain complexes. -/
theorem quasiIso_normalizedChainComplexMap {A B : SSet.{u}} (f : A ⟶ B)
    (h : ∀ n, IsIso (SSet.homologyMap f (ModuleCat.of R R) n)) :
    QuasiIso (normalizedChainComplexMap f (ModuleCat.of R R)) := by
  have hC : QuasiIso (chainComplexMap f (ModuleCat.of R R)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact h n
  have : QuasiIso (A.toNormalizedChainComplex (ModuleCat.of R R) ≫
      normalizedChainComplexMap f (ModuleCat.of R R)) := by
    rw [toNormalizedChainComplex_normalizedChainComplexMap]
    infer_instance
  exact (quasiIso_iff_comp_left _ _).1 this

/-- An isomorphism of simplicial sets induces a quasi-isomorphism of normalized chains. -/
instance quasiIso_normalizedChainComplexMap_of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    QuasiIso (normalizedChainComplexMap f (ModuleCat.of R R)) := by
  have : IsIso ((normalizedChainComplexFunctorObj (ModuleCat.of R R)).map f) :=
    Functor.map_isIso _ f
  exact (inferInstance : QuasiIso ((normalizedChainComplexFunctorObj (ModuleCat.of R R)).map f))

/-- The normalized chains of a pair `i : A ⟶ X`: `N(A) ⟶ N(X) ⟶ N(X)/N(A)`. -/
noncomputable abbrev nPairSC {A X : SSet.{u}} (i : A ⟶ X) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (normalizedChainComplexMap i (ModuleCat.of R R)) (cokernel.π _)
    (cokernel.condition _)

/-- The normalized relative chains `N(X)/N(A)`. -/
noncomputable abbrev nRel {A X : SSet.{u}} (i : A ⟶ X) : ChainComplex (ModuleCat.{u} R) ℕ :=
  cokernel (normalizedChainComplexMap i (ModuleCat.of R R))

theorem nPairSC_shortExact {A X : SSet.{u}} (i : A ⟶ X) [Mono i] : (nPairSC R i).ShortExact :=
  ShortComplex.ShortExact.mk' ((nPairSC R i).exact_of_g_is_cokernel (cokernelIsCokernel _))
    (HomologicalComplex.mono_of_mono_f _ fun b => (ModuleCat.mono_iff_injective _).2
      (normalizedChainComplexMap_f_injective_of_mono R i b))
    (by dsimp [nPairSC]; infer_instance)

/-- In each degree the quotient map onto the normalized relative chains is surjective. -/
theorem nRel_π_surjective {A X : SSet.{u}} (i : A ⟶ X) [Mono i] (n : ℕ) :
    Function.Surjective ((cokernel.π (normalizedChainComplexMap i (ModuleCat.of R R))).f n).hom := by
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 (nPairSC_shortExact R i) n
  have := h.epi_g
  exact (ModuleCat.epi_iff_surjective _).1 this

/-- In each degree the kernel of the quotient map is the image of `N(A)`. -/
theorem nRel_π_eq_zero_iff {A X : SSet.{u}} (i : A ⟶ X) [Mono i] (n : ℕ)
    (c : (X.normalizedChainComplex (ModuleCat.of R R)).X n) :
    ((cokernel.π (normalizedChainComplexMap i (ModuleCat.of R R))).f n).hom c = 0 ↔
      c ∈ LinearMap.range ((normalizedChainComplexMap i (ModuleCat.of R R)).f n).hom := by
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 (nPairSC_shortExact R i) n
  have hex := (ShortComplex.moduleCat_exact_iff _).1 h.exact
  constructor
  · intro hc
    obtain ⟨d, hd⟩ := hex c hc
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    have := congrArg (fun g => ModuleCat.Hom.hom g d)
      (congrArg (fun φ => HomologicalComplex.Hom.f φ n)
        (cokernel.condition (normalizedChainComplexMap i (ModuleCat.of R R))))
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp,
      LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact this

variable {R}

/-- The map of normalized pair sequences induced by a commutative square. -/
noncomputable def nPairMap {A X B Y : SSet.{u}} (i : A ⟶ X) (j : B ⟶ Y) (g : A ⟶ B) (f : X ⟶ Y)
    (w : g ≫ j = i ≫ f) : nPairSC R i ⟶ nPairSC R j where
  τ₁ := normalizedChainComplexMap g (ModuleCat.of R R)
  τ₂ := normalizedChainComplexMap f (ModuleCat.of R R)
  τ₃ := cokernel.map _ _ (normalizedChainComplexMap g (ModuleCat.of R R))
    (normalizedChainComplexMap f (ModuleCat.of R R))
    (by rw [← normalizedChainComplexMap_comp', ← normalizedChainComplexMap_comp', w])
  comm₁₂ := by
    dsimp
    rw [← normalizedChainComplexMap_comp', ← normalizedChainComplexMap_comp', w]
  comm₂₃ := (cokernel.π_desc _ _ _).symm

/-- **Relative five lemma for normalized chains.** -/
theorem quasiIso_nPairMap_τ₃ {A X B Y : SSet.{u}} (i : A ⟶ X) [Mono i] (j : B ⟶ Y) [Mono j]
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ j = i ≫ f)
    (hg : QuasiIso (normalizedChainComplexMap g (ModuleCat.of R R)))
    (hf : QuasiIso (normalizedChainComplexMap f (ModuleCat.of R R))) :
    QuasiIso (nPairMap (R := R) i j g f w).τ₃ :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (nPairMap i j g f w)
    (nPairSC_shortExact R i) (nPairSC_shortExact R j) hg hf

@[reassoc (attr := simp)]
lemma π_nPairMap_τ₃ {A X B Y : SSet.{u}} (i : A ⟶ X) (j : B ⟶ Y) (g : A ⟶ B) (f : X ⟶ Y)
    (w : g ≫ j = i ≫ f) :
    (nPairSC R i).g ≫ (nPairMap (R := R) i j g f w).τ₃ =
      normalizedChainComplexMap f (ModuleCat.of R R) ≫ (nPairSC R j).g :=
  (nPairMap (R := R) i j g f w).comm₂₃.symm

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
