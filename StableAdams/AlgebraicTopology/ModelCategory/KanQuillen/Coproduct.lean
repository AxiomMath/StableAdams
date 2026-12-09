module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Coproducts of weak equivalences of simplicial sets

For an arbitrary index type `I` (possibly empty) and Kan–Quillen weak equivalences
`f i : X i ⟶ Y i` (`StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence`: geometric realization is a weak homotopy
equivalence), the componentwise map `Sigma.map f : ∐ X ⟶ ∐ Y` is a weak equivalence. In
particular a coproduct of weakly contractible simplicial sets maps by a weak equivalence to the
discrete simplicial set on `I`.

* Topology: `isWeakHomotopyEquivalence_sigmaMap` — a disjoint union of weak homotopy equivalences
  is one (cubes and the interval are connected, so loops, homotopies and paths stay in a summand).
* Realization: `realizationSigmaHom X : TopCat.of (Σ i, |X i|) ⟶ |∐ X|` is an isomorphism
  (`SSet.toTop` is a left adjoint), natural in the family.
* `isWeakEquivalence_sigmaMap`, the discrete simplicial set `discreteSSet I`, the isomorphism
  `sigmaPtIsoDiscrete I : ∐ (fun _ : I => Δ[0]) ≅ discreteSSet I`, and
  `isWeakEquivalence_sigmaToDiscrete`.
-/

open CategoryTheory Limits Simplicial
open scoped Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open StableAdams.GammaSpaceHomotopyTheory

/-! ### Disjoint unions of weak homotopy equivalences -/

section Top

variable {ι : Type*} {T : ι → Type*} {T' : ι → Type*} [∀ i, TopologicalSpace (T i)]
  [∀ i, TopologicalSpace (T' i)]

/-- The retraction of `Σ j, T j` onto the summand `T i`, collapsing the other summands to `x`. -/
noncomputable def sigmaRetract (i : ι) (x : T i) : C(Σ j, T j, T i) := by
  classical
  exact ⟨fun p => if h : p.1 = i then h ▸ p.2 else x, continuous_sigma fun j => by
    by_cases h : j = i
    · subst h; simpa using continuous_id'
    · simpa [h] using continuous_const⟩

@[simp] lemma sigmaRetract_mk (i : ι) (x y : T i) : sigmaRetract i x ⟨i, y⟩ = y := by
  simp [sigmaRetract]

lemma sigmaRetract_comp_sigmaMk (i : ι) (x : T i) :
    (sigmaRetract i x).comp (ContinuousMap.sigmaMk i) = ContinuousMap.id (T i) := by
  ext y; simp

/-- A continuous map from a preconnected space into a disjoint union which meets the summand `i`
lands in that summand. -/
lemma mem_range_sigmaMk_of_preconnected {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (β : C(Z, Σ j, T j)) (i : ι) (z₀ : Z) (h₀ : β z₀ ∈ Set.range (Sigma.mk i)) (z : Z) :
    β z ∈ Set.range (Sigma.mk i) := by
  have hc : IsClopen (β ⁻¹' Set.range (Sigma.mk i : T i → Σ j, T j)) :=
    isClopen_range_sigmaMk.preimage β.continuous
  rcases isClopen_iff.1 hc with h | h
  · exact absurd (show z₀ ∈ (∅ : Set Z) from h ▸ h₀) (Set.notMem_empty _)
  · exact (show z ∈ β ⁻¹' Set.range (Sigma.mk i) from h ▸ Set.mem_univ z)

lemma sigmaMk_comp_sigmaRetract_comp {Z : Type*} [TopologicalSpace Z] (β : C(Z, Σ j, T j))
    (i : ι) (x : T i) (hβ : ∀ z, β z ∈ Set.range (Sigma.mk i)) :
    (ContinuousMap.sigmaMk i).comp ((sigmaRetract i x).comp β) = β := by
  ext1 z
  obtain ⟨t, ht⟩ := hβ z
  simp [← ht]

/-- The inclusion of a summand is bijective on all homotopy groups `π_N` with `N` nonempty. -/
lemma bijective_homotopyGroupMap_sigmaMk (N : Type*) [Nonempty N] (i : ι) (x : T i) :
    Function.Bijective (homotopyGroupMap N (ContinuousMap.sigmaMk (X := T) i) x) := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    apply Quotient.sound
    have hpq : ContinuousMap.HomotopicRel ((ContinuousMap.sigmaMk i).comp p.1)
        ((ContinuousMap.sigmaMk i).comp q.1) (Cube.boundary N) := Quotient.exact hab
    have := hpq.comp_continuousMap (sigmaRetract i x)
    rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, sigmaRetract_comp_sigmaMk,
      ContinuousMap.id_comp, ContinuousMap.id_comp] at this
    exact this
  · induction b using Quotient.inductionOn with | h β => ?_
    obtain ⟨n⟩ := ‹Nonempty N›
    have hz₀ : (fun _ => 0 : N → unitInterval) ∈ Cube.boundary N := ⟨n, Or.inl rfl⟩
    have hrange : ∀ z, β.1 z ∈ Set.range (Sigma.mk i) :=
      mem_range_sigmaMk_of_preconnected β.1 i _ ⟨x, (β.2 _ hz₀).symm⟩
    let α : Ω^ N (T i) x :=
      ⟨(sigmaRetract i x).comp β.1, fun z hz => by
        change sigmaRetract i x (β.1 z) = x
        rw [β.2 z hz]
        exact sigmaRetract_mk i x x⟩
    refine ⟨Quotient.mk _ α, congrArg _ (Subtype.ext ?_)⟩
    exact sigmaMk_comp_sigmaRetract_comp β.1 i x hrange

/-- The disjoint union of a family of continuous maps. -/
def sigmaMapCM (g : ∀ i, C(T i, T' i)) : C(Σ i, T i, Σ i, T' i) :=
  ⟨_root_.Sigma.map id fun i => g i, Continuous.sigma_map fun i => (g i).continuous⟩

@[simp] lemma sigmaMapCM_mk (g : ∀ i, C(T i, T' i)) (i : ι) (x : T i) :
    sigmaMapCM g ⟨i, x⟩ = ⟨i, g i x⟩ := rfl

/-- **A disjoint union of weak homotopy equivalences is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_sigmaMap (g : ∀ i, C(T i, T' i))
    (hg : ∀ i, IsWeakHomotopyEquivalence (g i)) : IsWeakHomotopyEquivalence (sigmaMapCM g) := by
  refine ⟨⟨fun a b hab => ?_, fun b => ?_⟩, fun n p => ?_⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    obtain ⟨i, a⟩ := a
    obtain ⟨j, b⟩ := b
    have hj : Joined (⟨i, g i a⟩ : Σ k, T' k) ⟨j, g j b⟩ := Quotient.exact hab
    obtain ⟨γ⟩ := hj
    have hmem := mem_range_sigmaMk_of_preconnected (T := T') γ.toContinuousMap i 0
      ⟨g i a, γ.source.symm⟩ 1
    have h1 : (γ.toContinuousMap 1 : Σ k, T' k) = ⟨j, g j b⟩ := γ.target
    rw [h1] at hmem
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨rfl, -⟩ := Sigma.mk.inj ht
    have h2 : Joined (g i a) (g i b) := by
      have := (show Joined _ _ from ⟨γ⟩).map (sigmaRetract i (g i a)).continuous
      simpa using this
    have h3 : zerothMap (g i) (.mk a) = zerothMap (g i) (.mk b) := ZerothHomotopy.sound h2.somePath
    have h4 := congrArg (zerothMap (ContinuousMap.sigmaMk (X := T) i)) ((hg i).1.injective h3)
    simpa using h4
  · induction b with | mk b => ?_
    obtain ⟨i, y⟩ := b
    obtain ⟨a, ha⟩ := (hg i).1.surjective (.mk y)
    refine ⟨zerothMap (ContinuousMap.sigmaMk (X := T) i) a, ?_⟩
    induction a with | mk a => ?_
    have := congrArg (zerothMap (ContinuousMap.sigmaMk (X := T') i)) ha
    simpa using this
  · obtain ⟨i, x⟩ := p
    have hcomm : homotopyGroupMap (Fin (n + 1)) (sigmaMapCM g) ⟨i, x⟩ ∘
        homotopyGroupMap (Fin (n + 1)) (ContinuousMap.sigmaMk (X := T) i) x =
        homotopyGroupMap (Fin (n + 1)) (ContinuousMap.sigmaMk (X := T') i) (g i x) ∘
          homotopyGroupMap (Fin (n + 1)) (g i) x := by
      funext a
      induction a using Quotient.inductionOn
      rfl
    have hr : Function.Bijective
        (homotopyGroupMap (Fin (n + 1)) (ContinuousMap.sigmaMk (X := T') i) (g i x) ∘
          homotopyGroupMap (Fin (n + 1)) (g i) x) :=
      (bijective_homotopyGroupMap_sigmaMk _ i (g i x)).comp ((hg i).2 n x)
    rw [← hcomm] at hr
    exact (Function.Bijective.of_comp_iff _ (bijective_homotopyGroupMap_sigmaMk _ i x)).1 hr

end Top

/-! ### Realization of a coproduct -/

section Realization

variable {I : Type u}

/-- The comparison `Σ i, |X i| → |∐ X|`, sending `⟨i, x⟩` to the realized summand inclusion. -/
noncomputable def realizationSigmaHom (X : I → SSet.{u}) :
    TopCat.of (Σ i, SSet.toTop.obj (X i)) ⟶ SSet.toTop.obj (∐ X) :=
  (TopCat.sigmaIsoSigma.{u, u} fun i => SSet.toTop.obj (X i)).inv ≫ sigmaComparison SSet.toTop X

instance (X : I → SSet.{u}) : IsIso (realizationSigmaHom X) := by
  unfold realizationSigmaHom; infer_instance

lemma realizationSigmaHom_apply (X : I → SSet.{u}) (i : I) (x : SSet.toTop.obj (X i)) :
    realizationSigmaHom X ⟨i, x⟩ = SSet.toTop.map (Sigma.ι X i) x := by
  rw [realizationSigmaHom, ConcreteCategory.comp_apply, TopCat.sigmaIsoSigma_inv_apply,
    ← ConcreteCategory.comp_apply, ι_comp_sigmaComparison]

/-- Naturality: the realization of `Sigma.map f` is the disjoint union of the realized maps. -/
lemma realizationSigmaHom_comp_map {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i) :
    realizationSigmaHom X ≫ SSet.toTop.map (Limits.Sigma.map f) =
      TopCat.ofHom (sigmaMapCM fun i => (SSet.toTop.map (f i)).hom) ≫ realizationSigmaHom Y := by
  ext ⟨i, x⟩
  change SSet.toTop.map (Limits.Sigma.map f) (realizationSigmaHom X ⟨i, x⟩) =
    realizationSigmaHom Y ⟨i, SSet.toTop.map (f i) x⟩
  rw [realizationSigmaHom_apply, realizationSigmaHom_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, Sigma.ι_map, Functor.map_comp, ConcreteCategory.comp_apply]

lemma isWeakHomotopyEquivalence_of_isIso {A B : TopCat.{u}} (φ : A ⟶ B) [IsIso φ] :
    IsWeakHomotopyEquivalence φ.hom :=
  IsWeakHomotopyEquivalence.of_homeomorph (TopCat.homeoOfIso (asIso φ))

end Realization

/-! ### Coproducts of weak equivalences -/

section Coproduct

variable {I : Type u}

/-- **Coproducts of Kan–Quillen weak equivalences are weak equivalences**, for an arbitrary
(possibly empty) index type. -/
theorem isWeakEquivalence_sigmaMap {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, SSetW.IsWeakEquivalence (f i)) : SSetW.IsWeakEquivalence (Limits.Sigma.map f) := by
  have h : SSet.toTop.map (Limits.Sigma.map f) = inv (realizationSigmaHom X) ≫
      TopCat.ofHom (sigmaMapCM fun i => (SSet.toTop.map (f i)).hom) ≫ realizationSigmaHom Y := by
    rw [IsIso.eq_inv_comp, realizationSigmaHom_comp_map]
  unfold SSetW.IsWeakEquivalence
  rw [h, TopCat.hom_comp, TopCat.hom_comp, TopCat.hom_ofHom]
  exact ((isWeakHomotopyEquivalence_of_isIso _).comp
    (isWeakHomotopyEquivalence_sigmaMap _ hf)).comp (isWeakHomotopyEquivalence_of_isIso _)

/-! ### The degreewise tagged union -/

/-- The degreewise tagged union of a family of simplicial sets: `n ↦ Σ i, (X i)_n`. -/
def sigmaSSet (X : I → SSet.{u}) : SSet.{u} where
  obj n := Σ i, (X i).obj n
  map φ := ↾fun p => ⟨p.1, (X p.1).map φ p.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ => by
    change (⟨i, (X i).map (𝟙 n) x⟩ : Σ i, (X i).obj n) = ⟨i, x⟩
    simp
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun ⟨i, x⟩ => by
    change (⟨i, (X i).map (φ ≫ ψ) x⟩ : Σ i, (X i).obj _) = ⟨i, (X i).map ψ ((X i).map φ x)⟩
    simp

/-- The inclusion of the `i`-th summand into the degreewise tagged union. -/
def sigmaSSetι (X : I → SSet.{u}) (i : I) : X i ⟶ sigmaSSet X where
  app _ := ↾fun x => ⟨i, x⟩

/-- The degreewise tagged union is a coproduct in `SSet`. -/
def sigmaSSetIsColimit (X : I → SSet.{u}) : IsColimit (Cofan.mk (sigmaSSet X) (sigmaSSetι X)) :=
  Cofan.IsColimit.mk _
    (fun t =>
      { app := fun n => ↾fun p : (sigmaSSet X).obj n => (t.inj p.1).app n p.2
        naturality := fun n m φ => by
          ext ⟨i, x⟩
          exact NatTrans.naturality_apply (t.inj i) φ x })
    (fun t j => by ext n x; rfl)
    (fun t m hm => by
      ext n ⟨i, x⟩
      change m.app n ((sigmaSSetι X i).app n x) = (t.inj i).app n x
      rw [← hm i]
      rfl)

/-- The categorical coproduct is the degreewise tagged union. -/
noncomputable def sigmaIsoSigmaSSet (X : I → SSet.{u}) : ∐ X ≅ sigmaSSet X :=
  (colimit.isColimit _).coconePointUniqueUpToIso (sigmaSSetIsColimit X)

@[reassoc (attr := simp)]
lemma ι_sigmaIsoSigmaSSet_hom (X : I → SSet.{u}) (i : I) :
    Sigma.ι X i ≫ (sigmaIsoSigmaSSet X).hom = sigmaSSetι X i :=
  colimit.comp_coconePointUniqueUpToIso_hom (sigmaSSetIsColimit X) ⟨i⟩

/-- The componentwise map of degreewise tagged unions, `⟨i, x⟩ ↦ ⟨i, f i x⟩`. -/
def sigmaSSetMap {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i) : sigmaSSet X ⟶ sigmaSSet Y where
  app n := ↾fun p => ⟨p.1, (f p.1).app n p.2⟩
  naturality n m φ := by
    ext ⟨i, x⟩
    change (⟨i, (f i).app m ((X i).map φ x)⟩ : (sigmaSSet Y).obj m) =
      ⟨i, (Y i).map φ ((f i).app n x)⟩
    rw [NatTrans.naturality_apply]

lemma sigmaSSetMap_eq {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i) :
    sigmaSSetMap f = (sigmaIsoSigmaSSet X).inv ≫ Limits.Sigma.map f ≫ (sigmaIsoSigmaSSet Y).hom := by
  rw [Iso.eq_inv_comp]
  ext i : 1
  rw [ι_sigmaIsoSigmaSSet_hom_assoc, Sigma.ι_map_assoc, ι_sigmaIsoSigmaSSet_hom]
  rfl

/-- **The degreewise version**: the componentwise map of degreewise tagged unions of weak
equivalences is a weak equivalence. -/
theorem isWeakEquivalence_sigmaSSetMap {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, SSetW.IsWeakEquivalence (f i)) : SSetW.IsWeakEquivalence (sigmaSSetMap f) := by
  rw [sigmaSSetMap_eq]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_sigmaMap f hf).comp (SSetW.isWeakEquivalence_of_isIso _))

/-! ### The discrete simplicial set and weakly contractible summands -/

/-- The discrete (constant) simplicial set on a type `I`. -/
abbrev discreteSSet (I : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I

/-- The vertex `i` of the discrete simplicial set, as a map from `Δ[0]`. -/
def discretePt (i : I) : (Δ[0] : SSet.{u}) ⟶ discreteSSet I where
  app _ := ↾fun _ => i

instance (n : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj n) :=
  ⟨fun a b => SSet.stdSimplex.objEquiv.injective (by ext; simp)⟩

/-- `discreteSSet I` is the coproduct of `I` copies of `Δ[0]`. -/
noncomputable def discreteCofanIsColimit (I : Type u) :
    IsColimit (Cofan.mk (discreteSSet I) (fun i : I => discretePt (I := I) i)) :=
  Cofan.IsColimit.mk _
    (fun t =>
      { app := fun n => ↾fun k : I =>
          (t.inj k).app n ((SSet.stdSimplex.isTerminalObj₀.from (discreteSSet I)).app n k)
        naturality := fun n m φ => by
          ext k
          change (t.inj k).app m _ = t.pt.map φ ((t.inj k).app n _)
          rw [← NatTrans.naturality_apply]
          congr 1 })
    (fun t j => by
      ext n y
      change (t.inj j).app n _ = (t.inj j).app n y
      congr 1
      exact Subsingleton.elim _ _)
    (fun t m hm => by
      ext n k
      change m.app n k = (t.inj k).app n _
      rw [← hm k]
      rfl)

/-- `∐ (fun _ : I => Δ[0]) ≅ discreteSSet I`. -/
noncomputable def sigmaPtIsoDiscrete (I : Type u) :
    ∐ (fun _ : I => (Δ[0] : SSet.{u})) ≅ discreteSSet I :=
  (colimit.isColimit _).coconePointUniqueUpToIso (discreteCofanIsColimit I)

@[reassoc (attr := simp)]
lemma ι_sigmaPtIsoDiscrete_hom (i : I) :
    Sigma.ι (fun _ : I => (Δ[0] : SSet.{u})) i ≫ (sigmaPtIsoDiscrete I).hom = discretePt i :=
  colimit.comp_coconePointUniqueUpToIso_hom (discreteCofanIsColimit I) ⟨i⟩

/-- A simplicial set is weakly contractible when its map to the terminal object `Δ[0]` is a
weak equivalence. -/
def IsWeaklyContractible (X : SSet.{u}) : Prop :=
  SSetW.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from X)

/-- The map `∐ X ⟶ discreteSSet I` sending the `i`-th summand to the vertex `i`. -/
noncomputable def sigmaToDiscrete (X : I → SSet.{u}) : ∐ X ⟶ discreteSSet I :=
  Sigma.desc fun i => SSet.stdSimplex.isTerminalObj₀.from (X i) ≫ discretePt i

@[reassoc (attr := simp)]
lemma ι_sigmaToDiscrete (X : I → SSet.{u}) (i : I) :
    Sigma.ι X i ≫ sigmaToDiscrete X = SSet.stdSimplex.isTerminalObj₀.from (X i) ≫ discretePt i :=
  Sigma.ι_desc _ _

lemma sigmaToDiscrete_eq (X : I → SSet.{u}) :
    sigmaToDiscrete X =
      Limits.Sigma.map (fun i => SSet.stdSimplex.isTerminalObj₀.from (X i)) ≫
        (sigmaPtIsoDiscrete I).hom := by
  ext i : 1
  simp [Sigma.ι_map_assoc]

/-- **A coproduct of weakly contractible simplicial sets maps by a weak equivalence to the
discrete simplicial set on the index type.** -/
theorem isWeakEquivalence_sigmaToDiscrete {X : I → SSet.{u}}
    (hX : ∀ i, IsWeaklyContractible (X i)) : SSetW.IsWeakEquivalence (sigmaToDiscrete X) := by
  rw [sigmaToDiscrete_eq]
  exact (isWeakEquivalence_sigmaMap _ hX).comp (SSetW.isWeakEquivalence_of_isIso _)

end Coproduct

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
