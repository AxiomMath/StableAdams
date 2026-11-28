module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GeneralLinear
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WeakEquivalence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryInclusionLevelwise
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Summands of a weak map of coproducts are weak; fibrewise weakness of the unitary inclusion

Generic converse of the simplicial coproduct results:

* **`isWeakHomotopyEquivalence_of_sigmaMap`**: if the disjoint union `Σ g` of continuous maps is a weak homotopy
  equivalence, so is every `g i` (paths, cubes and cube homotopies stay in a summand;
  `bijective_homotopyGroupMap_sigmaMk`, `sigmaRetract`, `mem_range_sigmaMk_of_preconnected`);
* **`isWeakEquivalence_of_sigmaMap`** (categorical `∐`), **`isWeakEquivalence_of_sigmaMapSS`** (the explicit
  `TwoSidedGrothendieckInvariance.FixedObj.SigmaSS`): a weak map of simplicial coproducts over a fixed index is weak on every summand;
* **`fibHom_weak_of_weak`**: a rank-preserving map of rank-graded Γ-spaces that is weak at `X` is weak on every rank
  fibre at `X` (`fibSigmaIso`);
* **`fibHom_inclΓ_weak`**: the unitary inclusion `inclΓ : KGeom ⟶ BGLnat` is a weak equivalence on every
  rank fibre (`isLevelWeakEquivalence_inclΓ`); hence **`klToBl_levelWeak`**: the localized unitary
  comparison `KLoc L ⟶ BLoc L` is a levelwise weak equivalence as soon as `L` preserves weak equivalences.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj StableAdams.ConnectiveComplexKTheory.KGeom

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

section Top

variable {ι : Type*} {T : ι → Type*} {T' : ι → Type*} [∀ i, TopologicalSpace (T i)]
  [∀ i, TopologicalSpace (T' i)]

/-- Joined points of a disjoint union lie in one summand, and are joined there. -/
lemma joined_sigma {i j : ι} {a : T i} {b : T j} (h : Joined (⟨i, a⟩ : Σ k, T k) ⟨j, b⟩) :
    ∃ e : i = j, Joined (e ▸ a) b := by
  obtain ⟨γ⟩ := h
  have hmem := mem_range_sigmaMk_of_preconnected (T := T) γ.toContinuousMap i 0 ⟨a, γ.source.symm⟩ 1
  have h1 : (γ.toContinuousMap 1 : Σ k, T k) = ⟨j, b⟩ := γ.target
  rw [h1] at hmem
  obtain ⟨t, ht⟩ := hmem
  obtain ⟨rfl, -⟩ := Sigma.mk.inj ht
  refine ⟨rfl, ?_⟩
  have := (show Joined _ _ from ⟨γ⟩).map (sigmaRetract i a).continuous
  simpa using this

/-- **The summands of a weak homotopy equivalence of disjoint unions are weak homotopy equivalences.** -/
theorem isWeakHomotopyEquivalence_of_sigmaMap (g : ∀ i, C(T i, T' i))
    (hg : IsWeakHomotopyEquivalence (sigmaMapCM g)) (i : ι) : IsWeakHomotopyEquivalence (g i) := by
  refine ⟨⟨fun a b hab => ?_, fun b => ?_⟩, fun n x => ?_⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    have h1 := congrArg (zerothMap (ContinuousMap.sigmaMk (X := T') i)) hab
    simp only [zerothMap_mk] at h1
    have h2 : zerothMap (sigmaMapCM g) (.mk ⟨i, a⟩) = zerothMap (sigmaMapCM g) (.mk ⟨i, b⟩) := by
      simpa using h1
    have h3 : Joined (⟨i, a⟩ : Σ k, T k) ⟨i, b⟩ := Quotient.exact (hg.1.injective h2)
    obtain ⟨e, h4⟩ := joined_sigma h3
    exact ZerothHomotopy.sound h4.somePath
  · induction b with | mk y => ?_
    obtain ⟨c, hc⟩ := hg.1.surjective (.mk ⟨i, y⟩)
    induction c with | mk c => ?_
    obtain ⟨j, x⟩ := c
    have hj : Joined (⟨j, g j x⟩ : Σ k, T' k) ⟨i, y⟩ := Quotient.exact hc
    obtain ⟨rfl, h⟩ := joined_sigma hj
    exact ⟨.mk x, by simpa using ZerothHomotopy.sound h.somePath⟩
  · have hcomm : homotopyGroupMap (Fin (n + 1)) (sigmaMapCM g) ⟨i, x⟩ ∘
        homotopyGroupMap (Fin (n + 1)) (ContinuousMap.sigmaMk (X := T) i) x =
        homotopyGroupMap (Fin (n + 1)) (ContinuousMap.sigmaMk (X := T') i) (g i x) ∘
          homotopyGroupMap (Fin (n + 1)) (g i) x := by
      funext a
      induction a using Quotient.inductionOn
      rfl
    have hl : Function.Bijective (homotopyGroupMap (Fin (n + 1)) (sigmaMapCM g) ⟨i, x⟩ ∘
        homotopyGroupMap (Fin (n + 1)) (ContinuousMap.sigmaMk (X := T) i) x) :=
      (hg.2 n ⟨i, x⟩).comp (bijective_homotopyGroupMap_sigmaMk _ i x)
    rw [hcomm] at hl
    exact (Function.Bijective.of_comp_iff' (bijective_homotopyGroupMap_sigmaMk _ i (g i x)) _).1 hl

end Top

section SSet

variable {I : Type u}

/-- **A weak map of simplicial coproducts over a fixed index is weak on every summand.** -/
theorem isWeakEquivalence_of_sigmaMap {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i)
    (hf : SSetW.IsWeakEquivalence (Limits.Sigma.map f)) (i : I) : SSetW.IsWeakEquivalence (f i) := by
  have h : TopCat.ofHom (sigmaMapCM fun i => (SSet.toTop.map (f i)).hom) =
      realizationSigmaHom X ≫ SSet.toTop.map (Limits.Sigma.map f) ≫ inv (realizationSigmaHom Y) := by
    rw [← Category.assoc, realizationSigmaHom_comp_map, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hw : IsWeakHomotopyEquivalence (sigmaMapCM fun i => (SSet.toTop.map (f i)).hom) := by
    have := congrArg TopCat.Hom.hom h
    rw [TopCat.hom_ofHom] at this
    rw [this, TopCat.hom_comp, TopCat.hom_comp]
    exact ((isWeakHomotopyEquivalence_of_isIso _).comp hf).comp (isWeakHomotopyEquivalence_of_isIso _)
  exact isWeakHomotopyEquivalence_of_sigmaMap _ hw i

/-- **The same for the explicit coproduct `TwoSidedGrothendieckInvariance.FixedObj.SigmaSS`.** -/
theorem isWeakEquivalence_of_sigmaMapSS {X Y : I → SSet.{u}} (f : ∀ i, X i ⟶ Y i)
    (hf : SSetW.IsWeakEquivalence (sigmaMapSS f)) (i : I) : SSetW.IsWeakEquivalence (f i) := by
  have h1 : SSetW.IsWeakEquivalence (sigmaSSetMap f) := hf
  refine isWeakEquivalence_of_sigmaMap f (weak_of_conj (sigmaIsoSigmaSSet X) (sigmaIsoSigmaSSet Y) ?_ h1) i
  rw [sigmaSSetMap_eq, Iso.hom_inv_id_assoc]

end SSet

section Fibres

variable {M : Type u} [AddCommMonoid M] {A B : GammaSpace.{u}} {rA : A ⟶ gammaSpace M} {rB : B ⟶ gammaSpace M}

/-- A rank-preserving map is, at each level, the coproduct of its fibre maps. -/
theorem fibHom_sigma (φ : A ⟶ B) (hφ : φ ≫ rB = rA) (X : FinPt) :
    PtSSet.toSSet.map (φ.hom.app X) ≫ (fibSigmaIso rB X).hom = (fibSigmaIso rA X).hom ≫ sigmaMapSS (fibHom φ hφ X) := by
  ext K σ
  exact sigma_fib_eq rB X _ _ _ rfl (rk_hom φ hφ σ)

/-- **A rank-preserving map that is weak at `X` is weak on every rank fibre at `X`.** -/
theorem fibHom_weak_of_weak (φ : A ⟶ B) (hφ : φ ≫ rB = rA) (X : FinPt)
    (h : SSetW.IsWeakEquivalence (PtSSet.toSSet.map (φ.hom.app X))) (v : Vec M X) :
    SSetW.IsWeakEquivalence (fibHom φ hφ X v) := by
  refine isWeakEquivalence_of_sigmaMapSS _ ?_ v
  refine weak_of_conj (fibSigmaIso rA X).symm (fibSigmaIso rB X).symm ?_ h
  rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← fibHom_sigma, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end Fibres

/-- **The unitary inclusion is a weak equivalence on every rank fibre.** -/
theorem fibHom_inclΓ_weak (X : FinPt) (v : Vec ℕ X) : SSetW.IsWeakEquivalence (fibHom inclΓ incl_rank X v) :=
  fibHom_weak_of_weak inclΓ incl_rank X (isLevelWeakEquivalence_inclΓ X) v

/-- **The localized unitary comparison `KLoc L ⟶ BLoc L` is a levelwise weak equivalence** when `L` preserves weak
equivalences. -/
theorem klToBl_levelWeak {L : SSet.{0} ⥤ SSet.{0}}
    (hW : ∀ {F G : SSet.{0}} (f : F ⟶ G), SSetW.IsWeakEquivalence f → SSetW.IsWeakEquivalence (L.map f))
    (X : FinPt) : SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((klToBl L).hom.app X)) :=
  klToBl_weak hW (fun X v _ => fibHom_inclΓ_weak X v) X

end StableAdams.AlgebraicPermutativeCategories.RankLocal
