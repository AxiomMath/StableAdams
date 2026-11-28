module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Grading
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.RigidSection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forgetful map of the inverse-pair May Γ-space is a levelwise weak equivalence

* Generic: for a Γ-space graded over `𝒩`, `gradedSigmaIso G n : E(𝐧) ≅ ∐_I E_I(𝐧)` (simplices sorted by grade), and a map
  over `𝒩` is the coproduct of its fiber maps under these isomorphisms (`gradedSigma_square`). Hence
  **`GradedHom.level_weak`**: a map over `𝒩` that is weak on every grading fiber is a levelwise weak equivalence
  (`isWeakEquivalence_sigmaSSetMap`; the grade components are assembled as a coproduct, no componentwise homotopy
  calculation).
* **`singW_level_weak`**: the forgetful map `B_sing 𝒜^± → B_sing 𝒜` is a levelwise weak equivalence.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

/-! ### Γ-spaces over `𝒩` are coproducts of their grading fibers -/

section Generic

variable (G : GradedGamma.{u}) (n : ℕ)

/-- The grading fibers, indexed by lifted grade vectors. -/
abbrev fiberFam : ULift.{u} (Vec n) → SSet.{u} := fun I => G.fiber n I.down

theorem sigma_fiber_eq {K : SimplexCategoryᵒᵖ} {I J : Vec n} (h : I = J) (y : (G.fiber n I).obj K)
    (z : (G.fiber n J).obj K) (hv : y.1 = z.1) :
    (⟨⟨I⟩, y⟩ : Σ I : ULift.{u} (Vec n), (G.fiber n I.down).obj K) = ⟨⟨J⟩, z⟩ := by
  subst h
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, hz⟩ := z
  simp only at hv
  subst hv
  rfl

/-- **`E(𝐧) ≅ ∐_I E_I(𝐧)`.** -/
def gradedSigmaIso : PtSSet.toSSet.obj (G.E.obj.obj (FinPt.of n)) ≅ sigmaSSet (fiberFam G n) where
  hom :=
    { app K := TypeCat.ofHom fun x => ⟨⟨G.grade n K x⟩, ⟨x, rfl⟩⟩
      naturality K L θ := by
        ext x
        exact sigma_fiber_eq G n (G.grade_map n θ x) _ _ rfl }
  inv :=
    { app K := TypeCat.ofHom fun p => p.2.1
      naturality K L θ := rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    ext K p
    obtain ⟨⟨I⟩, x, hx⟩ := p
    exact sigma_fiber_eq G n hx _ _ rfl

theorem gradedSigma_square {G G' : GradedGamma.{u}} (φ : GradedHom G G') (n : ℕ) :
    PtSSet.toSSet.map (φ.f.hom.app (FinPt.of n)) ≫ (gradedSigmaIso G' n).hom =
      (gradedSigmaIso G n).hom ≫ sigmaSSetMap (fun I : ULift.{u} (Vec n) => φ.fiberMap n I.down) := by
  ext K x
  exact sigma_fiber_eq G' n (φ.grade_f n K x) _ _ rfl

/-- **A map over `𝒩` that is weak on every grading fiber is a levelwise weak equivalence.** -/
theorem GradedHom.level_weak {G G' : GradedGamma.{u}} (φ : GradedHom G G')
    (h : ∀ n I, SSetW.IsWeakEquivalence (φ.fiberMap n I)) :
    GammaSpace.IsLevelWeakEquivalence φ.f.hom := by
  intro X
  obtain ⟨n⟩ := X
  have e : PtSSet.toSSet.map (φ.f.hom.app (FinPt.of n)) =
      ((gradedSigmaIso G n).hom ≫ sigmaSSetMap (fun I : ULift.{u} (Vec n) => φ.fiberMap n I.down)) ≫
        (gradedSigmaIso G' n).inv :=
    (Iso.eq_comp_inv (gradedSigmaIso G' n)).2 (gradedSigma_square φ n)
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map (φ.f.hom.app (FinPt.of n)))
  rw [e]
  exact ((SSetW.isWeakEquivalence_of_isIso (gradedSigmaIso G n).hom).comp
    (isWeakEquivalence_sigmaSSetMap _ fun I => h n I.down)).comp
      (SSetW.isWeakEquivalence_of_isIso (gradedSigmaIso G' n).inv)

end Generic

/-! ### The inverse-pair Γ-space -/

variable (P : FixedSmashData.{u})

/-- **The forgetful map `B_sing 𝒜^± → B_sing 𝒜` is a levelwise weak equivalence.** -/
theorem singW_level_weak : GammaSpace.IsLevelWeakEquivalence (gradedW P).f.hom :=
  GradedHom.level_weak (gradedW P) fun n I => gradedW_fiber_weak P n I

end StableAdams.ConnectiveComplexKTheory.MayGamma
