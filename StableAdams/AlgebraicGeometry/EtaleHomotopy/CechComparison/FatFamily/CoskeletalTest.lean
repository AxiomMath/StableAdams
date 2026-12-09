module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.FatGermBijection
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.SimplicialProMorphism
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial-scheme comparison as a diagonal comparison

For a simplicial scheme `X_•` with locally noetherian terms and `Ω` separably closed:

* `hypIsoPD`, `cechIsoQD`: the rigid hypercover type and restricted rigid Čech type are
  `diag ∘ PB` and `diag ∘ QB` (natural isomorphisms, componentwise identities);
* `hypToMidSimp_comp`: under these identifications the comparison `hypToMidSimp` is the diagonal
  comparison `αD`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace FatSimplicial

open Fat

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}}
  [∀ n, IsLocallyNoetherian (X.obj n)] [IsSepClosed Ω]

variable (Ω X) in
/-- **The rigid hypercover type is the diagonal of `PB`** (componentwise identity). -/
def hypIsoPD : SimplicialRigidHypercover.hyperType Ω X ≅ PB Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag :=
  NatIso.ofComponents (fun S => NatIso.ofComponents (fun _ => Iso.refl _) (fun {n n'} φ => by
      change StableAdams.AlgebraicPermutativeCategories.pi0.map (_ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ (StableAdams.AlgebraicPermutativeCategories.pi0.map _ ≫ StableAdams.AlgebraicPermutativeCategories.pi0.map _)
      exact (Category.comp_id _).trans ((StableAdams.AlgebraicPermutativeCategories.pi0.map_comp _ _).trans (Category.id_comp _).symm)))
    (fun {S S'} f => by
      ext n : 2
      rfl)

variable (Ω X) in
/-- **The restricted rigid Čech type is the diagonal of `QB`** (componentwise identity). -/
def cechIsoQD : SimplicialRigidHypercover.cover₀ ⋙ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X ≅
    QB Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag :=
  NatIso.ofComponents (fun S => NatIso.ofComponents (fun _ => Iso.refl _) (fun {n n'} φ => by
      change StableAdams.AlgebraicPermutativeCategories.pi0.map (_ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ (StableAdams.AlgebraicPermutativeCategories.pi0.map _ ≫ StableAdams.AlgebraicPermutativeCategories.pi0.map _)
      exact (Category.comp_id _).trans ((StableAdams.AlgebraicPermutativeCategories.pi0.map_comp _ _).trans (Category.id_comp _).symm)))
    (fun {S S'} f => by
      ext n : 2
      rfl)

omit [IsSepClosed Ω] in
/-- **The comparison is the diagonal comparison**, up to the identifications. -/
lemma hypToMidSimp_comp :
    hypToMidSimp Ω X ≫ (Pro.isoOfNatIso (cechIsoQD Ω X)).hom =
      (Pro.isoOfNatIso (hypIsoPD Ω X)).hom ≫ αD Ω X := by
  change Pro.strict (X := (⟨SimplicialRigidHypercover Ω X, SimplicialRigidHypercover.hyperType Ω X⟩ :
        Pro.Obj.{u + 1, u} SSet.{u}))
      (Y := ⟨SimplicialRigidHypercover Ω X,
        SimplicialRigidHypercover.cover₀ ⋙ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X⟩)
      (𝟭 _) (SimplicialRigidHypercover.toCech Ω X) ≫
      Pro.strict (X := ⟨SimplicialRigidHypercover Ω X,
        SimplicialRigidHypercover.cover₀ ⋙ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X⟩)
        (Y := ⟨SimplicialRigidHypercover Ω X, QB Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag⟩)
        (𝟭 _) (cechIsoQD Ω X).hom =
    Pro.strict (X := ⟨SimplicialRigidHypercover Ω X, SimplicialRigidHypercover.hyperType Ω X⟩)
        (Y := ⟨SimplicialRigidHypercover Ω X, PB Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag⟩)
        (𝟭 _) (hypIsoPD Ω X).hom ≫
      Pro.strict (X := ⟨SimplicialRigidHypercover Ω X, PB Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag⟩)
        (Y := ⟨SimplicialRigidHypercover Ω X, QB Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag⟩) (𝟭 _)
        (Functor.whiskerRight (αB Ω X) StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag)
  rw [Pro.strict_id_comp, Pro.strict_id_comp]
  congr 1

end FatSimplicial

end StableAdams.EtaleHomotopyType
