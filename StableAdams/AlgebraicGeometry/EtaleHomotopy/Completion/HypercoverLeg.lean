module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.SimplicialZigzag
public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.SimplicialProMorphism
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Truncated
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.SimplicialSchemeComparison
import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hypercover leg as a ♮-isomorphism of its literal diagrams

The hypercover leg is the literal natural transformation
`τ : hyperType Ω X ⟶ G₀ Ω X ⋙ retS Ω X` of diagrams on `HRRₚ(X) = SimplicialRigidHypercover Ω X`.

* `midPro Ω X = ⟨HRRₚ(X), G₀ ⋙ retS⟩` is the target diagram as a pro-object, and `τPro` is the
  strict pro-morphism `(𝟭, τ)` between the two literal diagrams on the same index category.
* `τPro_eq`: `τPro = hypToMidSimp ≫ (levelwise iso)`, where the levelwise iso `repIso` is
  `rigidCechType.map (rep S).inv`. So `τPro` is the comparison `hypToCechSimp`
  followed by isomorphisms of pro-objects (`τPro_eq_hypToCechSimp`).
* `isIso_natMap_τPro`: under the per-degree residue and `TruncCechRefine` premises, the ♮-tower
  map of `τPro` is an isomorphism in `Pro(Ho)`; `isIso_natMap_τPro_iff` reduces this to
  `hypToCechSimp`. This is a natural-tower statement: it is not an objectwise weak equivalence and
  not a weak equivalence of homotopy limits.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace SimplicialZigzag

open HoLim SimplicialRigidHypercover FatSimplicial

variable (Ω : Type u) [Field Ω] (X : SimplicialObject Scheme.{u})
  [∀ n, IsLocallyNoetherian (X.obj n)]

/-- The target diagram of `τ`, `G₀ ⋙ retS` on `HRRₚ(X)`, as a pro-object. -/
abbrev midPro : Pro.Obj.{u + 1, u} SSet.{u} :=
  ⟨SimplicialRigidHypercover Ω X, G₀ Ω X ⋙ retS Ω X⟩

/-- The levelwise isomorphism `Č(cover₀ S) ≅ Č(rep (G₀ S))` given by the representative. -/
def repIso :
    (cover₀ (Ω := Ω) (X := X) ⋙ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X) ≅
      G₀ Ω X ⋙ retS Ω X :=
  NatIso.ofComponents
    (fun S => (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).mapIso (rep S).symm)
    (fun _ => by
      change (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map _ ≫
          (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map _ =
        (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map _ ≫
          (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (Subsingleton.elim _ _))

lemma τ_eq_toCech_comp :
    τ Ω X = SimplicialRigidHypercover.toCech Ω X ≫ (repIso Ω X).hom :=
  NatTrans.ext (funext fun _ => rfl)

/-- **The literal hypercover-leg pro-morphism**: `(𝟭, τ)` from `⟨HRRₚ(X), hyperType⟩` to
`⟨HRRₚ(X), G₀ ⋙ retS⟩`. -/
def τPro : hypProSimp Ω X ⟶ midPro Ω X :=
  Pro.strict (X := hypProSimp Ω X) (Y := midPro Ω X) (𝟭 _) (τ Ω X)

theorem τPro_eq : τPro Ω X = hypToMidSimp Ω X ≫ (Pro.isoOfNatIso (repIso Ω X)).hom := by
  rw [τPro, hypToMidSimp, Pro.isoOfNatIso, τ_eq_toCech_comp]
  exact (Pro.strict_id_comp _ _).symm

/-- `τPro` is the comparison `hypToCechSimp` followed by isomorphisms of pro-objects. -/
theorem τPro_eq_hypToCechSimp : τPro Ω X =
    hypToCechSimp Ω X ≫ (cechMidIsoSimp Ω X).hom ≫ (Pro.isoOfNatIso (repIso Ω X)).hom := by
  rw [τPro_eq, hypToCechSimp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The ♮-tower map of `τPro` is invertible iff that of `hypToCechSimp` is. -/
theorem isIso_natMap_τPro_iff :
    IsIso (Pro.natMap (τPro Ω X)) ↔ IsIso (Pro.natMap (hypToCechSimp Ω X)) := by
  rw [τPro_eq_hypToCechSimp, Pro.natMap_comp, Pro.natMap_comp]
  have h₁ : IsIso (Pro.natMap (cechMidIsoSimp Ω X).hom) :=
    (Pro.natMapIso (cechMidIsoSimp Ω X)).isIso_hom
  have h₂ : IsIso (Pro.natMap (Pro.isoOfNatIso (repIso Ω X)).hom) :=
    (Pro.natMapIso (Pro.isoOfNatIso (repIso Ω X))).isIso_hom
  constructor
  · intro h
    have h' : IsIso ((Pro.natMap (hypToCechSimp Ω X) ≫ Pro.natMap (cechMidIsoSimp Ω X).hom) ≫
        Pro.natMap (Pro.isoOfNatIso (repIso Ω X)).hom) := by
      rw [Category.assoc]; exact h
    have : IsIso (Pro.natMap (hypToCechSimp Ω X) ≫ Pro.natMap (cechMidIsoSimp Ω X).hom) :=
      IsIso.of_isIso_comp_right _ (Pro.natMap (Pro.isoOfNatIso (repIso Ω X)).hom)
    exact IsIso.of_isIso_comp_right _ (Pro.natMap (cechMidIsoSimp Ω X).hom)
  · intro h
    infer_instance

/-- **The literal hypercover leg is a ♮-isomorphism** in `Pro(Ho)`, under the per-degree residue
and `TruncCechRefine` premises. -/
theorem isIso_natMap_τPro [IsSepClosed Ω]
    (hΩ₀ : ∀ p : ℕ, ∀ z : X.obj (op ⦋p⦌),
      Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
    (hT : ∀ n p : ℕ, p ≤ n → TruncCechRefine Ω (X.obj (op ⦋p⦌)) n) :
    IsIso (Pro.natMap (τPro Ω X)) :=
  (isIso_natMap_τPro_iff Ω X).2 (isIso_natMap_hypToCechSimp hΩ₀ hT)

end SimplicialZigzag

end StableAdams.EtaleHomotopyType
