module

public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinRelativeLifting
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.SimplicialProMorphism
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.FatThinComparison
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinGermBijection
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial-scheme comparison passes the coskeletal test

The relative fat/thin comparison `Fat.fatThinRel` holds for every bisimplicial set and every Kan
complex, in particular for the bisimplicial types `PB S` and `QB S` of a simplicial rigid
hypercovering `S` (`fatThinRel_PB_QB`). Hence:

* `coskWeq_hypToCechSimp_unconditional`: the comparison from the rigid hypercover type of a
  simplicial scheme to its rigid Čech type passes the coskeletal ♮-test;
* `isIso_natMap_hypToCechSimp`: its ♮-tower map is an isomorphism in `Pro(Ho)`.

The hypotheses are the per-degree scheme hypotheses: residue fields mapping to the fixed
separably closed field `Ω`, and `TruncCechRefine`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace FatSimplicial

open Fat

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}} [∀ n, IsLocallyNoetherian (X.obj n)]

variable (Ω X) in
/-- **The fat/thin comparison for the bisimplicial types of rigid hypercovers.** -/
theorem fatThinRel_PB_QB (E : SSet.{u}) [KanComplex E] (S : SimplicialRigidHypercover Ω X) :
    FatThinRel ((PB Ω X).obj S) E ∧ FatThinRel ((QB Ω X).obj S) E :=
  ⟨fatThinRel _ E, fatThinRel _ E⟩

variable [IsSepClosed Ω]

/-- **The simplicial-scheme comparison passes the coskeletal ♮-test.** -/
theorem coskWeq_hypToCechSimp_unconditional
    (hΩ₀ : ∀ p : ℕ, ∀ z : X.obj (op ⦋p⦌),
      Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
    (hT : ∀ n p : ℕ, p ≤ n → TruncCechRefine Ω (X.obj (op ⦋p⦌)) n) :
    Pro.CoskWeq ((Pro.map toHo).map (hypToCechSimp Ω X)) :=
  coskWeq_hypToCechSimp_rel hΩ₀ hT (fatThinRel_PB_QB Ω X)

/-- **The unpointed Artin–Mazur ♮-isomorphism in `Pro(Ho)`** for the simplicial-scheme
comparison (♮-towers built from the coskeletal Postnikov sections `coskSection (n + 1) = P_n`). -/
theorem isIso_natMap_hypToCechSimp
    (hΩ₀ : ∀ p : ℕ, ∀ z : X.obj (op ⦋p⦌),
      Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
    (hT : ∀ n p : ℕ, p ≤ n → TruncCechRefine Ω (X.obj (op ⦋p⦌)) n) :
    IsIso (Pro.natMap (hypToCechSimp Ω X)) :=
  Pro.isIso_natMap_of_coskWeq _ (coskWeq_hypToCechSimp_unconditional hΩ₀ hT)

variable (x₀ : Spec (.of Ω) ⟶ X.obj (op ⦋0⦌))

end FatSimplicial

end StableAdams.EtaleHomotopyType
