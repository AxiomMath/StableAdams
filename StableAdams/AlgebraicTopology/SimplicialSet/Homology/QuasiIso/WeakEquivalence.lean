module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Anodyne
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalences of simplicial sets induce quasi-isomorphisms on chains

Main results:
* For a trivial fibration
  `p : E ⟶ B` in the selected Kan–Quillen model structure and every commutative ring `R`,
  `C(p) : C_*(E; R) ⟶ C_*(B; R)` is a chain homotopy equivalence. Neither `E` nor `B` is
  assumed Kan.
* For every weak equivalence
  `f : X ⟶ Y` of the selected model and every commutative ring `R`, `C(f)` is a
  quasi-isomorphism, for arbitrary simplicial sets.

`C_*(X; R)` is Mathlib's unnormalized `SSet.chainComplex X (ModuleCat.of R R)`. The selected
model is `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory` (cofibrations = monomorphisms, fibrations =
`J.rlp`, weak equivalences = `SSetW.weakEquivalences`).

Proof: a trivial fibration has the RLP against all monomorphisms (`keyFacts`), so it has a
section `s` (lift against `∅ ⟶ B`), and lifting against the
monomorphism `E ⨿ E ⟶ E ⊗ Δ[1]` gives `p ≫ s ≃ 𝟙 E`. For a weak equivalence `f`, factor
`f = i ≫ p` with `i` an anodyne extension (Mathlib's `(fibrations).llp`) and `p` a fibration;
`p` is a trivial fibration by two-out-of-three.
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-- A trivial fibration of the selected model has the right lifting property against every
monomorphism. -/
theorem hasLiftingProperty_of_mem_trivialFibrations {E B : SSet.{u}} {p : E ⟶ B}
    (hp : trivialFibrations SSet.{u} p) {A A' : SSet.{u}} (i : A ⟶ A') [Mono i] :
    HasLiftingProperty i p := by
  have hI : I.rlp p := trivialFibrations_le_rlp_I keyFacts _ hp
  rw [← rlp_monomorphisms] at hI
  exact hI _ (monomorphisms.infer_property i)

section TrivialFibration

variable {E B : SSet.{u}} (p : E ⟶ B) (hp : trivialFibrations SSet.{u} p)

/-- A section of a trivial fibration, lifted against `∅ ⟶ B`. -/
noncomputable def trivialFibrationSection : B ⟶ E :=
  have := hasLiftingProperty_of_mem_trivialFibrations hp (⊥ : B.Subcomplex).ι
  have sq : CommSq (Subcomplex.isInitialBot.to E) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  sq.lift

@[reassoc (attr := simp)]
theorem trivialFibrationSection_comp : trivialFibrationSection p hp ≫ p = 𝟙 B := by
  have := hasLiftingProperty_of_mem_trivialFibrations hp (⊥ : B.Subcomplex).ι
  exact CommSq.fac_right _

/-- The lifting square for the homotopy `p ≫ s ≃ 𝟙 E`. -/
theorem trivialFibrationHomotopy_commSq :
    CommSq (coprod.desc (p ≫ trivialFibrationSection p hp) (𝟙 E)) (productCylinder E).i p
      (fst E Δ[1] ≫ p) := by
  constructor
  ext1
  · simp [Precylinder.i]
  · simp [Precylinder.i]

/-- The simplicial homotopy `p ≫ s ≃ 𝟙 E` for a trivial fibration `p` with section `s`. -/
noncomputable def trivialFibrationHomotopy :
    SSet.Homotopy (p ≫ trivialFibrationSection p hp) (𝟙 E) :=
  have := hasLiftingProperty_of_mem_trivialFibrations hp (productCylinder E).i
  have sq := trivialFibrationHomotopy_commSq p hp
  { h := sq.lift
    h₀ := by
      have h := congrArg (fun φ => coprod.inl ≫ φ) sq.fac_left
      simp only [Precylinder.inl_i_assoc, coprod.inl_desc] at h
      exact h
    h₁ := by
      have h := congrArg (fun φ => coprod.inr ≫ φ) sq.fac_left
      simp only [Precylinder.inr_i_assoc, coprod.inr_desc] at h
      exact h
    rel := by
      ext n ⟨⟨x, hx⟩, _⟩
      simp at hx }

variable (R : Type u) [CommRing R]

/-- **Trivial fibrations are chain homotopy equivalences.** For a trivial fibration
`p : E ⟶ B` of the selected Kan–Quillen model structure and a commutative ring `R`, the map
`C(p) : C_*(E; R) ⟶ C_*(B; R)` with inverse `C(s)` for a section `s`. -/
noncomputable def chainHomotopyEquiv_of_trivialFibration :
    HomotopyEquiv (E.chainComplex (ModuleCat.of R R)) (B.chainComplex (ModuleCat.of R R)) where
  hom := chainComplexMap p (ModuleCat.of R R)
  inv := chainComplexMap (trivialFibrationSection p hp) (ModuleCat.of R R)
  homotopyHomInvId :=
    (Homotopy.ofEq (SimplicialFiltration.chainComplexMap_comp' R _ _).symm).trans
      (((trivialFibrationHomotopy p hp).chainComplexMap (ModuleCat.of R R)).trans
        (Homotopy.ofEq (SimplicialFiltration.chainComplexMap_id' R E)))
  homotopyInvHomId :=
    Homotopy.ofEq (by
      rw [← SimplicialFiltration.chainComplexMap_comp', trivialFibrationSection_comp,
        SimplicialFiltration.chainComplexMap_id'])

@[simp]
theorem chainHomotopyEquiv_of_trivialFibration_hom :
    (chainHomotopyEquiv_of_trivialFibration p hp R).hom = chainComplexMap p (ModuleCat.of R R) :=
  rfl

end TrivialFibration

/-- A trivial fibration induces a quasi-isomorphism on chains. -/
theorem quasiIso_chainComplexMap_of_trivialFibration {E B : SSet.{u}} (p : E ⟶ B)
    (hp : trivialFibrations SSet.{u} p) (R : Type u) [CommRing R] :
    QuasiIso (chainComplexMap p (ModuleCat.of R R)) := by
  have := (chainHomotopyEquiv_of_trivialFibration p hp R).quasiIso_hom
  exact this

/-- **Weak equivalences induce quasi-isomorphisms on chains.** For every weak equivalence
`f : X ⟶ Y` of the selected Kan–Quillen model (`SSetW.IsWeakEquivalence`) and every commutative
ring `R`, `C(f) : C_*(X; R) ⟶ C_*(Y; R)` is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_of_weakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSetW.IsWeakEquivalence f) (R : Type u) [CommRing R] :
    QuasiIso (chainComplexMap f (ModuleCat.of R R)) := by
  let F := (functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).factorizationData f
  have hpw : SSetW.IsWeakEquivalence F.p :=
    SSetW.IsWeakEquivalence.of_comp_right (anodyneExtensions_le_weakEquivalences _ F.hi)
      (by rw [F.fac]; exact hf)
  have hi := SimplicialFiltration.quasiIso_chainComplexMap_of_anodyneExtensions R F.i F.hi
  have hp := quasiIso_chainComplexMap_of_trivialFibration F.p ⟨F.hp, hpw⟩ R
  rw [← F.fac, SimplicialFiltration.chainComplexMap_comp']
  infer_instance

/-- For every
commutative ring `R` and every weak equivalence `f : X ⟶ Y` of the selected Kan–Quillen model,
`C(f)` is a quasi-isomorphism; no Kan, finite-dimensionality or local-finiteness hypothesis. -/
theorem simplicial_weak_equivalences_induce_homology_isomorphisms :
    ∀ (R : Type u) [CommRing R] {X Y : SSet.{u}} (f : X ⟶ Y),
      SSetW.IsWeakEquivalence f → QuasiIso (chainComplexMap f (ModuleCat.of R R)) :=
  fun R _ _ _ f hf => quasiIso_chainComplexMap_of_weakEquivalence f hf R

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
