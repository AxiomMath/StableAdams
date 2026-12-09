module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiberKanFibration
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.MappingPathHomology
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Serre edge isomorphism for an acyclic fibre

Let `p : E ⟶ B` be an ordinary Serre fibration (`StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p.hom`)
with `B` path connected, and suppose the fibre `F = p⁻¹ b₀` over one point is nonempty, path
connected and acyclic over `R`: the augmentation `H_0(F; R) ⟶ R` is an isomorphism and
`H_{n+1}(F; R) = 0` for all `n`. Then `p` induces an isomorphism on Mathlib singular homology
`H_n(E; R) ⟶ H_n(B; R)` in every degree (`isIso_singularHomology_of_acyclic_fiber`). No CW-type
hypothesis is imposed on `E`, `B` or any fibre. The coefficient ring is any commutative ring
(in particular any field `k`).

Applied to the actual mapping-path fibration `M_f ⟶ B` of `f : X ⟶ B`, with homotopy fibre
`F_f` (the endpoint fibre, `isIso_singularHomology_of_acyclic_mappingPathFiber`, or the path fibre
`pathFiber f b₀ = {(x, γ) : γ 0 = f x, γ 1 = b₀}`,
`isIso_singularHomology_of_acyclic_pathFiber`), `f` itself induces isomorphisms on singular
homology: `f = const ≫ endpoint` and the constant section is a homotopy equivalence.
-/

open CategoryTheory Limits AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.SerreSingularTransport

variable (R : Type u) [CommRing R]

/-- **The acyclic Serre edge** (`path-connected-acyclic-serre-fiber-edge`, Serre clause). A Serre
fibration `p : E ⟶ B` over a path-connected base, whose fibre over `b₀` is nonempty, path
connected, with invertible degree-zero augmentation and vanishing positive singular homology,
induces an isomorphism `H_n(E; R) ⟶ H_n(B; R)` on singular homology in every degree. -/
theorem isIso_singularHomology_of_acyclic_fiber {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : IsSerreFibration p.hom) [PathConnectedSpace B] (b₀ : B)
    [Nonempty (p.hom ⁻¹' {b₀})] [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (h0 : IsIso (TopCat.singularHomology₀ε (TopCat.of (p.hom ⁻¹' {b₀})) (ModuleCat.of R R)))
    (hpos : ∀ n : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of (p.hom ⁻¹' {b₀}))))
    (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map p) := by
  let _ := isKanFibration_toSSet_map p hp
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_homologyMap_of_acyclic R p b₀ h0 hpos n)

/-- **The mapping-path clause, endpoint-fibre form.** For `f : X ⟶ B` with `B` path connected,
if the fibre over `b₀` of the actual mapping-path fibration `M_f ⟶ B` is nonempty, path
connected and acyclic, then `f` induces isomorphisms on singular homology in every degree. -/
theorem isIso_singularHomology_of_acyclic_mappingPathFiber {X B : TopCat.{u}} (f : X ⟶ B)
    [PathConnectedSpace B] (b₀ : B)
    [Nonempty ((endpointMap f.hom) ⁻¹' {b₀})] [PathConnectedSpace ((endpointMap f.hom) ⁻¹' {b₀})]
    (h0 : IsIso (TopCat.singularHomology₀ε (TopCat.of ((endpointMap f.hom) ⁻¹' {b₀}))
      (ModuleCat.of R R)))
    (hpos : ∀ n : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of ((endpointMap f.hom) ⁻¹' {b₀}))))
    (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f) := by
  have h1 := isIso_singularHomology_of_acyclic_fiber R (mappingPathEndpoint f)
    (isSerreFibration_mappingPathEndpoint f) b₀ h0 hpos n
  have h2 := isIso_singularHomology_map_mappingPathConst f R n
  rw [← mappingPathConstTop_comp_endpoint f, Functor.map_comp]
  infer_instance

/-- **The mapping-path clause, path-fibre form.** For `f : X ⟶ B` with `B` path connected, if the
homotopy fibre `F_f = {(x, γ) : γ 0 = f x, γ 1 = b₀}` is nonempty, path connected and acyclic,
then `f` induces isomorphisms on singular homology in every degree. -/
theorem isIso_singularHomology_of_acyclic_pathFiber {X B : TopCat.{u}} (f : X ⟶ B)
    [PathConnectedSpace B] (b₀ : B)
    [Nonempty (pathFiber f.hom b₀)] [PathConnectedSpace (pathFiber f.hom b₀)]
    (h0 : IsIso (TopCat.singularHomology₀ε (TopCat.of (pathFiber f.hom b₀)) (ModuleCat.of R R)))
    (hpos : ∀ n : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of (pathFiber f.hom b₀))))
    (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f) := by
  let h : pathFiber f.hom b₀ ≃ₜ ((endpointMap f.hom) ⁻¹' {b₀}) := endpointFiberHomeomorph f.hom b₀
  let e : TopCat.of (pathFiber f.hom b₀) ≅ TopCat.of ((endpointMap f.hom) ⁻¹' {b₀}) :=
    TopCat.isoOfHomeo h
  have : PathConnectedSpace ((endpointMap f.hom) ⁻¹' {b₀}) := h.pathConnectedSpace
  have : Nonempty ((endpointMap f.hom) ⁻¹' {b₀}) := h.symm.surjective.nonempty
  refine isIso_singularHomology_of_acyclic_mappingPathFiber R f b₀ ?_
    (fun k => (hpos k).of_iso
      (((singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj (ModuleCat.of R R)).mapIso e).symm)
    n
  have hε : TopCat.singularHomology₀ε (TopCat.of ((endpointMap f.hom) ⁻¹' {b₀}))
      (ModuleCat.of R R) =
      ((singularHomologyFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).map e.inv ≫
        TopCat.singularHomology₀ε (TopCat.of (pathFiber f.hom b₀)) (ModuleCat.of R R) :=
    (SSet.homologyMap_homology₀ε (ModuleCat.of R R) (TopCat.toSSet.map e.inv)).symm
  rw [hε]
  infer_instance

end StableAdams.ArithmeticFractureSquare.SerreSS
