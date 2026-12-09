module

public import StableAdams.AlgebraicTopology.Localization.Acyclicity.SimpleAcyclic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.MappingPathHomology
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.HomotopyFiber
import StableAdams.Topology.Homotopy.MappingPathSpace.PathFiberSourceTargetEquiv
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiberOfHomologyIso
import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy fibre of an `R`-homology equivalence of simply connected spaces

For a
based map `f : (X, x₀) → (Y, y₀)` of simply connected spaces of pointed CW type, the actual
mapping-path fibre `F = p_f⁻¹(y₀) ⊆ M_f` of the endpoint fibration `p_f : M_f → Y`:

* is path connected and simple (`fiber_pathConnected_simple`, from the fibration action
  interface `Serre.mappingPathFiber_simple`);
* has pointed CW type at `(x₀, const_{y₀})` (`hasPointedCWType_fiber`): no well-pointedness of
  `x₀, y₀` is assumed. The map is conjugated to a based map `g = e_Y ∘ f ∘ e_X⁻¹` of CW complexes
  (where every point is well pointed), whose path fibre has pointed CW type
  (`MappingPathCW.hasPointedCWType_pathFiber`); the based source/target
  homotopy-equivalence data identify the two
  path fibres up to based homotopy equivalence;
* has trivial monodromy on `H_n(F; R)` over the simply connected base (`monodromy_hom_eq_id`);
* is `R`-acyclic when `f` is an `R`-homology isomorphism (`isZero_homology_fiber`,
  `isZero_reduced_fiber`), by `SimplyConnectedRComparison.isZero_fibre_of_bijective`;
* hence (`simple_r_acyclic_space_homotopy`) all its homotopy groups are elementwise
  `S`-torsion (`fiber_sTorsion_piOne`, `fiber_sTorsion`).

Conventions are those of `StableAdams.ArithmeticFractureSquare.SimpleRAcyclic`: `R = S⁻¹ℤ` with homology coefficients
`ULift.{u} (S⁻¹ℤ)`.
-/

open CategoryTheory Limits AlgebraicTopology HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison

section Fibre

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The topological endpoint fibration `p_f : M_f ⟶ Y`. -/
abbrev endpointTop (f : C(X, Y)) : TopCat.of (mappingPath f) ⟶ TopCat.of Y :=
  mappingPathEndpoint (TopCat.ofHom f)

/-- The base point `(x₀, const_{y₀})` of the fibre `p_f⁻¹(y₀)`. -/
abbrev fibBase (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀) : fiber (endpointMap f) y₀ :=
  ⟨mappingPathBase f hf, rfl⟩

theorem fiberTop_endpointTop (f : C(X, Y)) (y₀ : Y) :
    fiberTop (endpointTop f) y₀ = TopCat.of (fiber (endpointMap f) y₀) := rfl

/-- Simply connected spaces have trivial cubical `π₁` at every point. -/
theorem subsingleton_pi1 (Z : Type u) [TopologicalSpace Z] [SimplyConnectedSpace Z] (z : Z) :
    Subsingleton (π_ 1 Z z) :=
  (HomotopyGroup.pi1EquivFundamentalGroup (X := Z) (x := z)).subsingleton_congr.2 inferInstance

/-- **The fibre is path connected and simple** (the fibration action interface). -/
theorem fiber_pathConnected_simple [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (y₀ : Y) :
    PathConnectedSpace (fiber (endpointMap f) y₀) ∧
      (∀ (x : fiber (endpointMap f) y₀) (n : ℕ)
        (g : HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) x)
        (c : HomotopyGroup (Fin n) (fiber (endpointMap f) y₀) x),
          ordAct (fiber (endpointMap f) y₀) x n g c = c) :=
  have h := mappingPathFiber_simple f (subsingleton_pi1 X) (subsingleton_pi1 Y) y₀
  ⟨h.1, h.2.1⟩

/-- The path fibre of a based map of spaces of pointed CW type has pointed CW type (no
well-pointedness assumed). -/
theorem hasPointedCWType_pathFiber_of_pointed {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀)
    (hX : HasPointedCWType X x₀) (hY : HasPointedCWType Y y₀) :
    HasPointedCWType (pathFiber f y₀) (pathFiberBase f hf) := by
  obtain ⟨A, _, _, _, a₀, ⟨eX⟩⟩ := hX
  obtain ⟨B, _, _, _, b₀, ⟨eY⟩⟩ := hY
  let D₁ := CWHEP.BasedHomotopyEquiv.toBasedHtpyEquivData eX.symm
  have hg : (f.comp D₁.e) a₀ = y₀ := source_comp_base D₁ hf
  let D₂ := CWHEP.BasedHomotopyEquiv.toBasedHtpyEquivData eY
  have hW : HasPointedCWType (pathFiber (D₂.e.comp (f.comp D₁.e)) b₀)
      (pathFiberBase (D₂.e.comp (f.comp D₁.e)) (target_comp_base D₂ hg)) :=
    MappingPathCW.hasPointedCWType_pathFiber (target_comp_base D₂ hg)
      (CWCat.isClosedHEP_singleton_univ a₀) (CWCat.isClosedHEP_singleton_univ b₀)
      (PostnikovTower.hasCWType_of_cwComplex_univ A)
      (PostnikovTower.hasCWType_of_cwComplex_univ B)
  exact (hW.of_basedHomotopyEquiv
    (ConnectedCover.basedHomotopyEquivOfData (targetBasedData D₂ hg)).symm).of_basedHomotopyEquiv
      (ConnectedCover.basedHomotopyEquivOfData (sourceBasedData D₁ hf))

/-- **The fibre has pointed CW type** at `(x₀, const_{y₀})`. -/
theorem hasPointedCWType_fiber {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀)
    (hX : HasPointedCWType X x₀) (hY : HasPointedCWType Y y₀) :
    HasPointedCWType (fiber (endpointMap f) y₀) (fibBase f hf) :=
  PostnikovFibers.hasPointedCWType_of_homeomorph (hasPointedCWType_pathFiber_of_pointed hf hX hY)
    (endpointFiberHomeomorph f y₀) rfl

variable (R : Type u) [CommRing R]

/-- **Trivial monodromy over a simply connected base.** -/
theorem monodromy_hom_eq_id {E B : TopCat.{u}} (p : E ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [SimplyConnectedSpace B] (n : ℕ) {b₀ : B} (γ : Path b₀ b₀) :
    (monodromy R n p γ).hom = 𝟙 _ := by
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic γ (Path.refl b₀)
  rw [monodromy_eq_of_homotopy R n p F, monodromy_refl]
  rfl

/-- `p_f` is an `R`-homology isomorphism when `f` is (`f = p_f ∘ const`). -/
theorem bijective_homologyMap_endpoint (f : C(X, Y))
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f))) (n : ℕ) :
    Function.Bijective
      (SSet.homologyMap (TopCat.toSSet.map (endpointTop f)) (ModuleCat.of R R) n).hom := by
  set Hn := (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  have hc := isIso_singularHomology_map_mappingPathConst (TopCat.ofHom f) R n
  have hcomp : IsIso (Hn.map (mappingPathConstTop (TopCat.ofHom f)) ≫ Hn.map (endpointTop f)) := by
    rw [← Hn.map_comp, mappingPathConstTop_comp_endpoint]
    exact hH n
  have : IsIso (Hn.map (endpointTop f)) :=
    IsIso.of_isIso_comp_left (Hn.map (mappingPathConstTop (TopCat.ofHom f))) _
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

variable [SimplyConnectedSpace X] [SimplyConnectedSpace Y]

/-- **The fibre is `R`-acyclic in positive degrees** when `f` is an `R`-homology isomorphism. -/
theorem isZero_homology_fiber (f : C(X, Y)) (y₀ : Y)
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f))) :
    ∀ n : ℕ, 1 ≤ n → IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).obj (TopCat.of (fiber (endpointMap f) y₀))) := by
  let _ := isKanFibration_toSSet_map (endpointTop f) (isSerreFibration_endpointMap f)
  have : PathConnectedSpace ((endpointTop f).hom ⁻¹' {y₀}) :=
    (fiber_pathConnected_simple f y₀).1
  exact isZero_fibre_of_bijective R (endpointTop f) y₀
    (fun n γ => monodromy_hom_eq_id R (endpointTop f) n γ)
    (bijective_homologyMap_endpoint R f hH)

/-- **The fibre is `R`-acyclic** (reduced homology, every degree). -/
theorem isZero_reduced_fiber (f : C(X, Y)) (y₀ : Y)
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f))) (n : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj
      (TopCat.of (fiber (endpointMap f) y₀))) := by
  have : PathConnectedSpace (TopCat.of (fiber (endpointMap f) y₀)) :=
    (fiber_pathConnected_simple f y₀).1
  rcases n with _ | n
  · exact TauCeti.isZero_reducedSingularHomologyFunctor_zero _ _
  · exact (isZero_homology_fiber R f y₀ hH (n + 1) (by omega)).of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) n).app _)

end Fibre

section Torsion

open StableAdams.ArithmeticFractureSquare.SimpleRAcyclic StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.ConnectedCover

variable (S : Submonoid ℤ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [SimplyConnectedSpace X] [SimplyConnectedSpace Y] {f : C(X, Y)} {x₀ : X} {y₀ : Y}
  (hf : f x₀ = y₀) (hX : HasPointedCWType X x₀) (hY : HasPointedCWType Y y₀)
  (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{u} (RU.{u} S)) n).obj
      (ModuleCat.of (RU.{u} S) (RU.{u} S))).map (TopCat.ofHom f)))

include hf hX hY hH

/-- **`π₁F` is abelian and elementwise `S`-torsion** (`simple_r_acyclic_space_homotopy`). -/
theorem fiber_sTorsion_piOne :
    ∃ hab : ∀ a b : π_ 1 (fiber (endpointMap f) y₀) (fibBase f hf), a * b = b * a,
      ∀ a : PiOneAb (fiber (endpointMap f) y₀) (fibBase f hf) hab, ∃ s ∈ S, s • a = 0 := by
  obtain ⟨hpc, hs⟩ := fiber_pathConnected_simple f y₀
  have h := simple_r_acyclic_space_homotopy S (fibBase f hf) (hasPointedCWType_fiber hf hX hY)
    (hs _) (isZero_reduced_fiber (RU.{u} S) f y₀ hH)
  exact ⟨_, h.2.2.2.1⟩

/-- **`π_nF`, `n ≥ 2`, is elementwise `S`-torsion** (`simple_r_acyclic_space_homotopy`). -/
theorem fiber_sTorsion (k : ℕ) :
    ∀ a : Additive (π_ (k + 2) (fiber (endpointMap f) y₀) (fibBase f hf)), ∃ s ∈ S, s • a = 0 := by
  obtain ⟨hpc, hs⟩ := fiber_pathConnected_simple f y₀
  exact (simple_r_acyclic_space_homotopy S (fibBase f hf) (hasPointedCWType_fiber hf hX hY)
    (hs _) (isZero_reduced_fiber (RU.{u} S) f y₀ hH)).2.2.2.2.1 k

end Torsion

end StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison
