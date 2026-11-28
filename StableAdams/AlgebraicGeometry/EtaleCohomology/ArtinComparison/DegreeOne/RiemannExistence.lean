module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.TorsorEffacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# H¹ killing on affine complex schemes: transport from torsors through Riemann existence

* `RiemannExistenceAffine Z`: the exact algebraization statement (contract 2 of the etale148
  packet) for one affine complex scheme `Z`. Every surjective finite covering of `Z^{an}` is the
  analytification of a finite étale surjection `W ⟶ Z`, by a homeomorphism commuting with the
  projections. **Not proved here**; it is the remaining essential-surjectivity input (SGA1 XII §5).
* `AnalyticLocallyH1Trivial k Z`: `Z^{an}` is locally path-connected and every point has a
  neighbourhood with vanishing `H¹(-; k)`. **Not proved here** for general `Z`; it holds for local
  contractibility of complex algebraic sets.
* **`h1_killing_of_riemannExistence`**: under these two, every class `c ∈ H¹(Z^{an}; ZMod p)` dies
  on a finite étale surjection `W ⟶ Z` (contract 3), via:
  * the torsor covering of `c`, `exists_covering_killing`, proved above;
  * transport along the commuting homeomorphism into `ConstCoh.Hmap`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology Simplicial TopCat

namespace StableAdams.EtaleHomotopyType

namespace Artin

open ConstCoh

/-- **Affine Riemann existence for one complex scheme** (contract 2, exact). -/
def RiemannExistenceAffine (Z : Over SpecC) : Prop :=
  ∀ (E : TopCat.{0}) (f : E ⟶ ptFunctor.obj Z),
    IsCoveringMap f → Function.Surjective f → (∀ z : ptFunctor.obj Z, (f ⁻¹' {z}).Finite) →
      ∃ (W : Over SpecC) (g : W ⟶ Z),
        AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
        ∃ e : ptFunctor.obj W ≃ₜ E, ∀ w : ptFunctor.obj W, f (e w) = (ptFunctor.map g) w

/-- Local topological triviality of `H¹` on the analytic space. -/
def AnalyticLocallyH1Trivial (k : Type) [Field k] (Z : Over SpecC) : Prop :=
  LocallyPathConnectedSpace (ptFunctor.obj Z) ∧
    ∀ x : ptFunctor.obj Z, ∃ N ∈ 𝓝 x, ∀ d : H k (toSSet.obj (TopCat.of N)) 1, d = 0

/-- **H¹ killing by finite étale surjections** (contract 3), from affine Riemann existence and
local `H¹` triviality of the analytic space. -/
theorem h1_killing_of_riemannExistence (p : ℕ) [Fact p.Prime] (Z : Over SpecC)
    (hRE : RiemannExistenceAffine Z) (hloc : AnalyticLocallyH1Trivial (ZMod p) Z)
    (c : H (ZMod p) (toSSet.obj (ptFunctor.obj Z)) 1) :
    ∃ (W : Over SpecC) (g : W ⟶ Z),
      AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      Hmap (ZMod p) (toSSet.map (ptFunctor.map g)) 1 c = 0 := by
  obtain ⟨hlpc, hN⟩ := hloc
  obtain ⟨E, π, hcov, hsurj, hfib, hkill⟩ := exists_covering_killing hN c
  have hfin : ∀ z : ptFunctor.obj Z, (π ⁻¹' {z}).Finite := fun z => by
    obtain ⟨eqv⟩ := hfib z
    have : Finite (π ⁻¹' {z}) := Finite.of_equiv _ eqv.symm
    exact Set.toFinite _
  obtain ⟨W, g, hgf, hge, hgs, e, he⟩ := hRE E π hcov hsurj hfin
  refine ⟨W, g, hgf, hge, hgs, ?_⟩
  have hfac : ptFunctor.map g = TopCat.ofHom (e : C(ptFunctor.obj W, E)) ≫ π := by
    ext w
    exact (he w).symm
  rw [hfac, Functor.map_comp, Hmap_comp_apply, hkill, map_zero]

end Artin

end StableAdams.EtaleHomotopyType
