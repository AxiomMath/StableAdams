module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.Naturality
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The left-column edge of the Serre spectral sequence

* `hcToHF`: a chain map into a filtered complex landing in `F_a` induces `H_n(D) ⟶ H_n(F_a C)`,
  compatible with the map to `H_n(C)` (`HFincl_hcToHF`);
* the singular chains of the topological fibre `p⁻¹ b` land in `F_0` (`fibre_mem_F0`), so the
  map `H_n(p⁻¹ b; R) ⟶ H_n(X; R)` induced by the fibre inclusion factors as
  `H_n(p⁻¹ b) ⟶ H_n(F_0) ⟶ E²_{0,n} ↠ E^∞_{0,n} ≅ F_0 H_n(X) ⊆ H_n(X)` (`serre_left_edge`),
  and `E²_{0,n} ≅ H_0(B; ℋ_n)` (`serreLeftEdgeSecondPage`).
-/

open CategoryTheory Simplicial HomotopicalAlgebra Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSingularTransport

variable (R : Type u) [CommRing R]

/-! ### Chain maps into a filtration stage -/

section Generic

variable {C D : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C) (ψ : D ⟶ C) (a : ℤ)
  (hψ : ∀ (n : ℕ) (c : D.X n), (ψ.f n).hom c ∈ Fl.F a n)

/-- `H_n(D) ⟶ H_n(F_a C)` for a chain map `ψ : D ⟶ C` landing in `F_a`. -/
def hcToHF (n : ℕ) : Hc D n →ₗ[R] HF Fl a n :=
  Submodule.mapQ _ _ (LinearMap.codRestrict (LinearMap.ker (dF Fl a n))
      ((LinearMap.codRestrict (Fl.F a n) (ψ.f n).hom (hψ n)) ∘ₗ (LinearMap.ker (dO D n)).subtype)
      (fun x => mem_ker_dF Fl _ _ (chainMap_map_cycle ψ (LinearMap.mem_ker.mp x.2)))) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨⟨(ψ.f (n + 1)).hom y, hψ _ _⟩, Subtype.ext ((chain_comm_apply ψ (n + 1) n y).trans
      (congrArg (ψ.f n).hom hy))⟩)

lemma hcToHF_hcls {n : ℕ} (x : D.X n) (hx : dO D n x = 0) :
    hcToHF R Fl ψ a hψ n (hcls x hx) = hclsF Fl ((ψ.f n).hom x) (hψ n x) (chainMap_map_cycle ψ hx) :=
  rfl

/-- `H_n(D) ⟶ H_n(F_a C) ⟶ H_n(C)` is the map induced by `ψ`. -/
lemma HFincl_hcToHF {n : ℕ} (h : Hc D n) : HFincl Fl a n (hcToHF R Fl ψ a hψ n h) = hcMap ψ n h := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rfl

/-- **The left edge for a chain map into `F_0`**: `ψ_* : H_n(D) ⟶ H_n(C)` factors as
`H_n(D) ⟶ H_n(F_0 C) ⟶ E²_{0,n} ↠ E^∞_{0,n} ≅ F_0 H_n(C) ⊆ H_n(C)`. -/
theorem leftEdge_factor_of_chainMap (hF : FirstQuadrant Fl)
    (hψ0 : ∀ (n : ℕ) (c : D.X n), (ψ.f n).hom c ∈ Fl.F 0 n) (n : ℕ) (h : Hc D n) :
    ((leftEdgeEquiv hF n (leftEdgeProj hF n (HFtoE Fl 1 0 n (hcToHF R Fl ψ 0 hψ0 n h))) :
      FH Fl 0 n) : Hc C n) = hcMap ψ n h := by
  rw [leftEdge_factor, HFincl_hcToHF]

end Generic

/-! ### The fibre lies in `F_0` -/

section Fibre

variable {X' Y : SSet.{u}} (q : X' ⟶ Y)

/-- A simplex over a vertex has base ancestor dimension `0`. -/
lemma hasAncestorLE_zero_of_mem_fibre (y : Y _⦋0⦌) {m : ℕ} (z : X' _⦋m⦌)
    (hz : z ∈ (fibre q y).obj (op ⦋m⦌)) : HasAncestorLE q 0 z := by
  rw [mem_fibre_iff, SSet.const_app] at hz
  have : Epi (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) := by
    rw [SimplexCategory.epi_iff_surjective]
    intro t
    exact ⟨0, Subsingleton.elim _ _⟩
  exact ⟨0, SimplexCategory.const ⦋m⦌ ⦋0⦌ 0, inferInstance, ⟨y, by simp⟩, le_rfl, hz⟩

end Fibre

variable {X B : TopCat.{u}} (p : X ⟶ B)

/-- The singular chains of the topological fibre `p⁻¹ b` lie in `F_0 N(Sing X)`. -/
lemma fibre_mem_F0 (b : B) (n : ℕ) (c : (singChains R (fiberTop p b)).X n) :
    ((SSet.normalizedChainComplexMap (TopCat.toSSet.map (fiberTopι p b)) (ModuleCat.of R R)).f
      n).hom c ∈ (serreFiltration R p).F 0 n := by
  refine mem_filtration_of_hasAncestorLE (TopCat.toSSet.map p) R _ 0 (fun m z => ?_) n c
  rw [← fibreIso_hom_ι (vtx b) b (Equiv.apply_symm_apply _ _)]
  exact hasAncestorLE_zero_of_mem_fibre _ (vtx b) _ (Subtype.prop _)

/-- The fibre inclusion `N(Sing p⁻¹ b) ⟶ N(Sing X)`. -/
abbrev fibreInclChains (b : B) : singChains R (fiberTop p b) ⟶ singChains R X :=
  SSet.normalizedChainComplexMap (TopCat.toSSet.map (fiberTopι p b)) (ModuleCat.of R R)

/-- `H_n(p⁻¹ b; R) ⟶ H_n(F_0 N(Sing X))`. -/
def fibreToHF0 (b : B) (n : ℕ) : singH R (fiberTop p b) n →ₗ[R] HF (serreFiltration R p) 0 n :=
  hcToHF R (serreFiltration R p) (fibreInclChains R p b) 0 (fibre_mem_F0 R p b) n

/-- **The left-column edge factorization**: the map `H_n(p⁻¹ b; R) ⟶ H_n(X; R)` induced by the
fibre inclusion is
`H_n(p⁻¹ b) ⟶ H_n(F_0) ⟶ E²_{0,n} ↠ E^∞_{0,n} ≅ F_0 H_n(X) ⊆ H_n(X)`. -/
theorem serre_left_edge (b : B) (n : ℕ) (h : singH R (fiberTop p b) n) :
    ((leftEdgeEquiv (serreFiltration_firstQuadrant R p) n
        (leftEdgeProj (serreFiltration_firstQuadrant R p) n
          (HFtoE (serreFiltration R p) 1 0 n (fibreToHF0 R p b n h))) :
        FH (serreFiltration R p) 0 n) : singH R X n) =
      hcMap (fibreInclChains R p b) n h :=
  leftEdge_factor_of_chainMap R _ _ (serreFiltration_firstQuadrant R p) _ n h

/-- The image of the fibre inclusion lies in `F_0 H_n(X; R)`, which is the image of `E²_{0,n}`. -/
theorem serre_left_edge_range (b : B) (n : ℕ) :
    LinearMap.range (hcMap (fibreInclChains R p b) n) ≤ serreFH R p 0 n ∧
      Function.Surjective (leftEdgeProj (serreFiltration_firstQuadrant R p) n) := by
  refine ⟨?_, leftEdgeProj_surjective _ n⟩
  rintro _ ⟨h, rfl⟩
  rw [← HFincl_hcToHF R (serreFiltration R p) (fibreInclChains R p b) 0 (fibre_mem_F0 R p b) h]
  exact HFincl_mem_FH _ _

/-- `E²_{0,n} ≅ H_0(B; ℋ_n)`, the zeroth local-coefficient homology (through which the left edge
passes). -/
def serreLeftEdgeSecondPage [Fibration (TopCat.toSSet.map p)] (n : ℕ) :
    E (serreFiltration R p) 1 0 n ≃ₗ[R] Hc (twistedChains R n (TopCat.toSSet.map p)) 0 :=
  (castE R (serreFiltration R p) (by simp) (Nat.zero_add n).symm).trans
    (serreSecondPage R p 0 n)

end StableAdams.ArithmeticFractureSquare.SerreSS
