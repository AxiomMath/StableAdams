module

public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.Transport
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberDiscWindow
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.FiniteH0
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite `H⁰` of a reduced curve

**`curve_H0_finite_self`**: over a finite field `H⁰` of a reduced curve finite over `ℂ[x₀]` is
finite, since every path component meets the finite set `c⁻¹{w} ∪ c⁻¹{branch values}`: off the
branch values the coordinate `c` is a covering and paths in the path-connected complement `ℂ ∖ {aⱼ}`
lift (Mathlib `IsCoveringMap.liftPath`, `Set.Countable.isPathConnected_compl_of_one_lt_rank`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set MvPolynomial StableAdams.EtaleHomotopyType unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- **A reduced curve finite over a line has finite `H⁰`** (finite coefficients). -/
theorem curve_H0_finite_self (k : Type) [Field k] [Finite k] {S : Type} [CommRing S] [Algebra ℂ S] [IsReduced S]
    (g : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] S) (hg : (g : MvPolynomial (Fin 1) ℂ →+* S).Finite) :
    Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (AffPt S))) 0) := by
  classical
  obtain ⟨H, hH, hcov⟩ := exists_covering_coord_one g hg
  let c : AffPt S → ℂ := fun χ => χ (g (X 0))
  let e1 := Homeomorph.funUnique (Fin 1) ℂ
  have hce : c = e1 ∘ coordMap g := rfl
  let a := rootPts H
  have hcovc : IsCoveringMapOn c (Punct a) := by
    have h := hcov.homeomorph_comp e1
    have hs : Punct a ⊆ e1.symm ⁻¹' {z | MvPolynomial.eval z H ≠ 0} := fun w hw => mem_O_of H hH ⟨w, hw⟩
    rw [hce]; exact h.mono hs
  have hfib : ∀ w : ℂ, (c ⁻¹' {w}).Finite := fun w =>
    (finite_fibre_coordMap hg (fun _ => w)).subset fun χ hχ => by
      show coordMap g χ = fun _ => w
      rw [fin1_eq (coordMap g χ)]; funext i; exact hχ
  have hPeq : Punct a = (Set.range a)ᶜ := by
    ext z; simp [Punct, eq_comm]
  have hPc : IsPathConnected (Punct a) := by
    rw [hPeq]
    exact (Set.finite_range a).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  obtain ⟨w, hw⟩ := hPc.nonempty
  let S0 : Set (AffPt S) := c ⁻¹' {w} ∪ ⋃ j, c ⁻¹' {a j}
  have hS0 : S0.Finite := (hfib w).union (Set.finite_iUnion fun j => hfib (a j))
  have hcovP := hcovc.isCoveringMap_restrictPreimage
  refine finite_H0 (k := k) (T := TopCat.of (AffPt S)) S0 hS0 fun x => ?_
  by_cases hx : c x ∈ Punct a
  · -- lift a path in `Punct a` from `c x` to `w`
    have hj : Joined (⟨c x, hx⟩ : Punct a) ⟨w, hw⟩ := (hPc.joinedIn _ hx _ hw).joined_subtype
    let γ : Path (⟨c x, hx⟩ : Punct a) ⟨w, hw⟩ := hj.somePath
    let e : c ⁻¹' Punct a := ⟨x, hx⟩
    have h0 : (γ : C(I, Punct a)) 0 = (Punct a).restrictPreimage c e := by
      rw [ContinuousMap.coe_coe, γ.source]; rfl
    let Γ := hcovP.liftPath (γ : C(I, Punct a)) e h0
    have hΓ0 : Γ 0 = e := hcovP.liftPath_zero _ _ h0
    have hΓ1 : c (Γ 1).1 = w := by
      have := congrFun (hcovP.liftPath_lifts (γ : C(I, Punct a)) e h0) 1
      have h2 : ((Punct a).restrictPreimage c (Γ 1) : ℂ) = ((γ : C(I, Punct a)) 1 : ℂ) := congrArg Subtype.val this
      rw [ContinuousMap.coe_coe, γ.target] at h2
      exact h2
    refine ⟨(Γ 1).1, Or.inl hΓ1, ⟨⟨⟨fun t => (Γ t).1, continuous_subtype_val.comp Γ.continuous⟩, ?_, rfl⟩⟩⟩
    show (Γ 0).1 = x
    rw [hΓ0]
  · have : ∃ j, c x = a j := by
      by_contra hne
      push Not at hne
      exact hx hne
    obtain ⟨j, hj⟩ := this
    exact ⟨x, Or.inr (mem_iUnion.2 ⟨j, hj⟩), Joined.refl x⟩

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
