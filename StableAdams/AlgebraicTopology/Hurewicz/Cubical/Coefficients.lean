module

public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.BasepointChange
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Based.HomotopyClass
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Hurewicz map with coefficients is injective on `π_n ⊗ R`

For `X` with `π_k(X, x) = 0` for
`k < n + 2` and every commutative ring `R` (in universe `u`, no flatness needed), the
`R`-linear extension of the cubical Hurewicz map

  `hurewiczR : R ⊗_ℤ π_{n+2}(X, x) ⟶ H^□_{n+2}(X; R)`

is injective (`hurewiczR_injective`); hence `H_{n+2}(X; R) = 0` forces `R ⊗_ℤ π_{n+2}(X, x) = 0`
for Mathlib's singular homology (`subsingleton_tensor_of_isZero`).

Route. As in the Tau Ceti cubical Hurewicz theorem and its universe-`u`
version `cubicalHurewiczAddEquivU`, but with coefficients `R`: the
based-class map `basedClassHomR : N^□_{n+2}(X; R) ⟶ R ⊗ π_{n+2}`, `c ↦ 1 ⊗ [c]` on based cubes,
kills boundaries of combinations of based cubes (integral face relation, tensored with `R`);
Eilenberg's based-cube deformation retracts every boundary onto such a boundary.

Instead of the integral Hurewicz isomorphism followed
by the flat coefficient comparison `H_n(C; ℤ) ⊗ R ≅ H_n(C; R)`, the injectivity of
`π_n ⊗ R → H_n(C; R)` is proved directly with coefficients `R` (surjectivity holds as well, by
`ConnectedCover.mem_span_cubicalHurewicz`).

Adapted from Tau Ceti (Apache 2.0).
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti TensorProduct
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare.SimpleRAcyclic

open StableAdams.ArithmeticFractureSquare.ConnectedCover

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}

open NormalizedCubicalChain SingularCube in
/-- The based-class map with coefficients `R`: a based cube goes to `1 ⊗` its class, every other
cube to zero. -/
def basedClassHomR (x : X) (n : ℕ) :
    NormalizedCubicalChain X R (n + 2) →ₗ[R]
      R ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x) :=
  (CubicalChain.degenerate X R (n + 2)).liftQ
    (Finsupp.linearCombination R fun c ↦ (1 : R) ⊗ₜ[ℤ] Additive.ofMul (basedClass x c)) <| by
      rw [CubicalChain.degenerate_def, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      simp [basedClass_of_isDegenerate hc]

open NormalizedCubicalChain SingularCube in
theorem basedClassHomR_ofCube (c : SingularCube X (n + 2)) :
    basedClassHomR R x n (ofCube X R c) = (1 : R) ⊗ₜ[ℤ] Additive.ofMul (basedClass x c) := by
  simp [basedClassHomR, ofCube_def]

open NormalizedCubicalChain SingularCube in
/-- The face relation with coefficients `R`, from integral version. -/
theorem basedClassHomR_boundary_ofCube {c : SingularCube X (n + 3)}
    (hc : c.IsBased (n + 2) x) :
    basedClassHomR R x n (boundary X R (n + 2) (ofCube X R c)) = 0 := by
  have h := basedClassHom_boundary_ofCube (x := x) hc
  rw [NormalizedCubicalChain.boundary_ofCube] at h ⊢
  simp only [map_sum, map_smul, map_sub, basedClassHom_ofCube] at h
  simp only [map_sum, map_smul, map_sub, basedClassHomR_ofCube]
  have h' := congrArg (fun v => (1 : R) ⊗ₜ[ℤ] v) h
  simp only [tmul_sum, tmul_smul, tmul_sub, tmul_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h'
  rw [← Int.cast_smul_eq_zsmul R]
  norm_num

open NormalizedCubicalChain SingularCube in
theorem basedClassHomR_boundary_of_mem_span {g : NormalizedCubicalChain X R (n + 3)}
    (hg : g ∈ Submodule.span R (ofCube X R '' {c | c.IsBased (n + 2) x})) :
    basedClassHomR R x n (boundary X R (n + 2) g) = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact basedClassHomR_boundary_ofCube R hc
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul a _ _ h => simp [h]

/-! ### Based cycles -/

/-- The chain-level identification of the cubical chain complex. -/
abbrev chainEquivR (n : ℕ) : (KC R X).X n ≃ₗ[R] NormalizedCubicalChain X R n :=
  normalizedCubicalChainComplexXEquiv (TopCat.of X) n

/-- The `R`-span of the `(n + 2)`-based cubes. -/
abbrev basedSpan (x : X) (n : ℕ) : Submodule R (NormalizedCubicalChain X R (n + 2)) :=
  Submodule.span R (NormalizedCubicalChain.ofCube X R '' {c | c.IsBased (n + 2) x})

theorem boundary_eq_zero_of_mem_basedSpan {g : NormalizedCubicalChain X R (n + 2)}
    (hg : g ∈ basedSpan R x n) :
    NormalizedCubicalChain.boundary X R (n + 1) g = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨c, hc, rfl⟩ := hg
      let p : Ω^ (Fin (n + 2)) X x := ⟨c, SingularCube.isBased_iff_mem_genLoop.1 hc⟩
      exact GenLoop.boundary_ofCube_eq_zero R p
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

/-- A combination of based cubes as a cycle. -/
def basedCycleR (g : NormalizedCubicalChain X R (n + 2)) (hg : g ∈ basedSpan R x n) :
    (KC R X).cycles (n + 2) :=
  (KC R X).moduleCatCyclesMk ((chainEquivR R (n + 2)).symm g) (n + 1) (by simp)
    (by
      apply (chainEquivR R (n + 1)).injective
      rw [normalizedCubicalChainComplexXEquiv_d_apply, LinearEquiv.apply_symm_apply,
        boundary_eq_zero_of_mem_basedSpan R hg, map_zero])

theorem iCycles_basedCycleR (g : NormalizedCubicalChain X R (n + 2)) (hg : g ∈ basedSpan R x n) :
    chainEquivR R (n + 2) ((KC R X).iCycles (n + 2) (basedCycleR R g hg)) = g := by
  rw [basedCycleR, HomologicalComplex.iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]

theorem basedCycleR_add (a b : NormalizedCubicalChain X R (n + 2)) (ha : a ∈ basedSpan R x n)
    (hb : b ∈ basedSpan R x n) :
    basedCycleR R (a + b) (Submodule.add_mem _ ha hb) =
      basedCycleR R a ha + basedCycleR R b hb := by
  apply (KC R X).moduleCat_iCycles_injective
  apply (chainEquivR R (n + 2)).injective
  simp only [map_add, iCycles_basedCycleR]

theorem basedCycleR_smul (r : R) (a : NormalizedCubicalChain X R (n + 2))
    (ha : a ∈ basedSpan R x n) :
    basedCycleR R (r • a) (Submodule.smul_mem _ r ha) = r • basedCycleR R a ha := by
  apply (KC R X).moduleCat_iCycles_injective
  apply (chainEquivR R (n + 2)).injective
  simp only [map_smul, iCycles_basedCycleR]

theorem basedCycleR_zero :
    basedCycleR R (x := x) (0 : NormalizedCubicalChain X R (n + 2)) (Submodule.zero_mem _) = 0 := by
  apply (KC R X).moduleCat_iCycles_injective
  apply (chainEquivR R (n + 2)).injective
  simp only [map_zero, iCycles_basedCycleR]

/-! ### The Hurewicz map with coefficients -/

/-- **The Hurewicz map with coefficients** `R ⊗_ℤ π_{n+2}(X, x) ⟶ H^□_{n+2}(X; R)`, the `R`-linear
extension of the cubical Hurewicz homomorphism. -/
def hurewiczR (x : X) (n : ℕ) :
    R ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x) →ₗ[R] (KC R X).homology (n + 2) :=
  LinearMap.liftBaseChange R (HomotopyGroup.cubicalHurewiczHom (x := x) R (n + 1)).toIntLinearMap

theorem hurewiczR_tmul (r : R) (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    hurewiczR R x n (r ⊗ₜ[ℤ] a) = r • HomotopyGroup.cubicalHurewiczHom R (n + 1) a := by
  rw [hurewiczR, LinearMap.liftBaseChange_tmul]
  rfl

/-- Every element of `R ⊗ π_{n+2}` is the based class of a combination of based cubes, whose
homology class is its Hurewicz image. -/
theorem exists_basedChain (t : R ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    ∃ (g : NormalizedCubicalChain X R (n + 2)) (hg : g ∈ basedSpan R x n),
      basedClassHomR R x n g = t ∧
        hurewiczR R x n t = (KC R X).homologyπ (n + 2) (basedCycleR R g hg) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, map_zero _, ?_⟩
    rw [basedCycleR_zero, map_zero, map_zero]
  | tmul r a =>
    induction a using Additive.rec with
    | ofMul q =>
      induction q using Quotient.inductionOn with
      | _ p =>
        have hp : SingularCube.IsBased (n + 2) x (p : SingularCube X (n + 2)) :=
          SingularCube.isBased_iff_mem_genLoop.2 p.2
        have hg1 : NormalizedCubicalChain.ofCube X R (p : SingularCube X (n + 2)) ∈
            basedSpan R x n := Submodule.subset_span ⟨_, hp, rfl⟩
        refine ⟨r • NormalizedCubicalChain.ofCube X R (p : SingularCube X (n + 2)),
          Submodule.smul_mem _ r hg1, ?_, ?_⟩
        · rw [map_smul, basedClassHomR_ofCube, SingularCube.basedClass_of_isBased hp,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        · rw [hurewiczR_tmul, basedCycleR_smul R r _ hg1, map_smul]
          refine congrArg (r • ·) ?_
          refine (HomotopyGroup.cubicalHurewiczHom_apply R (n + 1) _).trans
            ((HomotopyGroup.cubicalHurewicz_mk R (n + 1) p).trans ?_)
          refine (GenLoop.homologyπ_eq_cubicalHurewicz R p ?_).symm
          apply (chainEquivR R (n + 2)).injective
          rw [iCycles_basedCycleR]
          exact (normalizedCubicalChainComplexXEquiv_apply (TopCat.of X) (n + 2) _).symm
  | add s t hs ht =>
    obtain ⟨g₁, hg₁, h₁, h₁'⟩ := hs
    obtain ⟨g₂, hg₂, h₂, h₂'⟩ := ht
    refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, by rw [map_add, h₁, h₂], ?_⟩
    rw [map_add, h₁', h₂', basedCycleR_add, map_add]

/-- **The Hurewicz map with coefficients is injective** when `π_k(X, x) = 0` for `k < n + 2`. -/
theorem hurewiczR_injective (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Function.Injective (hurewiczR R x n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro t ht
  obtain ⟨g, hg, hgt, hht⟩ := exists_basedChain R t
  rw [LinearMap.mem_ker, hht] at ht
  obtain ⟨b, hb⟩ := ((KC R X).moduleCat_homologyπ_eq_zero_iff (m := n + 3) (by simp)
    (basedCycleR R g hg)).1 ht
  have hboundary :
      NormalizedCubicalChain.boundary X R (n + 2) (chainEquivR R (n + 3) b) = g := by
    have hi := congrArg (fun z ↦ chainEquivR R (n + 2) ((KC R X).iCycles (n + 2) z)) hb
    simp only at hi
    rw [iCycles_basedCycleR] at hi
    rw [← hi]
    refine (normalizedCubicalChainComplexXEquiv_d_apply (TopCat.of X) (n + 2) b).symm.trans ?_
    exact congrArg (chainEquivR R (n + 2))
      (ConcreteCategory.congr_hom (HomologicalComplex.toCycles_i (KC R X) (n + 3) (n + 2)) b).symm
  let D := basedCubeDeformation hX
  have hfix : ∀ g' ∈ basedSpan R x n, D.endChain R (n + 2) g' = g' := by
    intro g' hg'
    induction hg' using Submodule.span_induction with
    | mem g' hg' =>
      obtain ⟨c, hc, rfl⟩ := hg'
      rw [D.endChain_ofCube, D.endCube_of_isBased hc]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul r a _ ha => rw [map_smul, ha]
  rw [Submodule.mem_bot, ← hgt, ← hfix g hg, ← hboundary, ← D.boundary_endChain]
  exact basedClassHomR_boundary_of_mem_span R (D.endChain_mem_span R _)

/-- **`H_{n+2}(X; R) = 0` forces `R ⊗_ℤ π_{n+2}(X, x) = 0`** (Mathlib singular homology) when
`π_k(X, x) = 0` for `k < n + 2`. -/
theorem subsingleton_tensor_of_isZero
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (n + 2)).obj
      (ModuleCat.of R R)).obj (TopCat.of X))) :
    Subsingleton (R ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x)) := by
  have hc : IsZero ((KC R X).homology (n + 2)) :=
    h.of_iso (singularCubicalHomologyIso R (TopCat.of X) (n + 2)).symm
  have := ModuleCat.subsingleton_of_isZero hc
  exact ⟨fun a b => hurewiczR_injective R hX (Subsingleton.elim _ _)⟩

end StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
