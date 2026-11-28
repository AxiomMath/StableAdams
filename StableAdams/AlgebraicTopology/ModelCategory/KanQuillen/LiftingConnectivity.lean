module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting against low-dimensional boundaries gives connectivity

For a map `a : K ⟶ L` of Kan complexes with the right lifting property against the boundary
inclusions `∂Δ[k] ⟶ Δ[k]` for all `k ≤ n`:

* `mapπ_surjective_of_hasLiftingProperty`: `π_k a` is surjective at every vertex (lifting against
  `∂Δ[k]`);
* `mapπ_injective_of_hasLiftingProperty`: `π_k a` is injective at every vertex (lifting against
  `∂Δ[k+1]`);
* **`isConnectedMap_of_hasLiftingProperty`**: `a` is `n`-connected (`IsConnectedMap n a`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor

variable {K L : SSet.{u}} [KanComplex K] [KanComplex L] (a : K ⟶ L)

lemma boundary_ι_comp_ptSimplex {X : SSet.{u}} {k : ℕ} {x : X _⦋0⦌} (s : X.PtSimplex k x) :
    (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ s.map = SSet.const x := by
  rw [s.comm, Subcomplex.ofSimplex_ι, comp_const]

/-- Surjectivity on `π_k` from lifting against `∂Δ[k]`. -/
theorem mapπ_surjective_of_hasLiftingProperty (k : ℕ)
    (h : HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι a) (x : K _⦋0⦌) :
    Function.Surjective (KanCx.mapπ (n := k) a (rfl : a.app _ x = a.app _ x)) := by
  intro b
  obtain ⟨b, rfl⟩ := KanCx.π.mk_surjective b
  have sq : CommSq (SSet.const x) (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι a b.map :=
    ⟨by rw [boundary_ι_comp_ptSimplex, const_comp]⟩
  refine ⟨KanCx.π.mk (mkPt x sq.lift sq.fac_left), ?_⟩
  rw [KanCx.mapπ_mk]
  congr 1
  ext : 1
  exact sq.fac_right

/-- Injectivity on `π_k` from lifting against `∂Δ[k+1]`. -/
theorem mapπ_injective_of_hasLiftingProperty (k : ℕ)
    (h : HasLiftingProperty (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι a) (x : K _⦋0⦌) :
    Function.Injective (KanCx.mapπ (n := k) a (rfl : a.app _ x = a.app _ x)) := by
  intro c c' hcc'
  obtain ⟨s, rfl⟩ := KanCx.π.mk_surjective c
  obtain ⟨s', rfl⟩ := KanCx.π.mk_surjective c'
  rw [KanCx.mapπ_mk, KanCx.mapπ_mk, KanCx.π.mk_eq_mk_iff] at hcc'
  obtain ⟨r⟩ := hcc'
  -- the boundary data `(s, s', const, …)`
  obtain ⟨t, ht₀, ht₁, htj⟩ : ∃ t : (∂Δ[k + 1] : SSet.{u}) ⟶ K,
      boundary.ι 0 ≫ t = s.map ∧ boundary.ι 1 ≫ t = s'.map ∧
        ∀ j : Fin (k + 2), 1 < j.val → boundary.ι j ≫ t = SSet.const x := by
    obtain _ | m := k
    · obtain ⟨t, h₁, h₀⟩ := boundary₁_exists_desc (X := K) (yonedaEquiv s'.map)
        (yonedaEquiv s.map)
      refine ⟨t, ?_, ?_, fun j hj => absurd j.isLt (by omega)⟩
      · rw [h₀, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      · rw [h₁, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · let f : Fin (m + 3) → ((Δ[m + 1] : SSet.{u}) ⟶ K) := fun j =>
        if j.val = 0 then s.map else if j.val = 1 then s'.map else SSet.const x
      obtain ⟨t, ht⟩ := boundary_exists_desc f (fun j l hjl => by
        have := Fin.lt_def.1 hjl
        simp only [f]
        split_ifs <;> first | omega | simp)
      refine ⟨t, ?_, ?_, fun j hj => ?_⟩
      · rw [ht]; simp [f]
      · rw [ht]; simp [f]
      · rw [ht]
        simp only [f]
        rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  have key : ∀ j : Fin (k + 2), stdSimplex.δ j ≫ r.map = boundary.ι j ≫ t ≫ a := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rw [← Category.assoc, ht₀]
      exact r.δ_castSucc_map
    by_cases hj1 : j = 1
    · subst hj1
      rw [← Category.assoc, ht₁]
      exact r.δ_succ_map
    have hj : 1 < j.val := by
      have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext (by rw [h]; simp))
      omega
    rw [r.δ_map_of_gt j (by rw [Fin.lt_def]; simpa using hj), ← Category.assoc, htj j hj,
      const_comp]
  have sq : CommSq t (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι a r.map :=
    ⟨boundary.hom_ext fun j => by rw [boundary.ι_ι_assoc, key]⟩
  have hl : ∀ j : Fin (k + 2), stdSimplex.δ j ≫ sq.lift = boundary.ι j ≫ t := fun j => by
    rw [← boundary.ι_ι, Category.assoc, sq.fac_left]
  refine KanCx.π.mk_eq_mk_iff.2 ⟨{
    map := sq.lift
    δ_castSucc_map := by rw [hl]; exact ht₀
    δ_succ_map := by rw [hl]; exact ht₁
    δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj => by
      rw [hl, htj j (by rw [Fin.lt_def] at hj; simpa using hj)] }⟩

lemma π0Equiv_pt0 {X : SSet.{u}} [KanComplex X] (x y : X _⦋0⦌) :
    π0Equiv x (KanCx.π.mk (pt0 x y)) = π₀.mk y := by
  rw [π0Equiv_mk]
  exact congrArg π₀.mk (Equiv.apply_symm_apply _ _)

/-- **Connectivity from lifting against boundaries.** A map of Kan complexes with the right
lifting property against `∂Δ[k] ⟶ Δ[k]` for every `k ≤ n` is `n`-connected. -/
theorem isConnectedMap_of_hasLiftingProperty (n : ℕ)
    (h : ∀ k ≤ n, HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι a) :
    IsConnectedMap n a := by
  refine ⟨?_, fun hn => ?_, fun k x hk =>
    ⟨mapπ_injective_of_hasLiftingProperty a (k + 1) (h _ (by omega)) x,
      mapπ_surjective_of_hasLiftingProperty a (k + 1) (h _ (by omega)) x⟩,
    fun k x hk => mapπ_surjective_of_hasLiftingProperty a (k + 1) (h _ (by omega)) x⟩
  · intro c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    have hI : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) := by
      rw [boundary_zero]; exact Subcomplex.isInitialBot
    have := h 0 (Nat.zero_le _)
    have sq : CommSq (hI.to K) (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι a
        (yonedaEquiv.symm y) := ⟨hI.hom_ext _ _⟩
    refine ⟨π₀.mk (yonedaEquiv sq.lift), ?_⟩
    rw [SSet.mapπ₀_mk, ← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  · intro c c' hcc'
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    obtain ⟨x', rfl⟩ := π₀.mk_surjective c'
    have hinj := mapπ_injective_of_hasLiftingProperty a 0 (h 1 hn) x
    have e : KanCx.mapπ a (rfl : a.app _ x = a.app _ x) (KanCx.π.mk (pt0 x x)) =
        KanCx.mapπ a (rfl : a.app _ x = a.app _ x) (KanCx.π.mk (pt0 x x')) := by
      apply (π0Equiv (a.app _ x)).injective
      rw [π0Equiv_naturality, π0Equiv_naturality, π0Equiv_pt0, π0Equiv_pt0]
      exact hcc'
    have := congrArg (π0Equiv x) (hinj e)
    rwa [π0Equiv_pt0, π0Equiv_pt0] at this

end StableAdams.ArithmeticFractureSquare.BKCompleteness
