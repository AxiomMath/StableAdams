module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.PiBijectiveFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degreewise key lemma: lifting against `∂Δ[m]` for `m ≤ N`

For a Kan fibration `p : E ⟶ B` between Kan complexes (arbitrary universe `u`) and `N : ℕ`, suppose:

* `π₀(p)` is surjective, and injective if `0 < N`;
* at **every** vertex `e`, `π_{k+1}(p, e)` is surjective for `k + 1 ≤ N` and injective for `k + 1 < N`.

Then `p` has the right lifting property against every `∂Δ[m] ⟶ Δ[m]` with `m ≤ N` (`hasLiftingProperty_boundary`).

This is the key lemma `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_of_kanW` with its hypotheses split by degree. The
generic steps are reused unchanged (`liftsFrom_const`, `liftsFrom_of_fill`, `liftsFrom_of_faces`,
`hasLiftingProperty_of_liftsFrom`, `nonempty_relStruct₀_iff_π₀`, `δ_boundary_ι_last`). Only the three
`KanW`-consuming steps (`exists_relStruct_of_kanW`, `relStruct_of_kanW`, `exists_fill_of_kanW`) are restated with
the degreewise hypotheses; their proofs are the same. Lifting against `∂Δ[m]` uses only surjectivity in
degree `m` and injectivity in degree `m - 1`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ConnectiveComplexKTheory.Connectivity

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable {E B : SSet.{u}} (p : E ⟶ B) [KanComplex E] [KanComplex B]

/-- The degreewise connectivity hypotheses on a map, at every vertex of its source. -/
structure DegConn (N : ℕ) : Prop where
  surj₀ : Function.Surjective (SSet.mapπ₀ p)
  inj₀ : 0 < N → Function.Injective (SSet.mapπ₀ p)
  surj : ∀ (k : ℕ) (e : E _⦋0⦌), k + 1 ≤ N →
    Function.Surjective (KanCx.mapπ (n := k + 1) p (rfl : p.app _ e = _))
  inj : ∀ (k : ℕ) (e : E _⦋0⦌), k + 1 < N →
    Function.Injective (KanCx.mapπ (n := k + 1) p (rfl : p.app _ e = _))

variable {p}

lemma exists_relStruct_deg {N : ℕ} (hp : DegConn p N) {m : ℕ} (hm : m ≤ N) (e : E _⦋0⦌)
    (b : B.PtSimplex m (p.app _ e)) :
    ∃ s : E.PtSimplex m e, Nonempty (PtSimplex.RelStruct (KanCx.push p rfl s) b 0) := by
  obtain _ | m := m
  · obtain ⟨c, hc⟩ := hp.surj₀ (π₀.mk (yonedaEquiv b.map))
    obtain ⟨a, rfl⟩ := π₀.mk_surjective c
    refine ⟨pt0 e a, (nonempty_relStruct₀_iff_π₀ _ _).2 ?_⟩
    rw [SSet.mapπ₀_mk] at hc
    rw [← hc, KanCx.push_map, yonedaEquiv_comp]
    change π₀.mk (p.app _ (yonedaEquiv (yonedaEquiv.symm a))) = _
    rw [Equiv.apply_symm_apply]
  · obtain ⟨c, hc⟩ := hp.surj m e hm (KanCx.π.mk b)
    obtain ⟨s, rfl⟩ := KanCx.π.mk_surjective c
    exact ⟨s, KanCx.π.mk_eq_mk_iff.1 hc⟩

lemma relStruct_deg {N : ℕ} (hp : DegConn p N) {m : ℕ} (hm : m < N) {e : E _⦋0⦌} (u : E.PtSimplex m e)
    (h : Nonempty (PtSimplex.RelStruct
      (RelativeMorphism.const : B.PtSimplex m (p.app _ e)) (KanCx.push p rfl u) 0)) :
    Nonempty (PtSimplex.RelStruct (RelativeMorphism.const : E.PtSimplex m e) u 0) := by
  obtain _ | m := m
  · rw [nonempty_relStruct₀_iff_π₀] at h ⊢
    apply hp.inj₀ hm
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← yonedaEquiv_comp, ← yonedaEquiv_comp]
    simpa only [RelativeMorphism.const_map, const_comp, KanCx.push_map] using h
  · apply KanCx.π.mk_eq_mk_iff.1
    apply hp.inj m e hm
    rw [KanCx.mapπ_mk, KanCx.mapπ_mk, KanCx.push_const]
    exact KanCx.π.mk_eq_mk_iff.2 h

lemma exists_fill_deg {N : ℕ} (hp : DegConn p N) {n : ℕ} (hn : n < N) (e : E _⦋0⦌)
    (t : (∂Δ[n + 1] : SSet.{u}) ⟶ E)
    (ht : ∀ j : Fin (n + 2), j ≠ Fin.last _ → boundary.ι j ≫ t = SSet.const e)
    (b : Δ[n + 1] ⟶ B) (hb : (∂Δ[n + 1]).ι ≫ b = t ≫ p) :
    ∃ w : Δ[n + 1] ⟶ E, (∂Δ[n + 1]).ι ≫ w = t := by
  let u : E.PtSimplex n e :=
    { map := boundary.ι (Fin.last _) ≫ t
      comm := by
        obtain _ | n := n
        · exact boundary.hom_ext₀
        · refine boundary.hom_ext fun k => ?_
          rw [boundary.ι_ι_assoc, ← Category.assoc, δ_boundary_ι_last, Category.assoc,
            ht _ (Fin.castSucc_lt_last k).ne, comp_const, Subcomplex.ofSimplex_ι, comp_const,
            comp_const] }
  have hbj : ∀ j, stdSimplex.δ j ≫ b = boundary.ι j ≫ t ≫ p := fun j => by
    rw [← boundary.ι_ι_assoc, hb]
  let rB : PtSimplex.RelStruct (RelativeMorphism.const : B.PtSimplex n (p.app _ e))
      (KanCx.push p rfl u) (Fin.last n) :=
    { map := b
      δ_castSucc_map := by
        rw [hbj, ← Category.assoc, ht _ (Fin.castSucc_lt_last _).ne, const_comp]
        rfl
      δ_succ_map := by
        rw [hbj, Fin.succ_last]
        rfl
      δ_map_of_lt j hj := by
        rw [hbj, ← Category.assoc, ht j (hj.trans (Fin.castSucc_lt_last _)).ne, const_comp]
      δ_map_of_gt j hj := absurd hj (by rw [Fin.succ_last]; exact not_lt.2 (Fin.le_last j)) }
  obtain ⟨r⟩ := relStruct_deg hp hn u ⟨KanCx.Rel.toZero rB⟩
  let r' := KanCx.Rel.ofZero r (Fin.last n)
  refine ⟨r'.map, boundary.hom_ext fun j => ?_⟩
  rw [boundary.ι_ι_assoc]
  by_cases hj : j = Fin.last _
  · subst hj
    rw [← Fin.succ_last, r'.δ_succ_map]
    rfl
  · rw [ht j hj]
    rcases (Fin.le_castSucc_iff.2 (by rw [Fin.succ_last]; exact lt_of_le_of_ne (Fin.le_last j) hj)).lt_or_eq
      with hj' | hj'
    · exact r'.δ_map_of_lt j hj'
    · rw [hj', r'.δ_castSucc_map]
      rfl

variable [Fibration p]

/-- **The degreewise key lemma.** -/
theorem hasLiftingProperty_boundary {N : ℕ} (hp : DegConn p N) {m : ℕ} (hm : m ≤ N) :
    HasLiftingProperty (boundary.{u} m).ι p := by
  apply hasLiftingProperty_of_liftsFrom
  obtain _ | n := m
  · intro t b hb
    obtain ⟨c, -⟩ := hp.surj₀ (π₀.mk (yonedaEquiv b))
    obtain ⟨a, -⟩ := π₀.mk_surjective c
    obtain rfl : t = SSet.const a := boundary.hom_ext₀
    exact liftsFrom_const 0 a (exists_relStruct_deg hp (Nat.zero_le _) a) b hb
  · exact liftsFrom_of_faces (fun e t' ht' => liftsFrom_of_fill e t'
      (ht' 0 (Fin.last_pos (n := n)).ne) (exists_fill_deg hp (Nat.lt_of_succ_le hm) e t' ht')
      (liftsFrom_const _ e (exists_relStruct_deg hp hm e)))

end StableAdams.ConnectiveComplexKTheory.Connectivity
