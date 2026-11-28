module

public import StableAdams.Topology.Sheaves.SingularCohomology.LocallyZeroQuotient
public import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.ShrinkingLemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Gluing of singular cochains modulo locally zero ones over paracompact opens

The gluing half of the sheaf condition for
`Qⁿ = Cⁿ / Cⁿ₀`: if the open `U` is paracompact and normal (e.g. every open of a metrizable space),
compatible sections of `Qⁿ` on an open cover of `U` glue. Proof: refine the cover to a locally finite one, shrink it
to a closed cover `C_i ⊆ V_i`, choose representatives `c_i`, and set `c(σ) = c_i(σ)` for any `i` with
`σ ⊆ V_i` and `σ ∩ C_i ≠ ∅`. Near a point `x`, only the finitely many `C_i` through `x` can meet small
simplices, and the `c_i` for these agree with `c_j` on a common neighbourhood of `x`.

* `simpPt`, `simplex_ext`, `simpLift`, `simpLift_pt`: singular simplices of opens through their points;
* **`qPre_glue`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Set StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}}

/-- The point map of a singular `n`-simplex of an open. -/
def simpPt {n : ℕ} {W : Opens X} (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌)
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) : W :=
  (TopCat.of W).toSSetObjEquiv (op ⦋n⦌) σ t

lemma simplex_ext {n : ℕ} {W : Opens X} {σ σ' : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌}
    (h : ∀ t, (simpPt σ t).1 = (simpPt σ' t).1) : σ = σ' := by
  apply ((TopCat.of W).toSSetObjEquiv (op ⦋n⦌)).injective
  ext t
  exact h t

/-- Lift a simplex of `W` lying in `V` to a simplex of `V`. -/
def simpLift {n : ℕ} {W : Opens X} (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌) (V : Opens X)
    (h : ∀ t, (simpPt σ t).1 ∈ V) : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌ :=
  ((TopCat.of V).toSSetObjEquiv (op ⦋n⦌)).symm
    ⟨fun t => ⟨(simpPt σ t).1, h t⟩,
      (continuous_subtype_val.comp ((TopCat.of W).toSSetObjEquiv (op ⦋n⦌) σ).continuous).subtype_mk _⟩

lemma simpLift_pt {n : ℕ} {W : Opens X} (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌) (V : Opens X)
    (h : ∀ t, (simpPt σ t).1 ∈ V) (t) : (simpPt (simpLift σ V h) t).1 = (simpPt σ t).1 := by
  unfold simpPt simpLift
  rw [Equiv.apply_symm_apply]
  rfl

lemma inclOp_pt {n : ℕ} {V U : Opens X} (h : V ⟶ U) (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌) (t) :
    (simpPt ((TopCat.toSSet.map (inclOp h)).app _ σ) t).1 = (simpPt σ t).1 := rfl

variable (k : Type u) [Field k]

/-- **Gluing for `Qⁿ` over a paracompact normal open.** -/
theorem qPre_glue (n : ℕ) {U : Opens X} [ParacompactSpace U] [NormalSpace U] {ι : Type*} (V : ι → Opens X)
    (hV : ∀ i, V i ≤ U) (hcov : ∀ x ∈ U, ∃ i, x ∈ V i) (q : ∀ i, (qPre (X := X) k n).obj (op (V i)))
    (hq : ∀ i j, (qPre k n).map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (q i) =
      (qPre k n).map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (q j)) :
    ∃ s : (qPre (X := X) k n).obj (op U), ∀ i, (qPre k n).map (homOfLE (hV i)).op s = q i := by
  classical
  -- the cover of the subspace `U`, refined and shrunk
  let u : ι → Set U := fun i => Subtype.val ⁻¹' (V i : Set X)
  have uo : ∀ i, IsOpen (u i) := fun i => (V i).isOpen.preimage continuous_subtype_val
  have uc : ⋃ i, u i = univ := eq_univ_of_forall fun y => by
    obtain ⟨i, hi⟩ := hcov y.1 y.2
    exact mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨w, wo, wU, wlf, wsub⟩ := precise_refinement u uo uc
  obtain ⟨v, vU, -, vcl⟩ := exists_iUnion_eq_closure_subset wo (fun y => wlf.point_finite y) wU
  let C : ι → Set U := fun i => closure (v i)
  have Clf : LocallyFinite C := wlf.subset vcl
  have CV : ∀ i y, y ∈ C i → y.1 ∈ V i := fun i y hy => wsub i (vcl i hy)
  have Ccov : ∀ y : U, ∃ i, y ∈ C i := fun y => by
    have : y ∈ ⋃ i, v i := vU ▸ mem_univ y
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact ⟨i, subset_closure hi⟩
  -- representatives
  have hrep : ∀ i, ∃ c : (cochPre (X := X) k n).obj (op (V i)), (QuotientAddGroup.mk c : _ ⧸ _) = q i :=
    fun i => QuotientAddGroup.mk_surjective (q i)
  choose c hc using hrep
  -- the glued cochain
  let good : ι → (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ → Prop := fun i σ =>
    (∀ t, (simpPt σ t).1 ∈ V i) ∧ ∃ t, simpPt σ t ∈ C i
  let g : (cochPre (X := X) k n).obj (op U) := fun σ =>
    if h : ∃ i, good i σ then c h.choose (simpLift σ (V h.choose) h.choose_spec.1) else 0
  refine ⟨QuotientAddGroup.mk g, fun j => ?_⟩
  rw [← hc j]
  change (QuotientAddGroup.mk ((cochPre k n).map (homOfLE (hV j)).op g) : _ ⧸ _) = QuotientAddGroup.mk (c j)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  intro x hxj
  let xU : U := ⟨x, hV j hxj⟩
  -- local finiteness at `x`
  obtain ⟨tN, htN, hSfin⟩ := Clf xU
  obtain ⟨N0, hN0t, hN0o, hxN0⟩ := mem_nhds_iff.1 htN
  let S : Set ι := {i | (C i ∩ tN).Nonempty}
  let Sout : Set ι := {i | i ∈ S ∧ xU ∉ C i}
  let Sin : Set ι := {i | i ∈ S ∧ xU ∈ C i}
  let O : Set U := N0 ∩ ⋂ i ∈ Sout, (C i)ᶜ
  have hOo : IsOpen O := hN0o.inter ((hSfin.subset (t := Sout) fun i hi => hi.1).isOpen_biInter fun i _ =>
    isClosed_closure.isOpen_compl)
  -- agreement neighbourhoods
  have hagree : ∀ i, xU ∈ C i → ∃ W : Opens X, W ≤ V i ⊓ V j ∧ x ∈ W ∧
      ∀ τ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌, ∀ (hi : ∀ t, (simpPt τ t).1 ∈ V i)
        (hj : ∀ t, (simpPt τ t).1 ∈ V j), c i (simpLift τ (V i) hi) = c j (simpLift τ (V j) hj) := by
    intro i hxi
    have h0 := hq i j
    rw [← hc i, ← hc j] at h0
    change (QuotientAddGroup.mk ((cochPre k n).map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (c i)) : _ ⧸ _) =
      QuotientAddGroup.mk ((cochPre k n).map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (c j)) at h0
    have hmem := (QuotientAddGroup.eq_iff_sub_mem).1 h0
    obtain ⟨W, h, hxW, e⟩ := hmem x ⟨CV i xU hxi, hxj⟩
    refine ⟨W, leOfHom h, hxW, fun τ hi hj => ?_⟩
    have e' := congrFun (congrArg (fun f => (f : _ → k)) e) τ
    change c i ((TopCat.toSSet.map (inclOp (h ≫ homOfLE inf_le_left))).app _ τ) -
      c j ((TopCat.toSSet.map (inclOp (h ≫ homOfLE inf_le_right))).app _ τ) = 0 at e'
    rw [sub_eq_zero] at e'
    convert e' using 2 <;> exact simplex_ext fun t => by rw [simpLift_pt]; rfl
  choose! Wf hWfle hxWf hWfag using hagree
  let Wset : Set X := (V j : Set X) ∩ Subtype.val '' O ∩ ⋂ i ∈ Sin, (Wf i : Set X)
  have hWo : IsOpen Wset := ((V j).isOpen.inter (U.isOpen.isOpenMap_subtype_val O hOo)).inter
    ((hSfin.subset (t := Sin) fun i hi => hi.1).isOpen_biInter fun i _ => (Wf i).isOpen)
  let W : Opens X := ⟨Wset, hWo⟩
  have hWj : W ≤ V j := fun y hy => hy.1.1
  have hxO : xU ∈ O := ⟨hxN0, mem_iInter₂.2 fun i hi => hi.2⟩
  refine ⟨W, homOfLE hWj, ⟨⟨hxj, xU, hxO, rfl⟩, mem_iInter₂.2 fun i hi => hxWf i hi.2⟩, ?_⟩
  funext τ
  -- the simplex in `U`
  let σ := (TopCat.toSSet.map (inclOp (homOfLE (hV j)))).app _ ((TopCat.toSSet.map (inclOp (homOfLE hWj))).app _ τ)
  have hσpt : ∀ t, (simpPt σ t).1 = (simpPt τ t).1 := fun t => rfl
  have hσO : ∀ t, simpPt σ t ∈ O := fun t => by
    obtain ⟨y, hyO, hy⟩ := (simpPt τ t).2.1.2
    have : y = simpPt σ t := Subtype.ext hy
    exact this ▸ hyO
  have hkey : ∀ i t, simpPt σ t ∈ C i → xU ∈ C i ∧ ∀ t', (simpPt τ t').1 ∈ Wf i := by
    intro i t hit
    have hiS : i ∈ S := ⟨simpPt σ t, hit, hN0t (hσO t).1⟩
    have hxi : xU ∈ C i := by
      by_contra hn
      exact mem_iInter₂.1 (hσO t).2 i ⟨hiS, hn⟩ hit
    exact ⟨hxi, fun t' => mem_iInter₂.1 (simpPt τ t').2.2 i ⟨hiS, hxi⟩⟩
  have hval : ∀ i (hg : good i σ), c i (simpLift σ (V i) hg.1) =
      c j ((TopCat.toSSet.map (inclOp (homOfLE hWj))).app _ τ) := by
    intro i hg
    obtain ⟨t, ht⟩ := hg.2
    obtain ⟨hxi, hτW⟩ := hkey i t ht
    let τ' := simpLift τ (Wf i) hτW
    have hi : ∀ t, (simpPt τ' t).1 ∈ V i := fun t => (hWfle i hxi ((simpPt τ' t).2)).1
    have hj : ∀ t, (simpPt τ' t).1 ∈ V j := fun t => (hWfle i hxi ((simpPt τ' t).2)).2
    have := hWfag i hxi τ' hi hj
    convert this using 2
    · exact simplex_ext fun t => by rw [simpLift_pt, simpLift_pt, simpLift_pt]; rfl
    · exact simplex_ext fun t => by rw [simpLift_pt, simpLift_pt]; rfl
  -- some index is good
  have t0 : Convexity.StdSimplex ℝ (Fin (n + 1)) := .single 0
  obtain ⟨i0, hi0⟩ := Ccov (simpPt σ t0)
  have hgood0 : good i0 σ := ⟨fun t => (hWfle i0 (hkey i0 t0 hi0).1 ((hkey i0 t0 hi0).2 t)).1, t0, hi0⟩
  have hex : ∃ i, good i σ := ⟨i0, hgood0⟩
  change g σ - c j ((TopCat.toSSet.map (inclOp (homOfLE hWj))).app _ τ) = 0
  simp only [g, dite_eq_left_of_eq_true (eq_true hex)]
  rw [hval _ hex.choose_spec, sub_self]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
