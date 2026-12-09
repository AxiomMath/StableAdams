module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.ClassVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Curve.VanishingNearFiber
import StableAdams.Topology.Covering.PuncturedPlane.PuncturedDisc
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import StableAdams.Topology.Covering.PuncturedPlane.ShrinkToPuncturedDisc
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tubes over convex regions around one bad point

* `exists_vanishing_nbhd'`: for a closed map `g : Y → T` from a Hausdorff strongly locally contractible space with a
  finite fibre `g⁻¹(t)`, some neighbourhood `N` of `t` has `g⁻¹ N` inside an open-free `W` with no positive-degree
  cohomology;
* **`constCoh_convex_tube`**: let `K ⊆ ℂ` be open and convex, `a ∈ K`, and `f : Y → K` closed with finite fibre over
  `a` and a covering over `K ∖ {a}`. Then `H^{m+2}(Y; k) = 0`. Mayer–Vietoris for `Y = f⁻¹(K ∖ {a}) ∪ f⁻¹ B(a, ρ)`:
  the first piece shrinks to a covering of a punctured disc, the second lies in `W`, and
  the restriction `H^{m+1}(f⁻¹(K ∖ {a})) → H^{m+1}(f⁻¹ B(a, ρ) ∖ f⁻¹(a))` is bijective, so
  `constCoh_pair_class_eq_zero'` applies.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (k : Type) [Field k]

/-- **A finite fibre of a closed map has a tube inside a cohomologically trivial set.** -/
theorem exists_vanishing_nbhd' {Y T : Type} [TopologicalSpace Y] [T2Space Y] [StronglyLocallyContractibleSpace Y]
    [TopologicalSpace T] (g : Y → T) (hclosed : IsClosedMap g) (t : T) (hfin : (g ⁻¹' {t}).Finite) :
    ∃ N ∈ nhds t, ∃ W : Set Y, g ⁻¹' N ⊆ W ∧
      ∀ (n : ℕ) (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of W)) (n + 1)), c = 0 := by
  classical
  set S := g ⁻¹' {t}
  obtain ⟨O, hO, hdisj⟩ := hfin.t2_separation
  have hex : ∀ s : S, ∃ N : Set Y, (N ∈ nhds s.1 ∧ ContractibleSpace N) ∧ N ⊆ O s.1 := fun s =>
    (contractible_basis s.1).mem_iff.1 ((hO s.1).2.mem_nhds (hO s.1).1)
  choose N hN hNO using hex
  let W : Set Y := ⋃ s, N s
  let V : Set Y := ⋃ s, interior (N s)
  have hVo : IsOpen V := isOpen_iUnion fun _ => isOpen_interior
  have hVW : V ⊆ W := iUnion_mono fun _ => interior_subset
  have hgc : IsClosed (g '' Vᶜ) := hclosed _ hVo.isClosed_compl
  have ht : t ∉ g '' Vᶜ := by
    rintro ⟨y, hyV, hy⟩
    exact hyV (mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hN ⟨y, hy⟩).1⟩)
  refine ⟨(g '' Vᶜ)ᶜ, hgc.isOpen_compl.mem_nhds ht, W, fun y hy => hVW ?_, fun n c => ?_⟩
  · by_contra hyV
    exact hy ⟨y, hyV, rfl⟩
  · have hpick : ∀ x : W, ∃ s : S, x.1 ∈ N s := fun x => mem_iUnion.1 x.2
    let κ0 : W → S := fun x => Classical.choose (hpick x)
    have hκ0 : ∀ x : W, x.1 ∈ N (κ0 x) := fun x => Classical.choose_spec (hpick x)
    have huniq : ∀ (x : W) (s : S), x.1 ∈ O s.1 → κ0 x = s := fun x s hs => by
      by_contra hne
      have hne' : (κ0 x).1 ≠ s.1 := fun h => hne (Subtype.ext h)
      exact Set.disjoint_left.1 (hdisj (κ0 x).2 s.2 hne') (hNO _ (hκ0 x)) hs
    have : Finite S := hfin.to_subtype
    have hκ : Continuous κ0 := by
      refine continuous_discrete_rng.2 fun s => ?_
      have : κ0 ⁻¹' {s} = Subtype.val ⁻¹' O s.1 := by
        ext x
        constructor
        · intro h; have h' : κ0 x = s := h; rw [← h']; exact hNO _ (hκ0 x)
        · intro h; exact huniq x s h
      rw [this]; exact (hO s.1).2.preimage continuous_subtype_val
    have hmemN : ∀ (x : W) (s : S), κ0 x = s → x.1 ∈ N s := fun x s h => h ▸ hκ0 x
    let κ : C(TopCat.of W, S) := ⟨κ0, hκ⟩
    refine eq_zero_of_fibres k κ c fun s => ?_
    have := (hN s).2
    let e : fibre κ s ≃ₜ N s :=
      { toFun := fun x => ⟨x.1.1, hmemN x.1 s x.2⟩
        invFun := fun y => ⟨⟨y.1, mem_iUnion.2 ⟨s, y.2⟩⟩, huniq _ s (hNO s y.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    have : ContractibleSpace (fibre κ s) := e.contractibleSpace
    exact H_succ_eq_zero_of_contractible k (fibre κ s) _

lemma dist_lt_of_norm_lt {z a : ℂ} {ρ : ℝ} (h : ‖z - a‖ < ρ) : dist z a < ρ := by rwa [dist_eq_norm]

lemma norm_lt_of_dist_lt {z a : ℂ} {ρ : ℝ} (h : dist z a < ρ) : ‖z - a‖ < ρ := by rwa [← dist_eq_norm]

/-- **Tubes over a convex region around one bad point have no cohomology in degrees `≥ 2`.** -/
theorem constCoh_convex_tube {Y : Type} [TopologicalSpace Y] [T2Space Y] [StronglyLocallyContractibleSpace Y]
    (f : C(Y, ℂ)) {K : Set ℂ} (hKo : IsOpen K) (hKc : Convex ℝ K) {a : ℂ} (ha : a ∈ K) (hY : ∀ y, f y ∈ K)
    (hfin : (f ⁻¹' {a}).Finite) (hclosed : IsClosedMap (fun y => (⟨f y, hY y⟩ : K)))
    (hcov : IsCoveringMap ((K \ {a}).restrictPreimage f)) (m : ℕ) :
    ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of Y)) (m + 2), c = 0 := by
  intro c
  obtain ⟨N, hN, W, hNW, hWz⟩ := exists_vanishing_nbhd' k (fun y => (⟨f y, hY y⟩ : K)) hclosed ⟨a, ha⟩
    (by
      have : (fun y => (⟨f y, hY y⟩ : K)) ⁻¹' {⟨a, ha⟩} = f ⁻¹' {a} := by
        ext y; simp [Subtype.ext_iff]
      rw [this]; exact hfin)
  obtain ⟨u, hu, huN⟩ := (mem_nhds_subtype K ⟨a, ha⟩ N).1 hN
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨R, hR, hRK⟩ := Metric.isOpen_iff.1 hKo a ha
  set ρ := min ε R
  have hρ : 0 < ρ := lt_min hε hR
  let T := TopCat.of Y
  let P : Set T := f ⁻¹' Metric.ball a ρ
  let Q : Set T := f ⁻¹' (K \ {a})
  have hP : IsOpen P := Metric.isOpen_ball.preimage f.continuous
  have hQ : IsOpen Q := (hKo.sdiff isClosed_singleton).preimage f.continuous
  have hQP : Q ∪ P = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : f y = a
    · right; show f y ∈ Metric.ball a ρ; rw [hy]; exact Metric.mem_ball_self hρ
    · left; exact ⟨hY y, hy⟩
  have hPW : P ⊆ W := fun y hy => hNW (huN (show (⟨f y, hY y⟩ : K) ∈ Subtype.val ⁻¹' u from
    hεu (Metric.ball_subset_ball (min_le_left _ _) hy)))
  have hK : StarConvex ℝ a K := hKc.starConvex ha
  let p := (K \ {a}).restrictPreimage f
  have hη : (0 : ℝ) < ρ / 2 := by positivity
  have hηρ : ρ / 2 < ρ := by linarith
  -- the restriction from `Q` to `Q ∩ P` is the shrink inclusion
  let φ : TopCat.of (Q ∩ P : Set T) ≅ TopCat.of (shrinkSub p ρ) := TopCat.isoOfHomeo
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, norm_lt_of_dist_lt x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, dist_lt_of_norm_lt x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hfac : interInclL Q P = φ.hom ≫
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (shrinkSub p ρ) ⟶ TopCat.of Q) := rfl
  have hbij := Hmap_bijective_shrink hK hη hcov hηρ k
  have hQz : ∀ e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of Q)) (m + 2), e = 0 := by
    intro e
    apply (hbij (m + 2)).1
    rw [map_zero]
    let S' : Set (K \ {a} : Set ℂ) := {z | ‖z.1 - a‖ < ρ}
    let ψ : S' ≃ₜ PDisc a ρ :=
      { toFun := fun z => ⟨z.1.1, dist_lt_of_norm_lt z.2, z.1.2.2⟩
        invFun := fun z => ⟨⟨z.1, hRK (Metric.ball_subset_ball (min_le_right _ _) z.2.1), z.2.2⟩,
          norm_lt_of_dist_lt z.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    exact constCoh_cover_pdisc k a hρ (TopCat.of (shrinkSub p ρ)) (ψ ∘ S'.restrictPreimage p)
      ((hcov.restrictPreimage S').homeomorph_comp ψ) m _
  refine constCoh_pair_class_eq_zero' Q P hQ hP hQP (m + 1) ?_ c ?_ ?_
  · intro x
    rw [hfac]
    obtain ⟨y, hy⟩ := (hbij (m + 1)).2 ((ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map φ.hom) (m + 1)).2
      x |>.choose)
    refine ⟨y, ?_⟩
    rw [Functor.map_comp, ConstCoh.Hmap_comp_apply, hy]
    exact ((ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map φ.hom) (m + 1)).2 x).choose_spec
  · exact hQz _
  · exact Hmap_incl_comp k hPW c (hWz (m + 1) _)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
