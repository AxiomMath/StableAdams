module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Homotopy.LocallyContractible
public import StableAdams.Topology.Covering.PuncturedPlane.PuncturedDisc
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.MovingPointsComplement
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Curve.ConvexTube
import StableAdams.Topology.Covering.PuncturedPlane.H1Finite
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Curve.VanishingGEThree
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.FiniteH0
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.FiniteHomologyUnion
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.LocalAcyclicity
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechDescent
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Curves have finite `H¹`

Used to show that the fibre `H¹(F; 𝔽_ℓ)` of the full projection of a normal surface is finite.

* `isPathConnected_PDisc`: punctured discs are path connected;
* `finite_H_cover_restr`: for an open cover `T = U ∪ V` with `Hⁿ⁺¹(U)` and `Hⁿ(U ∩ V)` finite, if
  every class of `Hⁿ⁺¹(T)` restricts to zero on `V`, then `Hⁿ⁺¹(T)` is finite;
* **`finite_H1_curve`**: for a finite coefficient field `k`, a Hausdorff strongly locally contractible `X` with a
  proper map `c : X → ℂ` with finite fibres, a covering off finitely many points, has finite `H¹(X; k)`. Glue the
  covering part (`finite_H1_cover_punct`), the tubes around the bad fibres (classes restrict to zero through
  the acyclic germs of `exists_vanishing_nbhd'`), and their intersection (finitely many path components,
  `joined_lift`, `finite_H0`).
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SmallSimplices StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

/-- **Punctured discs are path connected.** -/
lemma isPathConnected_PDisc (c₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : IsPathConnected (PDisc c₀ ρ) := by
  have h1 : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  let f : ℂ → ℂ := fun z => c₀ + ((ρ / (1 + ‖z‖) : ℝ) : ℂ) * z
  have hf : Continuous f := continuous_const.add ((Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_const.add continuous_norm) fun z =>
      (by positivity : (0 : ℝ) < 1 + ‖z‖).ne')).mul continuous_id)
  have himg : f '' ({0}ᶜ : Set ℂ) = PDisc c₀ ρ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : z ≠ 0 := hz
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hnorm : ‖f z - c₀‖ = ρ * ‖z‖ / (1 + ‖z‖) := by
        simp only [f, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]; ring
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, hnorm, div_lt_iff₀ (by positivity)]; nlinarith
      · intro h
        rw [Set.mem_singleton_iff] at h
        have : ‖f z - c₀‖ = 0 := by rw [h, sub_self, norm_zero]
        rw [hnorm] at this
        have : ρ * ‖z‖ = 0 := by
          rcases (div_eq_zero_iff.1 this) with h' | h'
          · exact h'
          · exfalso; linarith [norm_nonneg z]
        exact (mul_pos hρ hn).ne' this
    · rintro ⟨hw, hwc⟩
      have hw0 : w - c₀ ≠ 0 := sub_ne_zero.2 hwc
      set s := ‖w - c₀‖
      have hs : 0 < s := norm_pos_iff.2 hw0
      have hsρ : s < ρ := by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw
      set r := s / (ρ - s)
      have hr : 0 < r := div_pos hs (by linarith)
      refine ⟨((r / s : ℝ) : ℂ) * (w - c₀), ?_, ?_⟩
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
        exact ⟨(div_pos hr hs).ne', hw0⟩
      · have hnz : ‖((r / s : ℝ) : ℂ) * (w - c₀)‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hs)]
          rw [show ‖w - c₀‖ = s from rfl]
          exact div_mul_cancel₀ r hs.ne'
        simp only [f, hnz]
        rw [← mul_assoc, ← Complex.ofReal_mul]
        have hρs : ρ - s ≠ 0 := sub_ne_zero.2 (ne_of_gt hsρ)
        have h1r : 1 + r = ρ / (ρ - s) := by
          simp only [r]; field_simp; ring
        have : ρ / (1 + r) * (r / s) = 1 := by
          rw [h1r]; simp only [r]; field_simp
        rw [this, Complex.ofReal_one, one_mul, add_sub_cancel]
  rw [← himg]
  exact h1.image hf

variable {k : Type} [Field k] {T : TopCat.{0}}

set_option maxHeartbeats 1600000 in
/-- **Finite cohomology when every class restricts to zero on one piece.** -/
theorem finite_H_cover_restr (U V : Set T) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (h1 : Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) (n + 1)))
    (hres0 : ∀ c : ConstCoh.H k (TopCat.toSSet.obj T) (n + 1),
      ConstCoh.Hmap k (TopCat.toSSet.map (inclU V)) (n + 1) c = 0)
    (h3 : Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set T))) n)) :
    Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj T) (n + 1)) := by
  have hw := isWeak_smallSub T ({U, V} : Set (Set T)) (by
    rintro X (rfl | rfl); exacts [hU, hV]) (by
    rw [Set.sUnion_insert, Set.sUnion_singleton, hUV])
  rw [smallSub_pair] at hw
  set A := smallSub ({U} : Set (Set T))
  set B := smallSub ({V} : Set (Set T))
  have hfinSub : ∀ (X : Set T) (m : ℕ),
      Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of X)) m) →
      Module.Finite k (ConstCoh.H k (smallSub ({X} : Set (Set T)) : SSet.{0}) m) :=
    fun X m h => Module.Finite.equiv (LinearEquiv.ofBijective _
      (ConstCoh.Hmap_bijective_of_isIso k (singSubIso X).inv m))
  have hdual : ∀ (X : SSet.{0}) (m : ℕ), Module.Finite k (ConstCoh.H k X m) →
      Module.Finite k (H (Ch k X) m) := fun X m h => by
    rw [← Module.finite_dual_iff (K := k)]
    exact Module.Finite.equiv (StableAdams.ArithmeticFractureSquare.FieldDuality.dualityEquiv _ m)
  have hI : Module.Finite k (ConstCoh.H k ((A ⊓ B : (TopCat.toSSet.obj T).Subcomplex) : SSet.{0}) n) := by
    rw [smallSub_inf]
    exact hfinSub _ n h3
  have hres : ∀ c : ConstCoh.H k ((A ⊔ B : (TopCat.toSSet.obj T).Subcomplex) : SSet.{0}) (n + 1),
      ConstCoh.Hmap k (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (n + 1) c = 0 := by
    intro c
    obtain ⟨c', rfl⟩ := (ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ hw (n + 1)).2 c
    rw [← ConstCoh.Hmap_comp_apply]
    change ConstCoh.Hmap k B.ι (n + 1) c' = 0
    apply (ConstCoh.Hmap_bijective_of_isIso k (singSubIso V).hom (n + 1)).1
    rw [map_zero, ← ConstCoh.Hmap_comp_apply]
    have hfac : (singSubIso V).hom ≫ B.ι = TopCat.toSSet.map (inclU V) := rfl
    rw [hfac]
    exact hres0 c'
  have hsup := finite_homology_sup_fg A B n (hdual _ _ (hfinSub U _ h1))
    (by rw [range_eq_bot_of_restr_zero _ (n + 1) hres]; exact Submodule.fg_bot) (hdual _ _ hI)
  have : Module.Finite k (ConstCoh.H k ((A ⊔ B : (TopCat.toSSet.obj T).Subcomplex) : SSet.{0}) (n + 1)) :=
    Module.Finite.equiv (StableAdams.ArithmeticFractureSquare.FieldDuality.dualityEquiv _ (n + 1)).symm
  exact Module.Finite.equiv (LinearEquiv.ofBijective _
    (ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ hw (n + 1))).symm

set_option maxHeartbeats 3200000 in
/-- **Curves have finite `H¹`.** -/
theorem finite_H1_curve [Finite k] {X : Type} [TopologicalSpace X] [T2Space X] [StronglyLocallyContractibleSpace X]
    (c : X → ℂ) (hc : Continuous c) (hprop : IsProperMap c) {n : ℕ} (a : Fin n → ℂ) (ha : Function.Injective a)
    (hcovc : IsCoveringMapOn c (Punct a)) (hfib : ∀ w, (c ⁻¹' {w}).Finite) :
    Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of X)) (0 + 1)) := by
  classical
  -- acyclic germs around the bad fibres
  have hgerm := fun j => exists_vanishing_nbhd' k c hprop.isClosedMap (a j) (hfib (a j))
  choose N hN W hNW hWz using hgerm
  have hrad : ∀ j, ∃ r > 0, Metric.ball (a j) r ⊆ N j := fun j => Metric.mem_nhds_iff.1 (hN j)
  choose r hr hrN using hrad
  obtain ⟨r0, hr0, hsep0⟩ := exists_sep a ha
  let Sε : Finset ℝ := Finset.univ.image r ∪ {r0 / 2}
  have hSne : Sε.Nonempty := ⟨r0 / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  set ε := Sε.min' hSne
  have hε : 0 < ε := by
    obtain hm := Sε.min'_mem hSne
    rcases Finset.mem_union.1 hm with h | h
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      show 0 < Sε.min' hSne
      rw [← hj]; exact hr j
    · show 0 < Sε.min' hSne
      rw [Finset.mem_singleton.1 h]; positivity
  have hεr : ∀ j, ε ≤ r j := fun j => Sε.min'_le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hε0 : ε ≤ r0 / 2 := Sε.min'_le _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hsep : ∀ i j, i ≠ j → 2 * ε ≤ ‖a i - a j‖ := fun i j h => by
    have := hsep0 i j h; linarith
  have hother : ∀ (j : Fin n) {ρ : ℝ}, ρ ≤ ε → PDisc (a j) ρ ⊆ Punct a := by
    intro j ρ hρ w hw i hi
    by_cases hij : i = j
    · subst hij; exact hw.2 hi
    · have h1 := hsep i j hij
      have h2 : dist w (a j) < ρ := hw.1
      rw [hi, dist_eq_norm] at h2
      linarith
  let U : Set X := c ⁻¹' Punct a
  let V : Set X := c ⁻¹' ⋃ j, Metric.ball (a j) ε
  have hU : IsOpen U := by
    refine IsOpen.preimage hc ?_
    have : Punct a = ⋂ j, {z : ℂ | z ≠ a j} := by ext z; simp [Punct]
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ne
  have hV : IsOpen V := (isOpen_iUnion fun j => Metric.isOpen_ball).preimage hc
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun χ => ?_
    by_cases h : c χ ∈ Punct a
    · exact Or.inl h
    · simp only [Punct, Set.mem_ofPred_eq, not_forall, not_not] at h
      obtain ⟨j, hj⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨j, by rw [hj]; exact Metric.mem_ball_self hε⟩)
  -- the covering part
  have h1 : Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) (0 + 1)) :=
    finite_H1_cover_punct a ha (TopCat.of U) ((Punct a).restrictPreimage c)
      hcovc.isCoveringMap_restrictPreimage fun z =>
        ((hfib z.1).preimage Subtype.val_injective.injOn).subset fun x hx => by
          have := congrArg Subtype.val hx; exact this
  -- classes restrict to zero on the tubes
  have hS : ∀ x ∈ V, ∃ j, c x ∈ Metric.ball (a j) ε := fun x hx => mem_iUnion.1 hx
  have hres0 : ∀ c' : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of X)) (0 + 1),
      ConstCoh.Hmap k (TopCat.toSSet.map (inclU V)) (0 + 1) c' = 0 := by
    intro c'
    let κ : C(TopCat.of V, Fin n) := ⟨ballIdx c a V hS, continuous_ballIdx c hc a hsep V hS⟩
    refine Artin.eq_zero_of_fibres k κ _ fun j => ?_
    have hmemW : ∀ x : Artin.fibre κ j, x.1.1 ∈ W j := fun x => by
      have hx : c x.1.1 ∈ Metric.ball (a j) ε := (ballIdx_eq c a hsep V hS).1 x.2
      exact hNW j (hrN j (Metric.ball_subset_ball (hεr j) hx))
    let g : Artin.fibre κ j ⟶ TopCat.of (W j) :=
      TopCat.ofHom ⟨fun x => ⟨x.1.1, hmemW x⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hfac : Artin.fibreIncl κ j ≫ inclU (T := TopCat.of X) V = g ≫ inclU (T := TopCat.of X) (W j) := rfl
    rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, hfac, Functor.map_comp, ConstCoh.Hmap_comp_apply,
      hWz j 0 (ConstCoh.Hmap k _ (0 + 1) c'), map_zero]
  -- finitely many path components of the punctured tubes
  let P : Set ℂ := ⋃ j, PDisc (a j) ε
  have hUVeq : U ∩ V = c ⁻¹' P := by
    ext x
    constructor
    · rintro ⟨hu, hv⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hv
      exact mem_iUnion.2 ⟨j, hj, fun h => hu j (Set.mem_singleton_iff.1 h)⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact ⟨hother j le_rfl hj, mem_iUnion.2 ⟨j, hj.1⟩⟩
  have hPsub : P ⊆ Punct a := iUnion_subset fun j => hother j le_rfl
  have hgcov : IsCoveringMap (P.restrictPreimage c ∘ Homeomorph.setCongr hUVeq) :=
    (hcovc.mono hPsub).isCoveringMap_restrictPreimage.comp_homeomorph _
  have hgfin : ∀ b, ((P.restrictPreimage c ∘ Homeomorph.setCongr hUVeq) ⁻¹' {b}).Finite := fun b =>
    ((hfib b.1).preimage Subtype.val_injective.injOn).subset fun x hx => by
      have := congrArg Subtype.val hx; exact this
  have hmemP : ∀ j, a j + (ε / 2 : ℝ) ∈ P := fun j => mem_iUnion.2 ⟨j, by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · intro h
      rw [Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero] at h
      exact (half_pos hε).ne' h⟩
  let S₀ : Set P := range fun j => (⟨a j + (ε / 2 : ℝ), hmemP j⟩ : P)
  obtain ⟨S, hSfin, hSj⟩ := joined_lift hgcov hgfin S₀ (finite_range _) fun b => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 b.2
    have hJ : JoinedIn (PDisc (a j) ε) b.1 (a j + (ε / 2 : ℝ)) :=
      (isPathConnected_PDisc (a j) hε).joinedIn _ hj _ (by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hmemP j)
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos hε)]
          exact half_lt_self hε
        · intro h
          rw [Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero] at h
          exact (half_pos hε).ne' h)
    exact ⟨_, ⟨j, rfl⟩, (hJ.mono (subset_iUnion (fun j => PDisc (a j) ε) j)).joined_subtype⟩
  have h3 : Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (U ∩ V : Set X))) 0) := by
    have := finite_H0 (k := k) (T := TopCat.of (U ∩ V : Set X)) S hSfin hSj
    exact Module.Finite.of_finite
  exact finite_H_cover_restr (T := TopCat.of X) U V hU hV hUV 0 h1 hres0 h3

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
