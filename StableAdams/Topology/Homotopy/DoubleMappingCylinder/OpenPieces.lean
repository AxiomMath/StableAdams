module

public import StableAdams.Topology.Homotopy.DoubleMappingCylinder.HeightFlow
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The three open pieces of the double mapping cylinder

With `U = {ht < 2/3}`, `V = {ht > 1/3}` in `M = dcyl a` (`A` closed in `B`):

* `heX : X ≃ₕ U`: the inclusion of `X` is a homotopy equivalence (downward flow);
* `heB : B ≃ₕ V`: the inclusion of `B` is a homotopy equivalence (upward flow);
* `homeoUV : A × (1/3, 2/3) ≃ₜ U ∩ V`, `(u, s) ↦ [u, s]`: the intersection is the actual product.
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels Topology

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B] {A : Set B} (a : C(A, X))

/-- The lower open piece. -/
def Ulow : Set (dcyl a) := {q | (ht a q : ℝ) < 2 / 3}

/-- The upper open piece. -/
def Vhigh : Set (dcyl a) := {q | 1 / 3 < (ht a q : ℝ)}

theorem isOpen_Ulow : IsOpen (Ulow a) :=
  isOpen_lt (continuous_subtype_val.comp (ht a).continuous) continuous_const

theorem isOpen_Vhigh : IsOpen (Vhigh a) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp (ht a).continuous)

theorem Ulow_union_Vhigh : Ulow a ∪ Vhigh a = univ :=
  eq_univ_of_forall fun q => by
    by_cases h : (ht a q : ℝ) < 2 / 3
    · exact Or.inl h
    · exact Or.inr (show 1 / 3 < (ht a q : ℝ) by linarith [not_lt.1 h])

variable (hA : IsClosed A)
include hA

omit hA in
theorem flow_down_mem (q : Ulow a) : flowFun downφ (q.1, 1) ∈ Set.range (ιX a) := by
  obtain ⟨q, hq⟩ := q
  refine dcyl_ind a (P := fun q => q ∈ Ulow a → flowFun downφ (q, 1) ∈ Set.range (ιX a))
    (fun x _ => ⟨x, rfl⟩) (fun p hq => ?_) (fun b hq => ?_) q hq
  · change (p.2 : ℝ) < 2 / 3 at hq
    refine ⟨a p.1, ?_⟩
    rw [flowFun_cyl, downφ_one hq.le, cyl_zero]
  · change ((1 : I) : ℝ) < 2 / 3 at hq; norm_num at hq

omit hA in
theorem flow_up_mem (q : Vhigh a) : flowFun upφ (q.1, 1) ∈ Set.range (ιB a) := by
  obtain ⟨q, hq⟩ := q
  refine dcyl_ind a (P := fun q => q ∈ Vhigh a → flowFun upφ (q, 1) ∈ Set.range (ιB a))
    (fun x hq => ?_) (fun p hq => ?_) (fun b _ => ⟨b, rfl⟩) q hq
  · change (1 / 3 : ℝ) < ((0 : I) : ℝ) at hq; norm_num at hq
  · change (1 / 3 : ℝ) < p.2 at hq
    refine ⟨p.1, ?_⟩
    rw [flowFun_cyl, upφ_one hq.le, cyl_one]

/-- The retraction of `U` onto `X`. -/
def rhoU : C(Ulow a, X) :=
  StableAdams.ArithmeticFractureSquare.Telescope.liftOfRange (ιX a) (isClosedEmbedding_ιX a hA).isEmbedding
    ⟨fun q => flowFun downφ (q.1, 1), (continuous_flowFun downφ).comp
      (continuous_subtype_val.prodMk continuous_const)⟩ (flow_down_mem a)

theorem ιX_rhoU (q : Ulow a) : ιX a (rhoU a hA q) = flowFun downφ (q.1, 1) :=
  StableAdams.ArithmeticFractureSquare.Telescope.liftOfRange_spec _ _ _ _ q

omit hA in
/-- The inclusion of `X` into `U`. -/
def dcjX : C(X, Ulow a) := ⟨fun x => ⟨ιX a x, show (ht a (ιX a x) : ℝ) < 2 / 3 by
    rw [ht_ιX]; norm_num⟩, Continuous.subtype_mk (ιX a).continuous _⟩

/-- **`X ⊂ U` is a homotopy equivalence.** -/
def heX : ContinuousMap.HomotopyEquiv X (Ulow a) where
  toFun := dcjX a
  invFun := rhoU a hA
  left_inv := by
    have : (rhoU a hA).comp (dcjX a) = ContinuousMap.id X := by
      ext x
      apply (isClosedEmbedding_ιX a hA).injective
      rw [ContinuousMap.comp_apply, ιX_rhoU]
      rfl
    rw [this]
  right_inv := ⟨{
    toFun := fun q => ⟨flowFun downφ (q.2.1, σ q.1), by
      change (ht a _ : ℝ) < 2 / 3
      rw [ht_flowFun]
      exact lt_of_le_of_lt (downφ_le _ _) q.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ((continuous_flowFun downφ).comp ?_) _
      exact (continuous_subtype_val.comp continuous_snd).prodMk (unitInterval.continuous_symm.comp continuous_fst)
    map_zero_left := fun q => by
      apply Subtype.ext
      change flowFun downφ (q.1, σ 0) = ιX a (rhoU a hA q)
      rw [ιX_rhoU, unitInterval.symm_zero]
    map_one_left := fun q => by
      apply Subtype.ext
      change flowFun downφ (q.1, σ 1) = q.1
      rw [unitInterval.symm_one, flowFun_zero] }⟩

/-- The retraction of `V` onto `B`. -/
def rhoV : C(Vhigh a, B) :=
  StableAdams.ArithmeticFractureSquare.Telescope.liftOfRange (ιB a) (isClosedEmbedding_ιB a hA).isEmbedding
    ⟨fun q => flowFun upφ (q.1, 1), (continuous_flowFun upφ).comp
      (continuous_subtype_val.prodMk continuous_const)⟩ (flow_up_mem a)

theorem ιB_rhoV (q : Vhigh a) : ιB a (rhoV a hA q) = flowFun upφ (q.1, 1) :=
  StableAdams.ArithmeticFractureSquare.Telescope.liftOfRange_spec _ _ _ _ q

omit hA in
/-- The inclusion of `B` into `V`. -/
def dcjB : C(B, Vhigh a) := ⟨fun b => ⟨ιB a b, show (1 / 3 : ℝ) < (ht a (ιB a b) : ℝ) by
    rw [ht_ιB]; norm_num⟩, Continuous.subtype_mk (ιB a).continuous _⟩

/-- **`B ⊂ V` is a homotopy equivalence.** -/
def heB : ContinuousMap.HomotopyEquiv B (Vhigh a) where
  toFun := dcjB a
  invFun := rhoV a hA
  left_inv := by
    have : (rhoV a hA).comp (dcjB a) = ContinuousMap.id B := by
      ext b
      apply (isClosedEmbedding_ιB a hA).injective
      rw [ContinuousMap.comp_apply, ιB_rhoV]
      rfl
    rw [this]
  right_inv := ⟨{
    toFun := fun q => ⟨flowFun upφ (q.2.1, σ q.1), by
      change (1 / 3 : ℝ) < (ht a _ : ℝ)
      rw [ht_flowFun]
      exact lt_of_lt_of_le q.2.2 (le_upφ _ _)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ((continuous_flowFun upφ).comp ?_) _
      exact (continuous_subtype_val.comp continuous_snd).prodMk (unitInterval.continuous_symm.comp continuous_fst)
    map_zero_left := fun q => by
      apply Subtype.ext
      change flowFun upφ (q.1, σ 0) = ιB a (rhoV a hA q)
      rw [ιB_rhoV, unitInterval.symm_zero]
    map_one_left := fun q => by
      apply Subtype.ext
      change flowFun upφ (q.1, σ 1) = q.1
      rw [unitInterval.symm_one, flowFun_zero] }⟩

omit hA in
theorem rhoV_cyl_aux (p : A × I) (hp : 1 / 3 < (p.2 : ℝ)) :
    flowFun upφ (cyl a p, 1) = ιB a p.1 := by
  rw [flowFun_cyl, upφ_one hp.le, cyl_one]

theorem rhoV_cyl (p : A × I) (hp : cyl a p ∈ Vhigh a) : rhoV a hA ⟨cyl a p, hp⟩ = p.1 := by
  apply (isClosedEmbedding_ιB a hA).injective
  rw [ιB_rhoV]
  exact rhoV_cyl_aux a p hp

/-- The open middle interval. -/
def midJ : Set I := {s | 1 / 3 < (s : ℝ) ∧ (s : ℝ) < 2 / 3}

omit hA in
theorem mem_UV_iff (q : dcyl a) : q ∈ Ulow a ∩ Vhigh a ↔ ∃ p : A × I, p.2 ∈ midJ ∧ cyl a p = q := by
  constructor
  · revert q
    refine dcyl_ind a (fun x hx => ?_) (fun p hp => ⟨p, ⟨hp.2, hp.1⟩, rfl⟩) (fun b hb => ?_)
    · have := hx.2; change (1 / 3 : ℝ) < ((0 : I) : ℝ) at this; norm_num at this
    · have := hb.1; change ((1 : I) : ℝ) < 2 / 3 at this; norm_num at this
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.2, hp.1⟩

/-- **The intersection `U ∩ V` is the actual product `A × (1/3, 2/3)`.** -/
def homeoUV : (A × midJ) ≃ₜ ↥(Ulow a ∩ Vhigh a) where
  toFun p := ⟨cyl a (p.1, p.2.1), (mem_UV_iff a _).2 ⟨(p.1, p.2.1), p.2.2, rfl⟩⟩
  invFun q := (⟨rhoV a hA ⟨q.1, q.2.2⟩, by
      obtain ⟨p, -, hp⟩ := (mem_UV_iff a q.1).1 q.2
      have : rhoV a hA ⟨q.1, q.2.2⟩ = p.1 := by
        have h := rhoV_cyl a hA p (hp ▸ q.2.2)
        convert h using 3
        exact hp.symm
      rw [this]; exact p.1.2⟩, ⟨ht a q.1, q.2.2, q.2.1⟩)
  left_inv p := by
    obtain ⟨u, s, hs⟩ := p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext rfl)
    exact rhoV_cyl a hA (u, s) _
  right_inv q := by
    obtain ⟨q, hq⟩ := q
    obtain ⟨p, hpJ, rfl⟩ := (mem_UV_iff a q).1 hq
    apply Subtype.ext
    change cyl a (⟨rhoV a hA ⟨cyl a p, _⟩, _⟩, ht a (cyl a p)) = cyl a p
    congr 1
    refine Prod.ext (Subtype.ext ?_) rfl
    exact rhoV_cyl a hA p _
  continuous_toFun := Continuous.subtype_mk ((cyl a).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk
      ((rhoV a hA).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)) _)
      (Continuous.subtype_mk ((ht a).continuous.comp continuous_subtype_val) _)

theorem homeoUV_apply (p : A × midJ) : (homeoUV a hA p : dcyl a) = cyl a (p.1, p.2.1) := rfl

end StableAdams.SimplicialSpaceRealization
