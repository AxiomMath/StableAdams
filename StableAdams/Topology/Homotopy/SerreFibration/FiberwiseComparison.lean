module

public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Fiberwise comparison of Serre fibrations

Let
`p : E → B` and `p' : E' → B` be Serre fibrations (cube tests) and `a : E → E'` a map over `B`.

* `isCubicalWeakEquivalence_fiberMap`: if `a` is a cubical weak homotopy equivalence, then so is
  every strict fiber map `p⁻¹(b) → p'⁻¹(b)`;
* `isCubicalWeakEquivalence_of_fiberMap`: conversely, if every strict fiber map is a cubical weak
  homotopy equivalence, then so is `a`;
* `isCubicalWeakEquivalence_of_weaklyContractible_fibers`: a Serre fibration whose fibers are all
  nonempty and weakly contractible is a cubical weak homotopy equivalence onto its base.

The proofs are diagram chases on the natural homotopy sequences of Serre fibrations
(`range_fiberIncl_eq`, `range_fibBoundary_eq`) at every basepoint; in degree `0` the chase uses the lifting action of `π₁(B, b)` on the component
set of the fiber, whose orbits are the components of the total space and whose basepoint
stabilizer is the image of `π₁` of the total space.
-/

open scoped unitInterval Topology Topology.Homotopy
open Set

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.Serre

/-! ### Component classes -/

section Pi0

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem pt0_surjective (x₀ : X) (c : HomotopyGroup (Fin 0) X x₀) : ∃ x, pt0 x₀ x = c := by
  induction c using Quotient.inductionOn with
  | h γ =>
    exact ⟨genLoopHomeoOfIsEmpty (Fin 0) x₀ γ,
      congrArg _ ((genLoopHomeoOfIsEmpty (Fin 0) x₀).symm_apply_apply γ)⟩

theorem map_pt0 (f : C(X, Y)) (x₀ x : X) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f (rfl : f x₀ = f x₀) (pt0 x₀ x) = pt0 (f x₀) (f x) :=
  congrArg _ (GenLoop.ext _ _ fun _ => rfl)

theorem pt0_self (x₀ : X) : pt0 x₀ x₀ = (⟦GenLoop.const⟧ : HomotopyGroup (Fin 0) X x₀) :=
  congrArg (fun γ : Ω^ (Fin 0) X x₀ => (⟦γ⟧ : HomotopyGroup (Fin 0) X x₀))
    (GenLoop.ext _ _ fun _ => rfl)

/-- Bijectivity on `π₀` at every basepoint follows from surjectivity and injectivity on path
components. -/
theorem bijective_map_zero_of {f : C(X, Y)} (h1 : ∀ y, ∃ x, Joined (f x) y)
    (h2 : ∀ x x', Joined (f x) (f x') → Joined x x') (x₀ : X) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 0) f (rfl : f x₀ = f x₀)) := by
  constructor
  · intro c c' h
    obtain ⟨x, rfl⟩ := pt0_surjective x₀ c
    obtain ⟨x', rfl⟩ := pt0_surjective x₀ c'
    rw [map_pt0, map_pt0, pt0_eq_iff] at h
    exact (pt0_eq_iff _ _ _).2 (h2 _ _ h)
  · intro d
    obtain ⟨y, rfl⟩ := pt0_surjective (f x₀) d
    obtain ⟨x, hx⟩ := h1 y
    exact ⟨pt0 x₀ x, by rw [map_pt0, pt0_eq_iff]; exact hx⟩

theorem map_mk_const {N : Type*} (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) f hf ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, StableAdams.CubicalRelativeHomotopy.GenLoop.map_const]

end Pi0

/-! ### Path lifting into a fiber -/

section PathLift

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- A point whose image is joined to `b` is joined to a point of the fiber over `b`. -/
theorem exists_fiber_joined (hp : IsSerreFibration p) {e : E} {b : B} (h : Joined (p e) b) :
    ∃ x : fiber p b, Joined e x.1 := by
  obtain ⟨γ⟩ := h
  obtain ⟨L, hL0, hpL⟩ := hp 0 (ContinuousMap.const _ e) ⟨fun q => γ q.2, by fun_prop⟩
    (fun _ => by show γ 0 = p e; exact γ.source)
  refine ⟨⟨L (cube0, 1), ?_⟩, ⟨⟨⟨fun s => L (cube0, s), by fun_prop⟩, hL0 cube0, rfl⟩⟩⟩
  show p (L (cube0, 1)) = b
  exact (congrArg (fun f : C(Cube 0 × I, B) => f (cube0, 1)) hpL).trans γ.target

end PathLift

/-! ### Comparison of fibers -/

section Comparison

variable {E : Type u} {B : Type v} {E' : Type w} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace E'] {p : C(E, B)} {p' : C(E', B)}

/-- **A weak equivalence over `B` of Serre fibrations is a weak equivalence on every strict
fiber.** -/
theorem isCubicalWeakEquivalence_fiberMap (hp : IsSerreFibration p) (hp' : IsSerreFibration p')
    (a : C(E, E')) (ha : p'.comp a = p) (hw : IsCubicalWeakEquivalence a) (b : B) :
    IsCubicalWeakEquivalence (fiberMap a ha b) := by
  have ha' : ∀ x, p' (a x) = p x := fun x => congrArg (fun f : C(E, B) => f x) ha
  have h1 : ∀ y : fiber p' b, ∃ x, Joined (fiberMap a ha b x) y := by
    intro y
    obtain ⟨e, he⟩ := hw.1 y.1
    have hb : Joined (p e) b := by
      have := he.map p'.continuous
      rwa [ha', fiber_spec y] at this
    obtain ⟨x₁, hx₁⟩ := exists_fiber_joined hp hb
    have hj : Joined (fiberMap a ha b x₁).1 y.1 := (hx₁.map a.continuous).symm.trans he
    obtain ⟨g, hg⟩ := (joined_iff_exists_liftAct hp' (fiberMap a ha b x₁) _ y).1 hj
    obtain ⟨x, hx⟩ := pt0_surjective x₁ (liftAct hp x₁ 0 g (pt0 x₁ x₁))
    refine ⟨x, (pt0_eq_iff (fiberMap a ha b x₁) _ _).1 ?_⟩
    rw [← map_pt0, hx, ← liftAct_natural hp hp' a ha x₁ 0 g, map_pt0]
    exact hg
  have h2 : ∀ x x' : fiber p b, Joined (fiberMap a ha b x) (fiberMap a ha b x') →
      Joined x x' := by
    intro x x' hj
    have hE : Joined x.1 x'.1 := hw.2.1 _ _ (hj.map (fiberIncl p' b).continuous)
    obtain ⟨g, hg⟩ := (joined_iff_exists_liftAct hp x x x').1 hE
    have e1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl (pt0 x x) = ⟦GenLoop.const⟧ :=
      (map_pt0 _ _ _).trans (pt0_self _)
    have hst : fibBoundary hp' (fiberMap a ha b x) 0 g = ⟦GenLoop.const⟧ := by
      have h3 := liftAct_natural hp hp' a ha x 0 g (pt0 x x)
      rw [e1, hg, map_pt0] at h3
      exact h3.trans (((pt0_eq_iff _ _ _).2 hj.symm).trans (pt0_self _))
    obtain ⟨α', hα'⟩ : g ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) p'
        (fiber_spec (fiberMap a ha b x))) := by
      rw [range_map_eq_fibBoundary_preimage hp']; exact hst
    obtain ⟨α, rfl⟩ := (hw.2.2 1 x.1).2 α'
    have hgα : g = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec x) α :=
      hα'.symm.trans (map_proj_natural a ha x 1 α)
    subst hgα
    have h0 : liftAct hp x 0 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec x) α) (pt0 x x) =
        pt0 x x := by
      rw [pt0_self]; exact fibBoundary_map hp x 0 α
    exact (pt0_eq_iff x _ _).1 (h0.symm.trans hg)
  refine ⟨h1, h2, fun n x => ?_⟩
  have hsurj : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (fiberMap a ha b)
      (rfl : fiberMap a ha b x = fiberMap a ha b x)) := by
    intro d
    obtain ⟨β, hβ⟩ := (hw.2.2 n x.1).2
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' b) rfl d)
    obtain ⟨c, rfl⟩ : β ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (fiberIncl p b)
        (rfl : fiberIncl p b x = x.1)) := by
      rw [range_fiberIncl_eq hp x n]
      exact (map_proj_natural a ha x n β).symm.trans
        ((congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' (fiber_spec (fiberMap a ha b x))) hβ).trans
          (map_map_fiberIncl _ n d))
    have hc : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' b) rfl
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl c) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' b) rfl d :=
      (map_fiberIncl_natural a ha x n c).trans hβ
    obtain ⟨g, hg⟩ := (map_fiberIncl_eq_iff_exists_liftAct hp' _ n _ _).1 hc
    exact ⟨liftAct hp x n g c, (liftAct_natural hp hp' a ha x n g c).symm.trans hg⟩
  rcases n with _ | m
  · exact bijective_map_zero_of h1 h2 x
  refine ⟨?_, hsurj⟩
  show Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) (fiberMap a ha b)
    (rfl : fiberMap a ha b x = fiberMap a ha b x))
  rw [injective_iff_map_eq_one]
  intro c hc
  have hc' : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl c = ⟦GenLoop.const⟧ :=
    hc.trans StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one.symm
  obtain ⟨g, rfl⟩ : c ∈ Set.range (fibBoundary hp x (m + 1)) := by
    rw [range_fibBoundary_eq hp x (m + 1)]
    show _ = _
    apply (hw.2.2 (m + 1) x.1).1
    exact (map_fiberIncl_natural a ha x (m + 1) c).symm.trans
      ((congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' b)
        (rfl : fiberIncl p' b (fiberMap a ha b x) = (fiberMap a ha b x).1)) hc').trans
        ((map_mk_const _ _).trans (map_mk_const _ _).symm))
  obtain ⟨α', hα'⟩ : g ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 2)) p'
      (fiber_spec (fiberMap a ha b x))) := by
    rw [range_map_eq_fibBoundary_preimage hp']
    exact (fibBoundary_natural hp hp' a ha x (m + 1) g).trans hc'
  obtain ⟨α, rfl⟩ := (hw.2.2 (m + 2) x.1).2 α'
  exact (congrArg (fibBoundary hp x (m + 1)) (hα'.symm.trans (map_proj_natural a ha x (m + 2) α))).trans
    ((fibBoundary_map hp x (m + 1) α).trans StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one)

/-- The higher-degree part of the converse, at a basepoint `x` of a fiber. -/
theorem bijective_map_succ_of_fiberMap (hp : IsSerreFibration p) (hp' : IsSerreFibration p')
    (a : C(E, E')) (ha : p'.comp a = p) (hF : ∀ b, IsCubicalWeakEquivalence (fiberMap a ha b))
    (m : ℕ) {b : B} (x : fiber p b) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) a (rfl : a x.1 = a x.1)) := by
  have ha' : ∀ x, p' (a x) = p x := fun x => congrArg (fun f : C(E, B) => f x) ha
  constructor
  · show Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) a
      (rfl : a x.1 = a x.1))
    rw [injective_iff_map_eq_one]
    intro β hβ
    have hβ' : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a (rfl : a x.1 = a x.1) β = ⟦GenLoop.const⟧ :=
      hβ.trans StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one.symm
    obtain ⟨c, rfl⟩ : β ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) (fiberIncl p b)
        (rfl : fiberIncl p b x = x.1)) := by
      rw [range_fiberIncl_eq hp x]
      exact (map_proj_natural a ha x (m + 1) β).symm.trans
        ((congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' (fiber_spec (fiberMap a ha b x))) hβ').trans
          (map_mk_const _ _))
    obtain ⟨g, hg⟩ : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl c ∈
        Set.range (fibBoundary hp' (fiberMap a ha b x) (m + 1)) := by
      rw [range_fibBoundary_eq hp']
      exact (map_fiberIncl_natural a ha x (m + 1) c).trans hβ'
    have hgc : fibBoundary hp x (m + 1) g = c :=
      ((hF b).2.2 (m + 1) x).1 ((fibBoundary_natural hp hp' a ha x (m + 1) g).symm.trans hg)
    subst hgc
    exact (map_fiberIncl_fibBoundary hp x (m + 1) g).trans StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one
  · intro β'
    have hbd : fibBoundary hp x m (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p'
        (fiber_spec (fiberMap a ha b x)) β') = ⟦GenLoop.const⟧ := by
      apply ((hF b).2.2 m x).1
      exact (fibBoundary_natural hp hp' a ha x m _).symm.trans
        ((fibBoundary_map hp' (fiberMap a ha b x) m β').trans (map_mk_const _ _).symm)
    obtain ⟨β₀, hβ₀⟩ : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' (fiber_spec (fiberMap a ha b x)) β' ∈
        Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) p (fiber_spec x)) := by
      rw [range_map_eq_fibBoundary_preimage hp]; exact hbd
    have hb' : p' (a x.1) = b := (ha' x.1).trans x.2
    have e1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' hb' (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a (rfl : a x.1 = a x.1) β₀) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' hb' β' :=
      (map_proj_natural a ha x (m + 1) β₀).trans hβ₀
    have hk : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' hb'
        (β' * (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a (rfl : a x.1 = a x.1) β₀)⁻¹) = 1 := by
      rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mul,
        show StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' hb'
            (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a (rfl : a x.1 = a x.1) β₀)⁻¹ =
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' hb'
            (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a (rfl : a x.1 = a x.1) β₀))⁻¹ from
          map_inv (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom p' hb') _, e1, mul_inv_cancel]
    obtain ⟨d, hd⟩ : β' * (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a (rfl : a x.1 = a x.1) β₀)⁻¹ ∈
        Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) (fiberIncl p' b)
          (rfl : fiberIncl p' b (fiberMap a ha b x) = (fiberMap a ha b x).1)) := by
      rw [range_fiberIncl_eq hp' (fiberMap a ha b x)]
      exact hk.trans StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one.symm
    obtain ⟨c, rfl⟩ := ((hF b).2.2 (m + 1) x).2 d
    refine ⟨(StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b x = x.1) c :
      HomotopyGroup (Fin (m + 1)) E x.1) * β₀, ?_⟩
    have e2 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a (rfl : a x.1 = a x.1)
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b x = x.1) c) =
        β' * (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a (rfl : a x.1 = a x.1) β₀)⁻¹ :=
      (map_fiberIncl_natural a ha x (m + 1) c).symm.trans hd
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mul, e2, inv_mul_cancel_right]

/-- **A map over `B` of Serre fibrations which is a weak equivalence on every strict fiber is a weak
equivalence of total spaces.** -/
theorem isCubicalWeakEquivalence_of_fiberMap (hp : IsSerreFibration p) (hp' : IsSerreFibration p')
    (a : C(E, E')) (ha : p'.comp a = p) (hF : ∀ b, IsCubicalWeakEquivalence (fiberMap a ha b)) :
    IsCubicalWeakEquivalence a := by
  have ha' : ∀ x, p' (a x) = p x := fun x => congrArg (fun f : C(E, B) => f x) ha
  have h1 : ∀ e', ∃ e, Joined (a e) e' := by
    intro e'
    obtain ⟨x, hx⟩ := (hF (p' e')).1 ⟨e', rfl⟩
    exact ⟨x.1, hx.map (fiberIncl p' _).continuous⟩
  have h2 : ∀ e₁ e₂, Joined (a e₁) (a e₂) → Joined e₁ e₂ := by
    intro e₁ e₂ hj
    have hb : Joined (p e₂) (p e₁) := by
      have := (hj.map p'.continuous).symm
      rwa [ha', ha'] at this
    obtain ⟨x₃, hx₃⟩ := exists_fiber_joined hp hb
    let x₁ : fiber p (p e₁) := ⟨e₁, rfl⟩
    have hj' : Joined (fiberMap a ha _ x₁).1 (fiberMap a ha _ x₃).1 :=
      hj.trans (hx₃.map a.continuous)
    obtain ⟨g, hg⟩ := (joined_iff_exists_liftAct hp' (fiberMap a ha _ x₁) _ _).1 hj'
    obtain ⟨z, hz⟩ := pt0_surjective x₁ (liftAct hp x₁ 0 g (pt0 x₁ x₁))
    have hz3 : pt0 x₁ z = pt0 x₁ x₃ := by
      apply ((hF (p e₁)).2.2 0 x₁).1
      exact (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha _) rfl) hz).trans
        ((liftAct_natural hp hp' a ha x₁ 0 g (pt0 x₁ x₁)).symm.trans
          ((congrArg (liftAct hp' (fiberMap a ha _ x₁) 0 g) (map_pt0 _ _ _)).trans
            (hg.trans (map_pt0 _ _ _).symm)))
    have h13 : Joined x₁.1 x₃.1 :=
      (joined_iff_exists_liftAct hp x₁ x₁ x₃).2 ⟨g, hz.symm.trans hz3⟩
    exact h13.trans hx₃.symm
  refine ⟨h1, h2, fun n e => ?_⟩
  rcases n with _ | m
  · exact bijective_map_zero_of h1 h2 e
  exact bijective_map_succ_of_fiberMap hp hp' a ha hF m (⟨e, rfl⟩ : fiber p (p e))

end Comparison

/-! ### Fibrations with weakly contractible fibers -/

section Contractible

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

theorem homotopyGroup_eq_of_subsingleton [Subsingleton Y] (n : ℕ) (y : Y)
    (c d : HomotopyGroup (Fin n) Y y) : c = d := by
  induction c using Quotient.inductionOn with
  | h γ =>
  induction d using Quotient.inductionOn with
  | h δ => exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)

/-- A map from a nonempty space to a subsingleton is a weak equivalence as soon as some map from it
to a subsingleton is (that is, as soon as the source is weakly contractible). -/
theorem isCubicalWeakEquivalence_of_subsingleton [Subsingleton Y] [Subsingleton Z] [Nonempty X]
    (f : C(X, Y)) (g : C(X, Z)) (hg : IsCubicalWeakEquivalence g) : IsCubicalWeakEquivalence f :=
  ⟨fun y => ⟨Classical.arbitrary X, Subsingleton.elim (f _) y ▸ Joined.refl _⟩,
    fun x x' _ => hg.2.1 x x' (Subsingleton.elim (g x) (g x') ▸ Joined.refl _),
    fun n x => ⟨fun _ _ _ => (hg.2.2 n x).1 (homotopyGroup_eq_of_subsingleton _ _ _ _),
      fun _ => ⟨⟦GenLoop.const⟧, homotopyGroup_eq_of_subsingleton _ _ _ _⟩⟩⟩

end Contractible

section Bundle

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- The identity is a Serre fibration. -/
theorem isSerreFibration_id (B : Type v) [TopologicalSpace B] :
    IsSerreFibration (ContinuousMap.id B) :=
  fun _ _ H hH => ⟨H, hH, ContinuousMap.id_comp H⟩

instance subsingleton_fiber_id (b : B) : Subsingleton (fiber (ContinuousMap.id B) b) :=
  ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩

/-- **A Serre fibration with nonempty weakly contractible fibers is a weak equivalence** onto its
base. Weak contractibility of the fiber is the statement that the map to a point is a cubical weak
homotopy equivalence. -/
theorem isCubicalWeakEquivalence_of_weaklyContractible_fibers (hp : IsSerreFibration p)
    (hne : ∀ b, Nonempty (fiber p b))
    (hc : ∀ b, IsCubicalWeakEquivalence (ContinuousMap.const (fiber p b) ())) :
    IsCubicalWeakEquivalence p :=
  isCubicalWeakEquivalence_of_fiberMap hp (isSerreFibration_id B) p (ContinuousMap.id_comp p)
    fun b => haveI := hne b
      isCubicalWeakEquivalence_of_subsingleton _ _ (hc b)

end Bundle

end StableAdams.ArithmeticFractureSquare.Serre
