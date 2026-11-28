module

public import StableAdams.Topology.Homotopy.Cofibration.Pushout
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.CWComplex.HomotopyExtension.FiniteRelCWComplex
import StableAdams.Topology.Homotopy.Cofibration.NDRProductUnion

@[expose] public section

/-!
# Homotopy equivalences of well-pointed spaces are based homotopy equivalences

For a based map `f : (X, x₀) → (Y, y₀)` of well-pointed spaces, the reduced mapping cylinder
`M̄_f = (X × I) ⊔_{X × ∂I ∪ {x₀} × I} (X ∨ Y)` contains `X` as a closed HEP subspace (pushouts of
the closed HEP inclusions `{y₀} ⊂ Y` and `X × ∂I ∪ {x₀} × I ⊂ X × I`). If `f` is a homotopy
equivalence, so is `i : X → M̄_f`; a strong deformation retraction `r` of `M̄_f` onto `X` gives the
based inverse `g = r j` of `f`, with based homotopies `g f ≃ r i = 1` and `f g = p i r j ≃ p j = 1`.
-/

open unitInterval Topology Set StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ArithmeticFractureSquare.PathModels (projI projI_eq continuous_projI)

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.CWHEP

/-! ### The interval boundary -/

/-- The boundary `∂I = {0, 1}` of the unit interval. -/
def intervalBoundary : Set I := {0, 1}

theorem coe_projI_eq (z : ℝ) : (projI z : ℝ) = max 0 (min 1 z) := rfl

/-- Explicit NDR data for `∂I ⊂ I`: `u t = min(1, 3t, 3 - 3t)` and the radial stretch
`h (t, s) = 1/2 + (t - 1/2)(1 + 2s)`, clamped to `I`. -/
def intervalBoundaryNDR : NDRPair intervalBoundary where
  u := ⟨fun t => projI (min (3 * (t : ℝ)) (3 - 3 * t)),
    by fun_prop⟩
  h := ⟨fun p => projI (1 / 2 + ((p.1 : ℝ) - 1 / 2) * (1 + 2 * p.2)),
    by fun_prop⟩
  preimage_zero := by
    ext t
    simp only [mem_preimage, mem_singleton_iff, intervalBoundary,
      mem_insert_iff]
    change projI (min (3 * (t : ℝ)) (3 - 3 * t)) = 0 ↔ t = 0 ∨ t = 1
    rw [← Subtype.coe_inj, coe_projI_eq, Set.Icc.coe_zero]
    have h0 := t.2.1
    have h1 := t.2.2
    constructor
    · intro h
      have : min (3 * (t : ℝ)) (3 - 3 * t) ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have : 0 < min 1 (min (3 * (t : ℝ)) (3 - 3 * t)) := lt_min one_pos hc
        linarith [le_max_right 0 (min 1 (min (3 * (t : ℝ)) (3 - 3 * t)))]
      rcases min_le_iff.1 this with h' | h'
      · left; exact Subtype.ext (by rw [Set.Icc.coe_zero]; linarith)
      · right; exact Subtype.ext (by rw [Set.Icc.coe_one]; linarith)
    · rintro (rfl | rfl) <;> norm_num
  h_zero t := by
    change projI _ = t
    exact projI_eq (by simp only [Set.Icc.coe_zero]; ring)
  h_fix a ha t := by
    change projI _ = a
    rcases ha with rfl | rfl
    · exact projI_of_nonpos (by simp only [Set.Icc.coe_zero]; nlinarith [t.2.1])
    · exact projI_of_one_le (by simp only [Set.Icc.coe_one]; nlinarith [t.2.1])
  h_mem t s hlt hle := by
    change projI _ = 0 ∨ projI _ = 1
    have hlt' : (projI (min (3 * (t : ℝ)) (3 - 3 * t)) : ℝ) < 1 := hlt
    have hle' : (projI (min (3 * (t : ℝ)) (3 - 3 * t)) : ℝ) ≤ s := hle
    rw [coe_projI_eq] at hlt' hle'
    have h0 := t.2.1
    have h1 := t.2.2
    have hs := s.2.2
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · have hm : min (3 * (t : ℝ)) (3 - 3 * t) = 3 * t := min_eq_left (by linarith)
      rw [hm] at hlt' hle'
      have h3 : 3 * (t : ℝ) < 1 := by
        by_contra hc; replace hc := not_lt.1 hc
        rw [min_eq_left hc, max_eq_right zero_le_one] at hlt'; exact lt_irrefl _ hlt'
      rw [min_eq_right h3.le, max_eq_right (by linarith)] at hle'
      left
      exact projI_of_nonpos (by nlinarith)
    · have hm : min (3 * (t : ℝ)) (3 - 3 * t) = 3 - 3 * t := min_eq_right (by linarith)
      rw [hm] at hlt' hle'
      have h3 : 3 - 3 * (t : ℝ) < 1 := by
        by_contra hc; replace hc := not_lt.1 hc
        rw [min_eq_left hc, max_eq_right zero_le_one] at hlt'; exact lt_irrefl _ hlt'
      rw [min_eq_right h3.le, max_eq_right (by linarith)] at hle'
      right
      exact projI_of_one_le (by nlinarith)

/-- `∂I ⊂ I` is a closed HEP inclusion. -/
theorem isClosedHEP_intervalBoundary : IsClosedHEP.{0} intervalBoundary :=
  intervalBoundaryNDR.isClosedHEP

/-! ### Ranges of HEP maps -/

/-- If a map `i` has the HEP, so does the inclusion of its range. -/
theorem hasHEP_incl_range {A : Type v} {M : Type u} [TopologicalSpace A]
    [TopologicalSpace M] (i : C(A, M)) (hi : HasHEP.{w} i) : HasHEP.{w} (incl (range i)) := by
  intro Z _ g H hH
  let ρ : C(A, range i) := ⟨rangeFactorization i, i.continuous.subtype_mk _⟩
  obtain ⟨G, hG0, hG⟩ := hi Z g (H.comp (ρ.prodMap (ContinuousMap.id I))) fun a => hH (ρ a)
  refine ⟨G, hG0, ?_⟩
  rintro ⟨_, a, rfl⟩ t
  exact hG a t

/-! ### The reduced mapping cylinder -/

section Cylinder

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

variable (x₀ y₀) in
/-- The constant map `{y₀} → X` at `x₀`, along which the wedge is formed. -/
def wedgeMap : C(({y₀} : Set Y), X) := ContinuousMap.const _ x₀

variable (x₀ y₀) in
/-- The wedge `X ∨ Y = Y ⊔_{y₀} X`. -/
abbrev Wedge : Type u := Pushout (wedgeMap x₀ y₀)

theorem wedge_inB_base : Pushout.inB (wedgeMap x₀ y₀) y₀ = Pushout.inX (wedgeMap x₀ y₀) x₀ :=
  Pushout.inB_eq_inX (f := wedgeMap x₀ y₀) ⟨y₀, rfl⟩

variable (x₀) in
/-- The subspace `X × ∂I ∪ {x₀} × I` of the cylinder `X × I`. -/
def cylEnds : Set (X × I) := coordUnion {x₀} intervalBoundary

omit [TopologicalSpace X] in
theorem mem_cylEnds_zero (x : X) : (x, (0 : I)) ∈ cylEnds x₀ := Or.inr ⟨trivial, Or.inl rfl⟩

omit [TopologicalSpace X] in
theorem mem_cylEnds_one (x : X) : (x, (1 : I)) ∈ cylEnds x₀ := Or.inr ⟨trivial, Or.inr rfl⟩

omit [TopologicalSpace X] in
theorem mem_cylEnds_base (t : I) : (x₀, t) ∈ cylEnds x₀ := Or.inl ⟨rfl, trivial⟩

open Classical in
/-- The attaching map `X × ∂I ∪ {x₀} × I → X ∨ Y`: `(x, 0) ↦ x`, `(x, 1) ↦ f x`, and the
basepoint track `{x₀} × I` to the wedge point. -/
def attachMap (f : C(X, Y)) (hf : f x₀ = y₀) (hx : IsClosed ({x₀} : Set X)) :
    C(cylEnds x₀, Wedge x₀ y₀) where
  toFun p := if p.1.2 = 0 then Pushout.inX _ p.1.1 else
    if p.1.2 = 1 then Pushout.inB _ (f p.1.1) else Pushout.inX _ x₀
  continuous_toFun := by
    let S₀ : Set (cylEnds x₀) := {p | p.1.2 = 0}
    let S₁ : Set (cylEnds x₀) := {p | p.1.2 = 1}
    let S₂ : Set (cylEnds x₀) := {p | p.1.1 ∈ ({x₀} : Set X)}
    have hS₀ : IsClosed S₀ := isClosed_eq (by fun_prop) continuous_const
    have hS₁ : IsClosed S₁ := isClosed_eq (by fun_prop) continuous_const
    have hS₂ : IsClosed S₂ := hx.preimage (by fun_prop)
    have hcov : (univ : Set (cylEnds x₀)) = S₀ ∪ S₁ ∪ S₂ := by
      ext ⟨⟨x, t⟩, hp⟩
      simp only [mem_univ, true_iff]
      rcases hp with ⟨hx, -⟩ | ⟨-, ht | ht⟩
      · exact Or.inr hx
      · exact Or.inl (Or.inl ht)
      · exact Or.inl (Or.inr ht)
    refine continuousOn_univ.1 ?_
    rw [hcov]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hS₀ hS₁) ?_
      (hS₀.union hS₁) hS₂
    · refine ((Pushout.inX (wedgeMap x₀ y₀)).continuous.comp (by fun_prop :
        Continuous fun p : cylEnds x₀ => p.1.1)).continuousOn.congr fun p hp => ?_
      simp only [Function.comp_apply, show p.1.2 = 0 from hp, ↓reduceIte]
    · refine ((Pushout.inB (wedgeMap x₀ y₀)).continuous.comp (f.continuous.comp (by fun_prop :
        Continuous fun p : cylEnds x₀ => p.1.1))).continuousOn.congr fun p hp => ?_
      have h1 : p.1.2 = 1 := hp
      simp only [Function.comp_apply, h1, one_ne_zero, ↓reduceIte]
    · refine (continuousOn_const (c := Pushout.inX (wedgeMap x₀ y₀) x₀)).congr fun p hp => ?_
      have h2 : p.1.1 = x₀ := hp
      simp only [h2, hf]
      split_ifs
      · rfl
      · exact wedge_inB_base
      · rfl

/-- The projection `X ∨ Y → Y`, `x ↦ f x`, `y ↦ y`. -/
def wedgeProj (f : C(X, Y)) (hf : f x₀ = y₀) : C(Wedge x₀ y₀, Y) :=
  ⟨Pushout.desc id f fun a => by rcases a with ⟨y, rfl⟩; exact hf.symm,
    Pushout.continuous_of continuous_id f.continuous⟩

section Attach

variable (f : C(X, Y)) (hf : f x₀ = y₀) (hx : IsClosed ({x₀} : Set X))

theorem attachMap_zero (x : X) :
    attachMap f hf hx ⟨(x, 0), mem_cylEnds_zero x⟩ = Pushout.inX _ x := by
  change ite _ _ _ = _
  simp

theorem attachMap_one (x : X) :
    attachMap f hf hx ⟨(x, 1), mem_cylEnds_one x⟩ = Pushout.inB _ (f x) := by
  change ite _ _ _ = _
  simp

theorem attachMap_base (t : I) :
    attachMap f hf hx ⟨(x₀, t), mem_cylEnds_base t⟩ = Pushout.inX _ x₀ := by
  change ite _ _ _ = _
  split_ifs
  · rfl
  · rw [hf]; exact wedge_inB_base
  · rfl

/-- The reduced mapping cylinder `M̄_f = (X × I) ⊔_{X × ∂I ∪ {x₀} × I} (X ∨ Y)`: the mapping
cylinder of `f` with the basepoint track `{x₀} × I` collapsed to the wedge point. -/
abbrev RedCyl : Type u := Pushout (attachMap f hf hx)

/-- The bottom inclusion `i : X → M̄_f`, `x ↦ [x, 0]`. -/
def cylBot : C(X, RedCyl f hf hx) :=
  (Pushout.inX (attachMap f hf hx)).comp (Pushout.inX (wedgeMap x₀ y₀))

/-- The top inclusion `j : Y → M̄_f`. -/
def cylTop : C(Y, RedCyl f hf hx) :=
  (Pushout.inX (attachMap f hf hx)).comp (Pushout.inB (wedgeMap x₀ y₀))

/-- The point `[x, t]` of the cylinder. -/
def cylPt : C(X × I, RedCyl f hf hx) := Pushout.inB (attachMap f hf hx)

theorem cylPt_zero (x : X) : cylPt f hf hx (x, 0) = cylBot f hf hx x := by
  rw [cylPt, Pushout.inB_eq_inX ⟨(x, 0), mem_cylEnds_zero x⟩, attachMap_zero]; rfl

theorem cylPt_one (x : X) : cylPt f hf hx (x, 1) = cylTop f hf hx (f x) := by
  rw [cylPt, Pushout.inB_eq_inX ⟨(x, 1), mem_cylEnds_one x⟩, attachMap_one]; rfl

theorem cylPt_base (t : I) : cylPt f hf hx (x₀, t) = cylBot f hf hx x₀ := by
  rw [cylPt, Pushout.inB_eq_inX ⟨(x₀, t), mem_cylEnds_base t⟩, attachMap_base]; rfl

theorem cylTop_base : cylTop f hf hx y₀ = cylBot f hf hx x₀ := by
  change Pushout.inX _ _ = Pushout.inX _ _
  rw [wedge_inB_base]


/-- The cylinder projection `p : M̄_f → Y`, `[x, t] ↦ f x`, `y ↦ y`. -/
def cylProj : C(RedCyl f hf hx, Y) :=
  ⟨Pushout.desc (fun q : X × I => f q.1) (wedgeProj f hf) fun a => by
      obtain ⟨⟨x, t⟩, ha⟩ := a
      rcases ha with ⟨hx', -⟩ | ⟨-, ht | ht⟩
      · change x = x₀ at hx'
        subst hx'
        exact congrArg (wedgeProj f hf) (attachMap_base f hf hx t).symm
      · change t = 0 at ht
        subst ht
        exact congrArg (wedgeProj f hf) (attachMap_zero f hf hx x).symm
      · change t = 1 at ht
        subst ht
        exact congrArg (wedgeProj f hf) (attachMap_one f hf hx x).symm,
    Pushout.continuous_of (f.continuous.comp continuous_fst) (wedgeProj f hf).continuous⟩

theorem cylProj_cylBot (x : X) : cylProj f hf hx (cylBot f hf hx x) = f x := rfl

theorem cylProj_cylTop (y : Y) : cylProj f hf hx (cylTop f hf hx y) = y := rfl

/-- The cylinder track `t ↦ [x, t]` from `i` to `j f`, fixed at the basepoint. -/
def cylTrack : ContinuousMap.HomotopyRel (cylBot f hf hx) ((cylTop f hf hx).comp f) {x₀} where
  toFun q := cylPt f hf hx (q.2, q.1)
  continuous_toFun := by fun_prop
  map_zero_left x := cylPt_zero f hf hx x
  map_one_left x := cylPt_one f hf hx x
  prop' t x h := by
    rw [mem_singleton_iff] at h
    subst h
    exact cylPt_base f hf hx t

/-- The time function `(s, t) ↦ min (t + s) 1` of the cylinder shrinking. -/
def shrinkClock (s t : I) : I := projI (t + s)

theorem shrinkClock_zero_right (s : I) : shrinkClock s 0 = s :=
  projI_eq (by simp)

theorem shrinkClock_zero_left (t : I) : shrinkClock 0 t = t :=
  projI_eq (by simp)

theorem shrinkClock_one_right (s : I) : shrinkClock s 1 = 1 :=
  projI_of_one_le (by simp; exact s.2.1)

theorem shrinkClock_one_left (t : I) : shrinkClock 1 t = 1 :=
  projI_of_one_le (by simp; exact t.2.1)

/-- The shrinking on the wedge part, at time `s`: `x ↦ [x, s]`, `y ↦ y`. -/
def wedgeShrink : C(Wedge x₀ y₀ × I, RedCyl f hf hx) :=
  ⟨fun q => Pushout.desc (cylTop f hf hx) (fun x => cylPt f hf hx (x, q.2)) (fun a => by
      change cylTop f hf hx a.1 = cylPt f hf hx (x₀, q.2)
      rw [show a.1 = y₀ from a.2, cylTop_base, cylPt_base]) q.1,
    Pushout.continuous_prod_of ((cylTop f hf hx).continuous.comp continuous_fst)
      (cylPt f hf hx).continuous⟩

/-- The cylinder shrinking `M̄_f × I → M̄_f`, `([x, t], s) ↦ [x, min (t + s) 1]`. -/
def cylShrink : C(RedCyl f hf hx × I, RedCyl f hf hx) :=
  ⟨fun q => Pushout.desc (fun b : X × I => cylPt f hf hx (b.1, shrinkClock q.2 b.2))
      (fun w => wedgeShrink f hf hx (w, q.2)) (fun a => by
        obtain ⟨⟨x, t⟩, ha⟩ := a
        rcases ha with ⟨hx', -⟩ | ⟨-, ht | ht⟩
        · change x = x₀ at hx'
          subst hx'
          change cylPt f hf hx (x, _) = wedgeShrink f hf hx (attachMap f hf hx
            ⟨(x, t), mem_cylEnds_base t⟩, q.2)
          rw [attachMap_base, cylPt_base]
          exact (cylPt_base f hf hx q.2).symm
        · change t = _ at ht
          subst ht
          change cylPt f hf hx (x, _) = wedgeShrink f hf hx (attachMap f hf hx
            ⟨(x, 0), mem_cylEnds_zero x⟩, q.2)
          rw [attachMap_zero, shrinkClock_zero_right]
          rfl
        · change t = _ at ht
          subst ht
          change cylPt f hf hx (x, _) = wedgeShrink f hf hx (attachMap f hf hx
            ⟨(x, 1), mem_cylEnds_one x⟩, q.2)
          rw [attachMap_one, shrinkClock_one_right, cylPt_one]
          rfl) q.1,
    Pushout.continuous_prod_of
      ((cylPt f hf hx).continuous.comp (continuous_fst.fst.prodMk
        (continuous_projI.comp (by fun_prop))))
      ((wedgeShrink f hf hx).continuous.comp continuous_id)⟩

/-- The deformation from `1_{M̄_f}` to `j p`. -/
def cylDeformation :
    ContinuousMap.Homotopy (ContinuousMap.id (RedCyl f hf hx)) ((cylTop f hf hx).comp
      (cylProj f hf hx)) where
  toFun q := cylShrink f hf hx (q.2, q.1)
  continuous_toFun := by fun_prop
  map_zero_left m := by
    induction m using Pushout.ind with
    | hB b =>
      change cylPt f hf hx (b.1, shrinkClock 0 b.2) = _
      rw [shrinkClock_zero_left]
      rfl
    | hX w =>
      induction w using Pushout.ind with
      | hB y => rfl
      | hX x =>
        change cylPt f hf hx (x, 0) = _
        rw [cylPt_zero]
        rfl
  map_one_left m := by
    induction m using Pushout.ind with
    | hB b =>
      change cylPt f hf hx (b.1, shrinkClock 1 b.2) = _
      rw [shrinkClock_one_left, cylPt_one]
      rfl
    | hX w =>
      induction w using Pushout.ind with
      | hB y => rfl
      | hX x =>
        change cylPt f hf hx (x, 1) = _
        rw [cylPt_one]
        rfl

theorem hasHEP_cylBot (hX : IsClosedHEP.{u} ({x₀} : Set X))
    (hY : IsClosedHEP.{u} ({y₀} : Set Y)) : HasHEP.{u} (cylBot f hf hx) :=
  HasHEP.comp' (Pushout.hasHEP_inX hY.2)
    (Pushout.hasHEP_inX (ndr_prod_union_exact.{u, 0, u} hX isClosedHEP_intervalBoundary).2)

theorem isEmbedding_cylBot (hX : IsClosedHEP.{u} ({x₀} : Set X))
    (hY : IsClosedHEP.{u} ({y₀} : Set Y)) : IsEmbedding (cylBot f hf hx) :=
  ((Pushout.isClosedEmbedding_inX
    (ndr_prod_union_exact.{u, 0, u} hX isClosedHEP_intervalBoundary).1).comp
    (Pushout.isClosedEmbedding_inX hY.1)).toIsEmbedding

end Attach

end Cylinder

/-! ### The upgrade -/

/-- **Well-pointed homotopy equivalence upgrade.** Let `f : (X, x₀) → (Y, y₀)` be a based map of
well-pointed spaces (each basepoint inclusion is a closed HEP inclusion), and let `g` be an
unbased homotopy inverse of `f`. Then `f` is a based homotopy equivalence: it has a based
homotopy inverse and both composites are homotopic to the identities relative to the
basepoints. -/
theorem exists_basedHomotopyEquiv_of_homotopic {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} (hX : IsClosedHEP.{u} ({x₀} : Set X))
    (hY : IsClosedHEP.{u} ({y₀} : Set Y)) (f : C(X, Y)) (hf : f x₀ = y₀) (g : C(Y, X))
    (hgf : (g.comp f).Homotopic (ContinuousMap.id X))
    (hfg : (f.comp g).Homotopic (ContinuousMap.id Y)) :
    ∃ e : BasedHomotopyEquiv X Y x₀ y₀, e.toFun = f := by
  set hx := hX.1
  set i := cylBot f hf hx
  set j := cylTop f hf hx
  set p := cylProj f hf hx
  have hemb := isEmbedding_cylBot f hf hx hX hY
  let E := hemb.toHomeomorph
  have hE : ∀ x, (E x : RedCyl f hf hx) = i x := fun x => rfl
  have hEs : ∀ a : range i, i (E.symm a) = a := fun a => by
    rw [← hE, E.apply_symm_apply]
  let c₀ : C(RedCyl f hf hx, X) := g.comp p
  let c : C(RedCyl f hf hx, range i) := (E : C(X, range i)).comp c₀
  have hc₁ : ((incl (range i)).comp c).Homotopic (ContinuousMap.id _) := by
    have h1 : (i.comp c₀).Homotopic ((j.comp f).comp c₀) :=
      ContinuousMap.Homotopic.comp ⟨(cylTrack f hf hx).toHomotopy⟩ (ContinuousMap.Homotopic.refl c₀)
    have h2 : (j.comp ((f.comp g).comp p)).Homotopic (j.comp ((ContinuousMap.id Y).comp p)) :=
      (ContinuousMap.Homotopic.refl j).comp (hfg.comp (ContinuousMap.Homotopic.refl p))
    have h3 : (ContinuousMap.id _).Homotopic (j.comp p) := ⟨cylDeformation f hf hx⟩
    exact h1.trans (h2.trans h3.symm)
  have hc₂ : (c.comp (incl (range i))).Homotopic (ContinuousMap.id _) := by
    have heq : c.comp (incl (range i)) =
        (E : C(X, range i)).comp ((g.comp f).comp (E.symm : C(range i, X))) := by
      ext a
      change ((E (g (p (a : RedCyl f hf hx)))) : RedCyl f hf hx) =
        E (g (p (i (E.symm a))))
      rw [hEs]
    have hid : (E : C(X, range i)).comp ((ContinuousMap.id X).comp (E.symm : C(range i, X))) =
        ContinuousMap.id _ := by
      ext a
      exact congrArg Subtype.val (E.apply_symm_apply a)
    rw [heq, ← hid]
    exact (ContinuousMap.Homotopic.refl _).comp
      (hgf.comp (ContinuousMap.Homotopic.refl _))
  obtain ⟨r', hr', ⟨K⟩⟩ :=
    exists_strongDeformationRetract_of_hasHEP_of_homotopyEquiv
      (hasHEP_incl_range i (hasHEP_cylBot f hf hx hX hY)) c hc₁ hc₂
  let r : C(RedCyl f hf hx, X) := (E.symm : C(range i, X)).comp r'
  have hri : ∀ x, r (i x) = x := fun x => by
    have : r' (i x) = ⟨i x, x, rfl⟩ := DFunLike.congr_fun hr' ⟨i x, x, rfl⟩
    change E.symm (r' (i x)) = x
    rw [this]
    exact hemb.toHomeomorph_symm_apply x
  have hir : ∀ m, i (r m) = (r' m : RedCyl f hf hx) := fun m => hEs (r' m)
  have hjy : j y₀ = i x₀ := cylTop_base f hf hx
  have hgy : r (j y₀) = x₀ := by rw [hjy, hri]
  let T := cylTrack f hf hx
  refine ⟨⟨f, r.comp j, hf, hgy, ?_, ?_⟩, rfl⟩
  · exact
      { toFun := fun q => r (T (σ q.1, q.2))
        continuous_toFun := by fun_prop
        map_zero_left := fun x => by
          change r (T (σ 0, x)) = r (j (f x))
          rw [symm_zero, T.apply_one]
          rfl
        map_one_left := fun x => by
          change r (T (σ 1, x)) = x
          rw [symm_one, T.apply_zero]
          exact hri x
        prop' := fun t x hx' => by
          rw [mem_singleton_iff] at hx'
          rw [hx']
          change r (T (σ t, x₀)) = r (j (f x₀))
          rw [T.eq_fst _ rfl, hf, hjy] }
  · exact
      { toFun := fun q => p (K (σ q.1, j q.2))
        continuous_toFun := by fun_prop
        map_zero_left := fun y => by
          change p (K (σ 0, j y)) = f (r (j y))
          rw [symm_zero, K.apply_one]
          change p ((r' (j y)) : RedCyl f hf hx) = _
          rw [← hir]
          rfl
        map_one_left := fun y => by
          change p (K (σ 1, j y)) = y
          rw [symm_one, K.apply_zero]
          rfl
        prop' := fun t y hy => by
          rw [mem_singleton_iff] at hy
          rw [hy]
          change p (K (σ t, j y₀)) = f (r (j y₀))
          rw [K.eq_fst _ (show j y₀ ∈ range i from ⟨x₀, hjy.symm⟩), hgy, hf]
          rfl }

/-- The upgrade from a homotopy equivalence whose forward map is the based map `f`. -/
theorem exists_basedHomotopyEquiv_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} (hX : IsClosedHEP.{u} ({x₀} : Set X))
    (hY : IsClosedHEP.{u} ({y₀} : Set Y)) (f : C(X, Y)) (hf : f x₀ = y₀)
    (e : ContinuousMap.HomotopyEquiv X Y) (he : e.toFun = f) :
    ∃ e' : BasedHomotopyEquiv X Y x₀ y₀, e'.toFun = f :=
  exists_basedHomotopyEquiv_of_homotopic hX hY f hf e.invFun (he ▸ e.left_inv)
    (he ▸ e.right_inv)

/-- A based homotopy equivalence as based homotopy-equivalence data. -/
def BasedHomotopyEquiv.toBasedHtpyEquivData {A : Type v} {B : Type w} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} (e : BasedHomotopyEquiv A B a₀ b₀) :
    StableAdams.ArithmeticFractureSquare.PathModels.BasedHtpyEquivData A B a₀ b₀ where
  e := e.toFun
  c := e.invFun
  η := e.left.toHomotopy
  ε := e.right.toHomotopy
  e_mem a ha := by rw [mem_singleton_iff] at ha ⊢; rw [ha, e.map_base]
  c_mem b hb := by rw [mem_singleton_iff] at hb ⊢; rw [hb, e.inv_map_base]
  η_const a ha t := by
    refine (e.left.eq_fst t ha).trans ?_
    rw [mem_singleton_iff] at ha
    subst ha
    change e.invFun (e.toFun a) = a
    rw [e.map_base, e.inv_map_base]
  ε_const b hb t := by
    refine (e.right.eq_fst t hb).trans ?_
    rw [mem_singleton_iff] at hb
    subst hb
    change e.toFun (e.invFun b) = b
    rw [e.inv_map_base, e.map_base]

end StableAdams.ArithmeticFractureSquare.CWHEP
