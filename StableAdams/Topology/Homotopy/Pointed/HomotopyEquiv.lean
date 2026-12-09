module

public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.CWComplex.Whitehead.Triad
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed homotopy equivalences, and the pointed CW-type Whitehead theorem

* `IsPtdHE f x₀ y₀`: `f` is a pointed homotopy equivalence: it preserves the basepoints and has a
  pointed inverse `g`, with homotopies `g f ≃ 1` and `f g ≃ 1` relative to the basepoint.
* `IsPtdHE.comp`, `IsPtdHE.id`, `IsPtdHE.isCubicalWeakEquivalence`.
* **`pointed_cw_type_weak_maps_are_equivalences`** (`pointed-cw-type-weak-maps-are-equivalences`):
  for `A` a Hausdorff CW complex with zero-cell basepoint and `T` with a specified pointed homotopy
  equivalence to such a complex, every pointed weak homotopy equivalence `A → T` is a pointed
  homotopy equivalence. The argument is the CW-triad Whitehead theorem for `(A; *, *) → (C; *, *)`.
  No well-pointedness of `T` is used.
-/

open scoped unitInterval Topology
open Set Topology StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u v w x

namespace StableAdams.ConnectiveComplexKTheory.Principalization

section Ptd

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- Precomposition of a relative homotopy. -/
def homotopyRelPrecomp {W : Type x} [TopologicalSpace W] {f₀ f₁ : C(Y, Z)} {S : Set Y}
    (F : ContinuousMap.HomotopyRel f₀ f₁ S) (g : C(W, Y)) (T : Set W) (hT : MapsTo g T S) :
    ContinuousMap.HomotopyRel (f₀.comp g) (f₁.comp g) T where
  toFun q := F (q.1, g q.2)
  continuous_toFun := F.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  map_zero_left w := F.apply_zero (g w)
  map_one_left w := F.apply_one (g w)
  prop' t w hw := by
    show F (t, g w) = f₀ (g w)
    exact F.eq_fst t (hT hw)

theorem _root_.ContinuousMap.HomotopicRel.precompMaps {W : Type x} [TopologicalSpace W] {f₀ f₁ : C(Y, Z)} {S : Set Y}
    (h : f₀.HomotopicRel f₁ S) (g : C(W, Y)) (T : Set W) (hT : MapsTo g T S) :
    (f₀.comp g).HomotopicRel (f₁.comp g) T :=
  h.map fun F => homotopyRelPrecomp F g T hT

/-- **Pointed homotopy equivalences.** -/
def IsPtdHE (f : C(X, Y)) (x₀ : X) (y₀ : Y) : Prop :=
  f x₀ = y₀ ∧ ∃ g : C(Y, X), g y₀ = x₀ ∧ (g.comp f).HomotopicRel (ContinuousMap.id X) {x₀} ∧
    (f.comp g).HomotopicRel (ContinuousMap.id Y) {y₀}

theorem IsPtdHE.id (x₀ : X) : IsPtdHE (ContinuousMap.id X) x₀ x₀ :=
  ⟨rfl, ContinuousMap.id X, rfl, ContinuousMap.HomotopicRel.refl _, ContinuousMap.HomotopicRel.refl _⟩

theorem IsPtdHE.comp {f : C(X, Y)} {g : C(Y, Z)} {x₀ : X} {y₀ : Y} {z₀ : Z} (hf : IsPtdHE f x₀ y₀)
    (hg : IsPtdHE g y₀ z₀) : IsPtdHE (g.comp f) x₀ z₀ := by
  obtain ⟨hf0, f', hf'0, hf1, hf2⟩ := hf
  obtain ⟨hg0, g', hg'0, hg1, hg2⟩ := hg
  refine ⟨by simp [hf0, hg0], f'.comp g', by simp [hg'0, hf'0], ?_, ?_⟩
  · -- f' g' g f ≃ f' f ≃ 1
    have h1 : ((f'.comp g').comp (g.comp f)) = f'.comp ((g'.comp g).comp f) := rfl
    rw [h1]
    have h2 := (hg1.precompMaps f {x₀} (by intro x hx; rw [hx]; exact hf0)).comp_continuousMap f'
    exact h2.trans (by simpa using hf1)
  · have h1 : ((g.comp f).comp (f'.comp g')) = g.comp ((f.comp f').comp g') := rfl
    rw [h1]
    have h2 := (hf2.precompMaps g' {z₀} (by intro x hx; rw [hx]; exact hg'0)).comp_continuousMap g
    exact h2.trans (by simpa using hg2)

/-- A pointed homotopy equivalence is in particular a homotopy equivalence. -/
def IsPtdHE.homotopyEquiv {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : IsPtdHE f x₀ y₀) :
    ContinuousMap.HomotopyEquiv X Y where
  toFun := f
  invFun := hf.2.choose
  left_inv := hf.2.choose_spec.2.1.homotopic
  right_inv := hf.2.choose_spec.2.2.homotopic

theorem IsPtdHE.isCubicalWeakEquivalence {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : IsPtdHE f x₀ y₀) :
    IsCubicalWeakEquivalence f :=
  (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical f).1
    (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv hf.homotopyEquiv)

end Ptd

/-! ### The pointed Whitehead theorem -/

section Whitehead

theorem isCubicalWeakEquivalence_of_subsingleton {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [Subsingleton X] [Subsingleton Y] (f : C(X, Y)) (hX : Nonempty X ∨ IsEmpty Y) :
    IsCubicalWeakEquivalence f := by
  rcases hX with hX | hY
  · obtain ⟨x⟩ := hX
    let e : ContinuousMap.HomotopyEquiv X Y :=
      { toFun := f
        invFun := ContinuousMap.const Y x
        left_inv := by
          have : (ContinuousMap.const Y x).comp f = ContinuousMap.id X := by
            ext a; exact Subsingleton.elim _ _
          rw [this]
        right_inv := by
          have : f.comp (ContinuousMap.const Y x) = ContinuousMap.id Y := by
            ext b; exact Subsingleton.elim _ _
          rw [this] }
    exact (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical f).1
      (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv e)
  · have : IsEmpty X := ⟨fun a => hY.false (f a)⟩
    exact isCubicalWeakEquivalence_of_isEmpty f

variable {A : Type u} [TopologicalSpace A] [T2Space A] [CWComplex (univ : Set A)]
  {C : Type v} [TopologicalSpace C] [T2Space C] [CWComplex (univ : Set C)]

/-- `univ ⊆ A` as a type. -/
abbrev uH (A : Type u) [TopologicalSpace A] : (univ : Set A) ≃ₜ A := Homeomorph.Set.univ A

/-- **The pointed Whitehead theorem for CW complexes**: a pointed weak equivalence between
Hausdorff CW complexes with zero-cell basepoints is a pointed homotopy equivalence. -/
theorem isPtdHE_of_weak_cw (a₀ : A) (ptA : CWComplex.Subcomplex (univ : Set A))
    (hptA : (ptA : Set A) = {a₀}) (c₀ : C) (ptC : CWComplex.Subcomplex (univ : Set C))
    (hptC : (ptC : Set C) = {c₀}) (f : C(A, C)) (hf0 : f a₀ = c₀)
    (hf : IsCubicalWeakEquivalence f) : IsPtdHE f a₀ c₀ := by
  let f' : C((univ : Set A), (univ : Set C)) :=
    ((uH C).symm : C(C, (univ : Set C))).comp (f.comp (uH A : C((univ : Set A), A)))
  have hf'w : IsCubicalWeakEquivalence f' := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical] at hf ⊢
    exact (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (uH C).symm.toHomotopyEquiv).comp
      (hf.comp (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (uH A).toHomotopyEquiv))
  have hmaps : MapsTo f' {x : (univ : Set A) | (x : A) ∈ (ptA : Set A)}
      {y : (univ : Set C) | (y : C) ∈ (ptC : Set C)} := by
    intro x hx
    simp only [mem_ofPred_eq, hptA, mem_singleton_iff] at hx
    show f x.1 ∈ (ptC : Set C)
    rw [hx, hf0, hptC]; rfl
  have hsA : Subsingleton {x : (univ : Set A) | (x : A) ∈ (ptA : Set A)} :=
    ⟨fun a b => by
      have ha := a.2; have hb := b.2
      simp only [mem_ofPred_eq, hptA, mem_singleton_iff] at ha hb
      exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
  have hsC : Subsingleton {y : (univ : Set C) | (y : C) ∈ (ptC : Set C)} :=
    ⟨fun a b => by
      have ha := a.2; have hb := b.2
      simp only [mem_ofPred_eq, hptC, mem_singleton_iff] at ha hb
      exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
  have hneA : Nonempty {x : (univ : Set A) | (x : A) ∈ (ptA : Set A)} :=
    ⟨⟨⟨a₀, trivial⟩, by simp [hptA]⟩⟩
  have hsA2 : Subsingleton ({x : (univ : Set A) | (x : A) ∈ (ptA : Set A)} ∩
      {x : (univ : Set A) | (x : A) ∈ (ptA : Set A)} : Set (univ : Set A)) :=
    ⟨fun a b => by
      have ha := a.2.1; have hb := b.2.1
      simp only [mem_ofPred_eq, hptA, mem_singleton_iff] at ha hb
      exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
  have hsC2 : Subsingleton ({y : (univ : Set C) | (y : C) ∈ (ptC : Set C)} ∩
      {y : (univ : Set C) | (y : C) ∈ (ptC : Set C)} : Set (univ : Set C)) :=
    ⟨fun a b => by
      have ha := a.2.1; have hb := b.2.1
      simp only [mem_ofPred_eq, hptC, mem_singleton_iff] at ha hb
      exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
  have hneA2 : Nonempty ({x : (univ : Set A) | (x : A) ∈ (ptA : Set A)} ∩
      {x : (univ : Set A) | (x : A) ∈ (ptA : Set A)} : Set (univ : Set A)) :=
    ⟨⟨hneA.some.1, hneA.some.2, hneA.some.2⟩⟩
  obtain ⟨e, H, J, he, hinv, -, -, hH, -, -, hJ, -, -⟩ :=
    cw_triad_weak_equivalence_whitehead f' ptA ptA ptC ptC hmaps hmaps hf'w
      (isCubicalWeakEquivalence_of_subsingleton _ (Or.inl hneA))
      (isCubicalWeakEquivalence_of_subsingleton _ (Or.inl hneA))
      (isCubicalWeakEquivalence_of_subsingleton _ (Or.inl hneA2))
  have hc₀ : (c₀ : C) ∈ (ptC : Set C) := by rw [hptC]; rfl
  have ha₀ : (a₀ : A) ∈ (ptA : Set A) := by rw [hptA]; rfl
  let g : C(C, A) := (uH A : C((univ : Set A), A)).comp (e.invFun.comp ((uH C).symm : C(C, (univ : Set C))))
  have hg0 : g c₀ = a₀ := by
    have := hinv (x := (⟨c₀, trivial⟩ : (univ : Set C))) hc₀
    simp only [mem_ofPred_eq, hptA, mem_singleton_iff] at this
    exact this
  refine ⟨hf0, g, hg0, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { toFun := fun q => (J (q.1, (uH A).symm q.2) : A)
        continuous_toFun := continuous_subtype_val.comp (J.continuous.comp
          (continuous_fst.prodMk ((uH A).symm.continuous.comp continuous_snd)))
        map_zero_left := fun a => by
          have := (J.apply_zero ((uH A).symm a)).trans
            (congrArg e.invFun (DFunLike.congr_fun he ((uH A).symm a)))
          exact congrArg Subtype.val this
        map_one_left := fun a => congrArg Subtype.val (J.apply_one ((uH A).symm a))
        prop' := fun t a ha => by
          rw [mem_singleton_iff] at ha
          rw [ha]
          have h1 := hJ t ⟨a₀, trivial⟩ ha₀
          simp only [hptA, mem_singleton_iff] at h1
          show (J (t, ⟨a₀, trivial⟩) : A) = g (f a₀)
          rw [hf0, hg0]; exact h1 }
  · exact
      { toFun := fun q => (H (q.1, (uH C).symm q.2) : C)
        continuous_toFun := continuous_subtype_val.comp (H.continuous.comp
          (continuous_fst.prodMk ((uH C).symm.continuous.comp continuous_snd)))
        map_zero_left := fun c => by
          have := (H.apply_zero ((uH C).symm c)).trans
            (DFunLike.congr_fun he (e.invFun ((uH C).symm c)))
          exact congrArg Subtype.val this
        map_one_left := fun c => congrArg Subtype.val (H.apply_one ((uH C).symm c))
        prop' := fun t c hc => by
          rw [mem_singleton_iff] at hc
          rw [hc]
          have h1 := hH t ⟨c₀, trivial⟩ hc₀
          simp only [hptC, mem_singleton_iff] at h1
          show (H (t, ⟨c₀, trivial⟩) : C) = f (g c₀)
          rw [hg0, hf0]; exact h1 }

/-- **`pointed-cw-type-weak-maps-are-equivalences`.** Let `A` be a Hausdorff CW complex with
zero-cell basepoint `a₀` and let `T` admit a specified pointed homotopy equivalence `v` to a
Hausdorff CW complex `C` with zero-cell basepoint. Every pointed weak homotopy equivalence
`f : A → T` is a pointed homotopy equivalence. -/
theorem pointed_cw_type_weak_maps_are_equivalences {T : Type w} [TopologicalSpace T] (a₀ : A)
    (ptA : CWComplex.Subcomplex (univ : Set A)) (hptA : (ptA : Set A) = {a₀}) (c₀ : C)
    (ptC : CWComplex.Subcomplex (univ : Set C)) (hptC : (ptC : Set C) = {c₀}) (t₀ : T)
    (v : C(T, C)) (hv : IsPtdHE v t₀ c₀) (f : C(A, T)) (hf0 : f a₀ = t₀)
    (hf : IsCubicalWeakEquivalence f) : IsPtdHE f a₀ t₀ := by
  have hvf : IsPtdHE (v.comp f) a₀ c₀ := by
    refine isPtdHE_of_weak_cw a₀ ptA hptA c₀ ptC hptC _ (by simp [hf0, hv.1]) ?_
    rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical] at hf ⊢
    exact ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical v).2
      hv.isCubicalWeakEquivalence).comp hf
  obtain ⟨-, e', he'0, he1, he2⟩ := hvf
  obtain ⟨hv0, v', hv'0, hv1, -⟩ := hv
  let g : C(T, A) := e'.comp v
  have hg0 : g t₀ = a₀ := by simp [g, hv0, he'0]
  refine ⟨hf0, g, hg0, he1, ?_⟩
  -- `f ≃ v' v f` relative to `a₀`
  have hf' : f.HomotopicRel ((v'.comp v).comp f) {a₀} := by
    have := hv1.precompMaps f {a₀} (by intro x hx; rw [hx]; exact hf0)
    simpa using this.symm
  have hgmaps : MapsTo g {t₀} {a₀} := by intro x hx; rw [hx]; exact hg0
  -- `f g ≃ v' (v f e') v`
  have h1 : (f.comp g).HomotopicRel (v'.comp (((v.comp f).comp e').comp v)) {t₀} := by
    have := hf'.precompMaps g {t₀} hgmaps
    simpa [g, ContinuousMap.comp_assoc] using this
  -- `v' (v f e') v ≃ v' v`
  have h2 : (v'.comp (((v.comp f).comp e').comp v)).HomotopicRel (v'.comp v) {t₀} := by
    have := (he2.precompMaps v {t₀} (by intro x hx; rw [hx]; exact hv0)).comp_continuousMap v'
    simpa using this
  exact h1.trans (h2.trans hv1)

end Whitehead

end StableAdams.ConnectiveComplexKTheory.Principalization
