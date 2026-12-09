module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# The homotopy extension property of relative CW complexes and deformation retractions

* For a finite relative CW complex `C` with base `D` in a Hausdorff space, the inclusion of `D`
  into `C` has the homotopy extension property, for targets in every universe.
* A subset of a Hausdorff space with the homotopy extension property is closed.
* If `A ⊂ X` has the homotopy extension property and its inclusion is a homotopy equivalence, then
  `A` is a strong deformation retract of `X`: there is a retraction `r : X → A` and a homotopy
  from `1_X` to `i ∘ r` fixed on `A`.
-/

open unitInterval Topology Set StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.NDR

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.CWHEP

/-! ### Finite relative CW complexes -/

/-! ### Subsets with the homotopy extension property are closed -/

/-! ### Strong deformation retractions -/

section Deformation

/-- A homotopy `P` from `f₀` to `f₁` whose restriction to `A` is contracted, through a family
`Φ` fixing the endpoints, to the constant homotopy at `f₀` can be replaced by a homotopy relative to
`A`, provided `A ⊂ X` has the homotopy extension property. -/
theorem nonempty_homotopyRel_of_contraction {X : Type u} [TopologicalSpace X] {Y : Type w}
    [TopologicalSpace Y] {A : Set X} (hA : HasHEP.{w} (incl A)) {f₀ f₁ : C(X, Y)}
    (P : f₀.Homotopy f₁) (Φ : C((I × I) × A, Y)) (hΦ0 : ∀ t (a : A), Φ ((0, t), a) = P (t, a))
    (hΦb : ∀ s (a : A), Φ ((s, 0), a) = f₀ a) (hΦt : ∀ s (a : A), Φ ((s, 1), a) = f₀ a)
    (hΦ1 : ∀ t (a : A), Φ ((1, t), a) = f₀ a) : Nonempty (f₀.HomotopyRel f₁ A) := by
  let g : C(X, C(I, Y)) := ContinuousMap.curry ⟨fun p : X × I => P (p.2, p.1), by fun_prop⟩
  let H : C(A × I, C(I, Y)) :=
    ContinuousMap.curry ⟨fun p : (A × I) × I => Φ ((p.1.2, p.2), p.1.1), by fun_prop⟩
  obtain ⟨G, hG0, hGA⟩ := hA (C(I, Y)) g H fun a => by
    ext t
    exact hΦ0 t a
  have hGa : ∀ (a : A) s t, G ((a : X), s) t = Φ ((s, t), a) := fun a s t => by
    rw [show (a : X) = incl A a from rfl, hGA a s]
    rfl
  have hG0' : ∀ x t, G (x, 0) t = P (t, x) := fun x t => by rw [hG0]; rfl
  let e₀ : C(X, Y) := ⟨fun x => G (x, 1) 0, by fun_prop⟩
  let e₁ : C(X, Y) := ⟨fun x => G (x, 1) 1, by fun_prop⟩
  have he₀ : ∀ x ∈ A, e₀ x = f₀ x := fun x hx => by
    change G (x, 1) 0 = f₀ x
    rw [hGa ⟨x, hx⟩, hΦ1]
  have hf : ∀ x ∈ A, f₁ x = f₀ x := fun x hx => by
    rw [← P.apply_one, ← hΦ0 1 ⟨x, hx⟩, hΦt]
  let H₁ : f₀.HomotopyRel e₀ A :=
    { toFun := fun p => G (p.2, p.1) 0
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp only [hG0', P.apply_zero]
      map_one_left := fun x => rfl
      prop' := fun s x hx => by
        change G (x, s) 0 = f₀ x
        rw [hGa ⟨x, hx⟩, hΦb] }
  let H₂ : e₀.HomotopyRel e₁ A :=
    { toFun := fun p => G (p.2, 1) p.1
      continuous_toFun := by fun_prop
      map_zero_left := fun x => rfl
      map_one_left := fun x => rfl
      prop' := fun t x hx => by
        change G (x, 1) t = e₀ x
        rw [he₀ x hx, hGa ⟨x, hx⟩, hΦ1] }
  let H₃ : f₁.HomotopyRel e₁ A :=
    { toFun := fun p => G (p.2, p.1) 1
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp only [hG0', P.apply_one]
      map_one_left := fun x => rfl
      prop' := fun s x hx => by
        change G (x, s) 1 = f₁ x
        rw [hf x hx, hGa ⟨x, hx⟩, hΦt] }
  exact ⟨H₁.trans (H₂.trans H₃.symm)⟩

/-- If `A ⊂ X` has the homotopy extension property and its inclusion has a homotopy inverse `c`,
then `A` is a strong deformation retract of `X`: there is a retraction `r : X → A` and a homotopy
from `1_X` to `i ∘ r` fixed on `A`. -/
theorem exists_strongDeformationRetract_of_hasHEP_of_homotopyEquiv {X : Type u}
    [TopologicalSpace X] {A : Set X} (hA : HasHEP.{u} (incl A)) (c : C(X, A))
    (hc₁ : ((incl A).comp c).Homotopic (ContinuousMap.id X))
    (hc₂ : (c.comp (incl A)).Homotopic (ContinuousMap.id A)) :
    ∃ r : C(X, A), r.comp (incl A) = ContinuousMap.id A ∧
      Nonempty ((ContinuousMap.id X).HomotopyRel ((incl A).comp r) A) := by
  -- Replace `c` by a retraction homotopic to it.
  let K := hc₂.some
  obtain ⟨G₁, hG₁0, hG₁A⟩ := hA A c ⟨fun p => K (p.2, p.1), by fun_prop⟩ fun a => K.apply_zero a
  let r : C(X, A) := ⟨fun x => G₁ (x, 1), by fun_prop⟩
  have hr : ∀ a : A, r a = a := fun a => by
    change G₁ (incl A a, 1) = a
    rw [hG₁A a 1]
    exact K.apply_one a
  let L : ((incl A).comp c).Homotopy ((incl A).comp r) :=
    { toFun := fun p => (G₁ (p.2, p.1) : X)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp only [hG₁0]; rfl
      map_one_left := fun x => rfl }
  let F : (ContinuousMap.id X).Homotopy ((incl A).comp r) := hc₁.some.symm.trans L
  have hF1 : ∀ a : A, F (1, a) = a := fun a => by
    rw [F.apply_one]
    exact congrArg Subtype.val (hr a)
  -- Deform the identity of `X` by extending the reversed restriction of `F` to `A`.
  obtain ⟨Ψ', hΨ'0, hΨ'A⟩ := hA X (ContinuousMap.id X)
    ⟨fun p => F (σ p.2, p.1), by fun_prop⟩ fun a => by
      change F (σ 0, a) = a
      rw [unitInterval.symm_zero, hF1]
  let g' : C(X, X) := ⟨fun x => Ψ' (x, 1), by fun_prop⟩
  have hΨa : ∀ (a : A) s, Ψ' ((a : X), s) = F (σ s, a) := fun a s => hΨ'A a s
  have hg' : ∀ a : A, g' a = a := fun a => by
    change Ψ' ((a : X), 1) = a
    rw [hΨa, unitInterval.symm_one, F.apply_zero]
    rfl
  let Ψ : (ContinuousMap.id X).Homotopy g' :=
    { toFun := fun p => Ψ' (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => hΨ'0 x
      map_one_left := fun x => rfl }
  let P : (ContinuousMap.id X).Homotopy ((incl A).comp (r.comp g')) :=
    Ψ.trans ((F.compContinuousMap g').cast (ContinuousMap.id_comp g') rfl)
  -- The restriction of `P` to `A` is `t ↦ F (|1 - 2t|, a)`, contracted by `F (max |1 - 2t| s, a)`.
  let v : I × I → I := fun q => ⟨max |1 - 2 * (q.2 : ℝ)| q.1, by
    constructor
    · exact le_max_of_le_right q.1.2.1
    · refine max_le ?_ q.1.2.2
      rw [abs_le]
      constructor <;> linarith [q.2.2.1, q.2.2.2]⟩
  have hv : Continuous v := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let Φ : C((I × I) × A, X) := ⟨fun p => F (v p.1, p.2), by fun_prop⟩
  have hFv : ∀ (a : A) q, v q = 1 → Φ (q, a) = a := fun a q h => by
    change F (v q, a) = a
    rw [h, hF1]
  refine ⟨r.comp g', ?_, nonempty_homotopyRel_of_contraction hA P Φ ?_ ?_ ?_ ?_⟩
  · ext a
    change ((r (g' a) : A) : X) = a
    rw [show g' a = ((⟨a, a.2⟩ : A) : X) from hg' a, hr]
  · intro t a
    change F (v (0, t), a) = P (t, a)
    rw [show P (t, (a : X)) = _ from ContinuousMap.Homotopy.trans_apply Ψ
      ((F.compContinuousMap g').cast (ContinuousMap.id_comp g') rfl) (t, (a : X))]
    split_ifs with ht
    · change F (v (0, t), a) = Ψ' ((a : X), _)
      rw [hΨa]
      congr 2
      apply Subtype.ext
      simp only [v, Set.Icc.coe_zero, coe_symm_eq]
      rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    · change F (v (0, t), a) = F (_, g' a)
      rw [hg' a]
      congr 2
      apply Subtype.ext
      simp only [v, Set.Icc.coe_zero]
      rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
  · intro s a
    refine hFv a _ (Subtype.ext ?_)
    simp only [v, Set.Icc.coe_zero, Set.Icc.coe_one]
    norm_num
    exact s.2.2
  · intro s a
    refine hFv a _ (Subtype.ext ?_)
    simp only [v, Set.Icc.coe_one]
    norm_num
    exact s.2.2
  · intro t a
    refine hFv a _ (Subtype.ext ?_)
    simp only [v, Set.Icc.coe_one]
    exact max_eq_right (by rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2])

end Deformation

end StableAdams.ArithmeticFractureSquare.CWHEP
