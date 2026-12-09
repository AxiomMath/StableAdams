module

public import StableAdams.AlgebraicTopology.FractureSquare.AbelianGroup
public import StableAdams.Topology.Homotopy.HomotopyPullback.MayerVietoris
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of an arithmetic homotopy pullback, for an arbitrary cospan

For a strictly commuting square `r ∘ a = l ∘ κ` (`a : X → Y`, `κ : X → C`, `r : Y → B`,
`l : C → B`) and the canonical map `θ = hoLift r l a κ : X → Y ×^h_B C`, suppose that in degree
`n = k + 2`, with `A = π_n(X, x₀)`, there are identifications `u : A ⊗ ℚ ≅ π_n Y`,
`v : A ⊗ ℤ_p ≅ π_n C`, `W : (A ⊗ ℤ_p) ⊗ ℚ ≅ π_n B` with `u(a ⊗ 1) = a_* a`, `v(a ⊗ 1) = κ_* a`,
`r_* ∘ u = W ∘ α` and `l_* ∘ v = W ∘ β` (`MVHyp`). Then:

* `mvHo_surj`: `π_n Y × π_n C → π_n B` is onto;
* **`mv_pi`**: with `MVHyp` in degrees `n` and `n + 1`, `π_n(Y ×^h_B C, θ x₀) ≅ A ⊗ ℤ_(p)`,
  `a ⊗ 1 ↦ θ_* a`;
* `mv_simplyConnected`: the homotopy pullback is simply connected.

This is the algebra of `ArithmeticFracture.core_pi` with the rational and `p`-adic models left
abstract.
-/

open TensorProduct
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.PathModels
open scoped Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

variable (p : ℕ) [hp : Fact p.Prime]

/-- `(A ⊗ ℤ_p) ⊗ ℚ`, the codomain of `alpha` and `beta`. -/
abbrev TQ (A : Type*) [AddCommGroup A] : Type _ := (A ⊗[ℤ] ℤ_[p]) ⊗[ℤ] ℚ

section MV

variable {X Y B C : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [TopologicalSpace C] (r : C(Y, B)) (l : C(C, B)) (a : C(X, Y)) (κ : C(X, C))
  (sq : r.comp a = l.comp κ) (x₀ : X)

/-- The base point equation `r (a x₀) = l (κ x₀)`. -/
abbrev mvBase : r (a x₀) = l (κ x₀) := DFunLike.congr_fun sq x₀

/-- The canonical map to the homotopy pullback. -/
def mvTheta : C(X, hoPullback r l) := hoLift r l a κ sq

/-- **The degree-`k + 2` arithmetic identifications** of the cospan at `x₀`. -/
def MVHyp (k : ℕ) : Prop :=
  ∃ (u : Additive (π_ (k + 2) X x₀) ⊗[ℤ] ℚ ≃+ Additive (π_ (k + 2) Y (a x₀)))
    (v : Additive (π_ (k + 2) X x₀) ⊗[ℤ] ℤ_[p] ≃+ Additive (π_ (k + 2) C (κ x₀)))
    (W : TQ p (Additive (π_ (k + 2) X x₀)) ≃+
      Additive (π_ (k + 2) B (l (κ x₀)))),
    (∀ t, u (t ⊗ₜ 1) = Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl (Additive.toMul t))) ∧
    (∀ t, v (t ⊗ₜ 1) = Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map κ rfl (Additive.toMul t))) ∧
    (∀ x, Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r (mvBase r l a κ sq x₀)
      (Additive.toMul (u x))) = W (alpha p _ x)) ∧
    (∀ y, Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl (Additive.toMul (v y))) = W (beta p _ y))

/-- **Surjectivity** of `π_n Y × π_n C → π_n B`. -/
theorem mvHo_surj {k : ℕ} (H : MVHyp p r l a κ sq x₀ k)
    (w : HomotopyGroup (Fin (k + 2)) B (l (κ x₀))) :
    ∃ (y : HomotopyGroup (Fin (k + 2)) Y (a x₀)) (c : HomotopyGroup (Fin (k + 2)) C (κ x₀)),
      w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r (mvBase r l a κ sq x₀) y *
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl c := by
  obtain ⟨u, v, W, -, -, T1, T2⟩ := H
  obtain ⟨x, y, hxy⟩ := fracture_surjective p _ (W.symm (Additive.ofMul w))
  refine ⟨Additive.toMul (u x), Additive.toMul (v y), ?_⟩
  have h : Additive.ofMul w = Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r (mvBase r l a κ sq x₀)
      (Additive.toMul (u x))) + Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl
        (Additive.toMul (v y))) := by
    rw [T1, T2]
    exact ((map_add W _ _).symm.trans ((congrArg W hxy).trans (W.apply_symm_apply _))).symm
  exact congrArg Additive.toMul h

/-- **`π_n` of the homotopy pullback** (`n = k + 2`): `A ⊗ ℤ_(p) ≅ π_n(Y ×^h_B C)`, `a ⊗ 1 ↦ θ_* a`. -/
theorem mv_pi {k : ℕ} (H : MVHyp p r l a κ sq x₀ k) (H' : MVHyp p r l a κ sq x₀ (k + 1)) :
    ∃ ψ : Additive (π_ (k + 2) X x₀) ⊗[ℤ] PLocal.R p ≃+
        Additive (HomotopyGroup (Fin (k + 2)) (hoPullback r l) (mvTheta r l a κ sq x₀)),
      ∀ t, ψ (t ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mvTheta r l a κ sq) rfl (Additive.toMul t)) := by
  obtain ⟨u, v, W, hu, hv, T1, T2⟩ := H
  set h₀ := mvBase r l a κ sq x₀
  set z₀ := mvTheta r l a κ sq x₀
  let mY := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (hoY r l) (rfl : hoY r l z₀ = a x₀)
  let mC := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (hoFst r l) (rfl : hoFst r l z₀ = κ x₀)
  let J : Additive (HomotopyGroup (Fin (k + 2)) (hoPullback r l) z₀) →+
      (Additive (π_ (k + 2) X x₀) ⊗[ℤ] ℚ) × (Additive (π_ (k + 2) X x₀) ⊗[ℤ] ℤ_[p]) :=
    AddMonoidHom.prod (u.symm.toAddMonoidHom.comp (MonoidHom.toAdditive mY))
      (v.symm.toAddMonoidHom.comp (MonoidHom.toAdditive mC))
  have hJ : ∀ z, J z = (u.symm (Additive.ofMul (mY (Additive.toMul z))),
      v.symm (Additive.ofMul (mC (Additive.toMul z)))) := fun z => rfl
  have hJinj : Function.Injective J := by
    refine (injective_iff_map_eq_zero J).2 fun z hz => ?_
    rw [hJ, Prod.mk_eq_zero, AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff] at hz
    have h1 : mY (Additive.toMul z) = 1 := hz.1
    have h2 : mC (Additive.toMul z) = 1 := hz.2
    have := ho_injective r l h₀ (k + 1) (mvHo_surj p r l a κ sq x₀ H') (Additive.toMul z) h1 h2
    exact Additive.toMul.injective this
  have hrange : ∀ x y, (∃ z, J z = (x, y)) ↔ alpha p _ x = beta p _ y := by
    intro x y
    constructor
    · rintro ⟨z, hz⟩
      rw [hJ, Prod.mk.injEq] at hz
      have hx : u x = Additive.ofMul (mY (Additive.toMul z)) :=
        ((AddEquiv.symm_apply_eq u).1 hz.1).symm
      have hy : v y = Additive.ofMul (mC (Additive.toMul z)) :=
        ((AddEquiv.symm_apply_eq v).1 hz.2).symm
      have hsq := ho_square r l h₀ (k + 2) (Additive.toMul z)
      apply W.injective
      rw [← T1, ← T2, hx, hy]
      exact congrArg Additive.ofMul hsq
    · intro h
      have heq : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₀ (Additive.toMul (u x)) =
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl (Additive.toMul (v y)) := by
        apply Additive.ofMul.injective
        rw [T1, T2, h]
      obtain ⟨z, hz1, hz2⟩ := ho_pullback r l h₀ (k + 1) _ _ heq
      refine ⟨Additive.ofMul z, ?_⟩
      rw [hJ]
      refine Prod.ext ?_ ?_
      · exact (AddEquiv.symm_apply_eq u).2 (congrArg Additive.ofMul hz1)
      · exact (AddEquiv.symm_apply_eq v).2 (congrArg Additive.ofMul hz2)
  have hR : J.range = (fracMap p (Additive (π_ (k + 2) X x₀))).toAddMonoidHom.range := by
    ext ⟨x, y⟩
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range, hrange, ← fracture_range]
    rfl
  have hFinj : Function.Injective (fracMap p (Additive (π_ (k + 2) X x₀))).toAddMonoidHom :=
    fracture_injective p _
  let ψ := (AddMonoidHom.ofInjective hFinj).trans
    ((AddEquiv.addSubgroupCongr hR.symm).trans (AddMonoidHom.ofInjective hJinj).symm)
  have hψ : ∀ w, J (ψ w) = fracMap p _ w := fun w =>
    congrArg Subtype.val ((AddMonoidHom.ofInjective hJinj).apply_symm_apply
      (AddEquiv.addSubgroupCongr hR.symm (AddMonoidHom.ofInjective hFinj w)))
  refine ⟨ψ, fun t => hJinj ?_⟩
  rw [hψ, fracMap_apply, hJ]
  refine Prod.ext ?_ ?_
  · have c1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mvTheta r l a κ sq) rfl (Additive.toMul t)) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl (Additive.toMul t) :=
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (hoY_hoLift _ _ _ _ _) _ _ _)
    change t ⊗ₜ toRat p 1 = u.symm (Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) rfl
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mvTheta r l a κ sq) rfl (Additive.toMul t))))
    rw [map_one, AddEquiv.eq_symm_apply, hu]
    exact congrArg Additive.ofMul c1.symm
  · have c1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r l) rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mvTheta r l a κ sq) rfl (Additive.toMul t)) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map κ rfl (Additive.toMul t) :=
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (hoFst_hoLift _ _ _ _ _) _ _ _)
    change t ⊗ₜ toZp p 1 = v.symm (Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r l) rfl
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mvTheta r l a κ sq) rfl (Additive.toMul t))))
    rw [map_one, AddEquiv.eq_symm_apply, hv]
    exact congrArg Additive.ofMul c1.symm

/-- **The homotopy pullback is simply connected.** -/
theorem mv_simplyConnected [PathConnectedSpace Y] [PathConnectedSpace B] [PathConnectedSpace C]
    (hY1 : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y))
    (hB1 : ∀ b : B, Subsingleton (HomotopyGroup (Fin 1) B b))
    (hC1 : ∀ c : C, Subsingleton (HomotopyGroup (Fin 1) C c)) (H : MVHyp p r l a κ sq x₀ 0) :
    SimplyConnectedSpace (hoPullback r l) :=
  ho_simplyConnected r l (mvBase r l a κ sq x₀) hY1 hB1 hC1 (mvHo_surj p r l a κ sq x₀ H)

end MV

end StableAdams.ArithmeticFractureSquare.ModP
