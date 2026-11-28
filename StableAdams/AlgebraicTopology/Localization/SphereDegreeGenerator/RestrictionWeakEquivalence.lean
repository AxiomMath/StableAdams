module

public import StableAdams.Topology.MappingSpace.PrecompositionHomotopy
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.WellPointed
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.Homotopy.MappingPathSpace.ContractedSerrePullback
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison

@[expose] public section

/-!
# The weak-equivalence test for `i_{s,n}^*` is multiplication by `s`

Retraction of
the cylinder identifies the weak-equivalence test of `i_{s,n}^*` with precomposition by `d_{s,n}`, and in loop
coordinates that map multiplies components `π_n Z` and higher groups `π_{n+r} Z` by `s`, first at
the constant map and then at every component by translation.

* `projHomotopyEquiv`: the cylinder projection `p : B_{s,n} → S^n` (a pointed homotopy
  equivalence with inverse the top inclusion) induces a homotopy equivalence
  `p^* : Map_*(S^n, Z) → Map_*(B_{s,n}, Z)`;
* `isCubicalWeakEquivalence_i_iff_degreeMap`: `i^*` is a weak equivalence iff `d^*` is
  (`p ∘ i = d`);
* `isCubicalWeakEquivalence_degreeMap_iff_ptPre`: under `Map_*(S^n, Z) ≅ k C_*(S^n, Z)`, `d^*` is
  `Serre.ptPre (pinchFold n s)`;
* `bijective_zpow_of_isCubicalWeakEquivalence_ptPre`: if `d^*` is a weak equivalence then
  `x ↦ x ^ s` is bijective on `π_n(Z, z₀)`;
* `isCubicalWeakEquivalence_ptPre_of_bijective`: if `x ↦ x ^ s` is bijective on `π_m(Z, z₀)` for
  every `m ≥ n ≥ 2`, then `d^*` is a weak equivalence (all components, all degrees).
-/

open Topology Set unitInterval StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-- Bijectivity of `g ↦ g ^ s` transfers along group isomorphisms. -/
theorem bijective_zpow_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (s : ℤ)
    (h : Function.Bijective fun g : H => g ^ s) : Function.Bijective fun g : G => g ^ s := by
  have : (fun g : G => g ^ s) = e.symm ∘ (fun g : H => g ^ s) ∘ e := funext fun g => by
    simp [map_zpow]
  rw [this]
  exact e.symm.bijective.comp (h.comp e.bijective)

section Cylinder

variable (s : ℤ) (n : ℕ) [NeZero n] {Z : Type x} [TopologicalSpace Z] (z₀ : Z)

/-- The top inclusion `S^n → B_{s,n}`. -/
abbrev top : C(CubeSphere n, SphereDegree.B s n) :=
  cylTop (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n)
    (SphereDegree.isClosed_sphereBase n)

/-- The cylinder projection `p : B_{s,n} → S^n`. -/
abbrev proj : C(SphereDegree.B s n, CubeSphere n) :=
  cylProj (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n)
    (SphereDegree.isClosed_sphereBase n)

theorem top_base : top s n (sphereBase n) = SphereDegree.bBase s n :=
  cylTop_base _ _ _

theorem proj_base : proj s n (SphereDegree.bBase s n) = sphereBase n :=
  SphereDegree.degreeMap_base s n

/-- The cylinder deformation `1 ≃ top ∘ p`, relative to the basepoint. -/
def deformRel : ContinuousMap.HomotopyRel (ContinuousMap.id (SphereDegree.B s n))
    ((top s n).comp (proj s n)) {SphereDegree.bBase s n} where
  toHomotopy := cylDeformation _ _ _
  prop' t x hx := by
    rw [mem_singleton_iff] at hx
    subst hx
    exact cylPt_base _ _ _ t

/-- `p^* : Map_*(S^n, Z) → Map_*(B_{s,n}, Z)` is a homotopy equivalence, with inverse `top^*`. -/
def projHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (MapStar.{u} (sphereBase n) z₀)
      (MapStar.{u} (SphereDegree.bBase s n) z₀) where
  toFun := precompStar.{u} (proj s n) (proj_base s n) z₀
  invFun := precompStar.{u} (top s n) (top_base s n) z₀
  left_inv := by
    have : (precompStar.{u} (top s n) (top_base s n) z₀).comp
        (precompStar.{u} (proj s n) (proj_base s n) z₀) = ContinuousMap.id _ := by
      ext φ : 1
      exact mapStar_ext fun a => rfl
    rw [this]
  right_inv := by
    have : (precompStar.{u} (proj s n) (proj_base s n) z₀).comp
        (precompStar.{u} (top s n) (top_base s n) z₀) =
        precompStar.{u} ((top s n).comp (proj s n)) (by
          rw [ContinuousMap.comp_apply, proj_base, top_base]) z₀ := by
      ext φ : 1
      exact mapStar_ext fun a => rfl
    rw [this]
    have hid : precompStar.{u} (ContinuousMap.id (SphereDegree.B s n))
        (a₀ := SphereDegree.bBase s n) rfl z₀ = ContinuousMap.id _ := by
      ext φ : 1
      exact mapStar_ext fun a => rfl
    refine ContinuousMap.Homotopic.trans
      (precompStar_homotopic rfl _ (deformRel s n) z₀).symm ?_
    rw [hid]
    exact ContinuousMap.Homotopic.refl _

/-- `d^* = i^* ∘ p^*`, from `p ∘ i = d`. -/
theorem precompStar_i_comp_proj :
    (precompStar.{u} (SphereDegree.i s n) (SphereDegree.i_base s n) z₀).comp
        (precompStar.{u} (proj s n) (proj_base s n) z₀) =
      precompStar.{u} (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n) z₀ := by
  ext φ : 1
  exact mapStar_ext fun a => rfl

/-- **Retraction of the cylinder.** The weak-equivalence test for `i_{s,n}^*` is the one for
precomposition with the degree map. -/
theorem isCubicalWeakEquivalence_i_iff_degreeMap :
    IsCubicalWeakEquivalence
        (precompStar.{u} (SphereDegree.i s n) (SphereDegree.i_base s n) z₀) ↔
      IsCubicalWeakEquivalence
        (precompStar.{u} (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n) z₀) := by
  set e := projHomotopyEquiv.{u} s n z₀
  have he : IsCubicalWeakEquivalence e.toFun := isCubicalWeakEquivalence_of_homotopyEquiv e
  have he' : IsCubicalWeakEquivalence e.invFun :=
    isCubicalWeakEquivalence_of_homotopyEquiv e.symm
  constructor
  · intro h
    rw [← precompStar_i_comp_proj]
    exact h.comp he
  · intro h
    set ist := precompStar.{u} (SphereDegree.i s n) (SphereDegree.i_base s n) z₀
    have hcomp : IsCubicalWeakEquivalence ((ist.comp e.toFun).comp e.invFun) := by
      have : ist.comp e.toFun = precompStar.{u} (SphereDegree.degreeMap s n)
          (SphereDegree.degreeMap_base s n) z₀ := precompStar_i_comp_proj s n z₀
      rw [this]
      exact h.comp he'
    have hhom : ((ist.comp e.toFun).comp e.invFun).Homotopic ist := by
      rw [ContinuousMap.comp_assoc]
      have := (ContinuousMap.Homotopic.refl ist).comp e.right_inv
      simpa using this
    exact IsCubicalWeakEquivalence.of_homotopic hhom hcomp

/-- `d^*` on `Map_*(S^n, Z)` is `Serre.ptPre (pinchFold n s)` on `k C_*(S^n, Z)`. -/
theorem mapStarHomeomorph'_precompStar_degreeMap (φ : MapStar.{u} (sphereBase n) z₀) :
    mapStarHomeomorph'.{u} (sphereBase n) z₀
        (precompStar.{u} (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n) z₀ φ) =
      ptPre.{u} n z₀ (pinchFold n s) (mapStarHomeomorph'.{u} (sphereBase n) z₀ φ) := rfl

theorem isCubicalWeakEquivalence_degreeMap_iff_ptPre :
    IsCubicalWeakEquivalence
        (precompStar.{u} (SphereDegree.degreeMap s n) (SphereDegree.degreeMap_base s n) z₀) ↔
      IsCubicalWeakEquivalence (ptPre.{u} n z₀ (pinchFold n s)) := by
  set Ψ := mapStarHomeomorph'.{u} (sphereBase n) z₀
  constructor
  · intro h
    refine isCubicalWeakEquivalence_of_homeomorph_conj Ψ.symm Ψ.symm (fun a => ?_) h
    apply Ψ.injective
    rw [mapStarHomeomorph'_precompStar_degreeMap]
    exact (Ψ.apply_symm_apply _).trans (congrArg _ (Ψ.apply_symm_apply a).symm)
  · intro h
    exact isCubicalWeakEquivalence_of_homeomorph_conj Ψ Ψ
      (mapStarHomeomorph'_precompStar_degreeMap s n z₀) h

end Cylinder

/-! ### The pinch-fold multiplier -/

section Pinch

variable (s : ℤ) (n : ℕ) [NeZero n] {Z : Type x} [TopologicalSpace Z] (z₀ : Z)

/-- **Components.** If `d_{s,n}^*` is a weak equivalence, `x ↦ x ^ s` is bijective on
`π_n(Z, z₀)`. -/
theorem bijective_zpow_of_isCubicalWeakEquivalence_ptPre
    (h : IsCubicalWeakEquivalence (ptPre.{u} n z₀ (pinchFold n s))) :
    Function.Bijective fun g : HomotopyGroup (Fin n) Z z₀ => g ^ s := by
  set E := sphereComponentsEquiv.{u} n z₀
  constructor
  · intro x y hxy
    obtain ⟨c, rfl⟩ := E.surjective x
    obtain ⟨c', rfl⟩ := E.surjective y
    induction c using Quotient.inductionOn with | h e => ?_
    induction c' using Quotient.inductionOn with | h e' => ?_
    have h1 : E (ZerothHomotopy.mk (ptPre.{u} n z₀ (pinchFold n s) e)) =
        E (ZerothHomotopy.mk (ptPre.{u} n z₀ (pinchFold n s) e')) := by
      rw [sphereComponentsEquiv_pinchFold, sphereComponentsEquiv_pinchFold]
      exact hxy
    have h2 := Quotient.exact (E.injective h1)
    exact congrArg E (Quotient.sound (h.2.1 e e' h2))
  · intro y
    obtain ⟨c, rfl⟩ := E.surjective y
    induction c using Quotient.inductionOn with | h f => ?_
    obtain ⟨e, he⟩ := h.1 f
    refine ⟨E (ZerothHomotopy.mk e), ?_⟩
    change E (ZerothHomotopy.mk e) ^ s = E (ZerothHomotopy.mk f)
    rw [← sphereComponentsEquiv_pinchFold]
    exact congrArg E (Quotient.sound he)

/-- **All components and all degrees.** For `n ≥ 2`, if `x ↦ x ^ s` is bijective on `π_m(Z, z₀)`
for every `m ≥ n`, then precomposition with the degree-`s` pinch-fold is a cubical weak
equivalence of `Map_*(S^n, Z)`. -/
theorem isCubicalWeakEquivalence_ptPre_of_bijective (hn : 2 ≤ n)
    (h : ∀ (m : ℕ) [NeZero m], n ≤ m →
      Function.Bijective fun g : HomotopyGroup (Fin m) Z z₀ => g ^ s) :
    IsCubicalWeakEquivalence (ptPre.{u} n z₀ (pinchFold n s)) := by
  set E := sphereComponentsEquiv.{u} n z₀
  set P := ptPre.{u} n z₀ (pinchFold n s)
  have hs := h n le_rfl
  have h1 : ∀ b, ∃ e, Joined (P e) b := by
    intro b
    obtain ⟨x, hx⟩ := hs.2 (E (ZerothHomotopy.mk b))
    obtain ⟨c, rfl⟩ := E.surjective x
    induction c using Quotient.inductionOn with | h e => ?_
    refine ⟨e, Quotient.exact (E.injective ?_)⟩
    change E (ZerothHomotopy.mk (P e)) = E (ZerothHomotopy.mk b)
    rw [sphereComponentsEquiv_pinchFold]
    exact hx
  have h2 : ∀ e e', Joined (P e) (P e') → Joined e e' := by
    intro e e' hj
    have h3 : E (ZerothHomotopy.mk e) ^ s = E (ZerothHomotopy.mk e') ^ s := by
      rw [← sphereComponentsEquiv_pinchFold, ← sphereComponentsEquiv_pinchFold]
      exact congrArg E (Quotient.sound hj)
    exact Quotient.exact (E.injective (hs.1 h3))
  refine ⟨h1, h2, fun j e => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact bijective_map_zero_of h1 h2 e
  · have : NeZero j := ⟨hj.ne'⟩
    set α := sphereLoopEquiv n z₀ (WithGeneratedByTopology.equiv e)
    set ω := (joined_sphereTranslateAt_const.{u} n z₀ (coordOne n hn) e).somePath
    set Φ := componentMulEquiv (sphereTranslateAt.{u} n z₀ (coordOne n hn) α)
      (ptConst.{u} n z₀) ω j
    set Φ' := componentMulEquiv (sphereTranslateAt.{u} n z₀ (coordOne n hn) (pinchZ 0 s α))
      (ptConst.{u} n z₀) ((ω.map P.continuous).cast
        (ptPre_pinchFold_translate_base.{u} n z₀ hn s α).symm rfl) j
    have key : ∀ a, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map P rfl (Φ a) = Φ' (a ^ s) := fun a =>
      ptPre_pinchFold_component_homotopyGroup.{u} n z₀ hn j s α ω a
    have hpow : Function.Bijective fun g : HomotopyGroup (Fin j) (PtMap.{u} (sphereBase n) z₀)
        (ptConst.{u} n z₀) => g ^ s :=
      bijective_zpow_of_mulEquiv (sphereMapHomotopyGroupMulEquiv.{u} z₀ n j) s
        (@h (n + j) ⟨by omega⟩ (Nat.le_add_right n j))
    have heq : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) P (rfl : P e = P e) =
        Φ' ∘ (fun g => g ^ s) ∘ Φ.symm := by
      funext c
      obtain ⟨a, rfl⟩ := Φ.surjective c
      simp only [Function.comp_apply, MulEquiv.symm_apply_apply]
      exact key a
    rw [heq]
    exact Φ'.bijective.comp (hpow.comp Φ.symm.bijective)

end Pinch

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
