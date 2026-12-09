module

public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Compact-test products: associators, permutations, naturality, pointed compact-open comparison

Completes `compact-test-pointed-exponential`: the `k`-product associator and symmetry have their
set-theoretic formulas; the exponential and smash adjunctions are natural; for Hausdorff `A` the
pointed mapping object is the `k`-ification of the pointed compact-open mapping space.
-/

open Topology

universe u v w x y

namespace StableAdams.ArithmeticFractureSquare.CompactTest

variable {A : Type v} {B : Type w} {C : Type x} {Z : Type y}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace Z]

/-- A continuous map from a `k`-space into `Y` is continuous into `kY`. -/
theorem continuous_symm_comp {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W]
    {Y : Type*} [TopologicalSpace Y] {g : W → Y} (hg : Continuous g) :
    Continuous (WithGeneratedByTopology.equiv.symm ∘ g : W → kify.{u} Y) :=
  (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) g).mpr hg

/-- Continuity out of `kY` is tested on compact Hausdorff test maps. -/
theorem continuous_of_kify {Y : Type*} [TopologicalSpace Y] {g : kify.{u} Y → Z}
    (hg : ∀ (K : CompHaus.{u}) (φ : C(tests K, Y)), Continuous (g ∘ WithGeneratedByTopology.equiv.symm ∘ φ)) :
    Continuous g :=
  (WithGeneratedByTopology.continuous_from_iff g).mpr fun K φ => hg K φ

/-- The associator `(A ×ₖ B) ×ₖ C ≃ A ×ₖ (B ×ₖ C)`, `((a, b), c) ↦ (a, (b, c))`. -/
def kAssoc : kProd.{u} (kProd.{u} A B) C ≃ₜ kProd.{u} A (kProd.{u} B C) where
  toFun p := WithGeneratedByTopology.equiv.symm
    ((WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv p).1).1,
      WithGeneratedByTopology.equiv.symm
        ((WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv p).1).2,
          (WithGeneratedByTopology.equiv p).2))
  invFun p := WithGeneratedByTopology.equiv.symm
    (WithGeneratedByTopology.equiv.symm
      ((WithGeneratedByTopology.equiv p).1,
        (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv p).2).1),
      (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv p).2).2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_of_kify fun K φ => continuous_symm_comp ?_
    have h1 : Continuous fun k => WithGeneratedByTopology.equiv (φ k).1 :=
      WithGeneratedByTopology.continuous_equiv.comp (continuous_fst.comp φ.continuous)
    refine (continuous_fst.comp h1).prodMk (continuous_symm_comp
      ((continuous_snd.comp h1).prodMk (continuous_snd.comp φ.continuous)))
  continuous_invFun := by
    refine continuous_of_kify fun K φ => continuous_symm_comp ?_
    have h2 : Continuous fun k => WithGeneratedByTopology.equiv (φ k).2 :=
      WithGeneratedByTopology.continuous_equiv.comp (continuous_snd.comp φ.continuous)
    refine (continuous_symm_comp ((continuous_fst.comp φ.continuous).prodMk
      (continuous_fst.comp h2))).prodMk (continuous_snd.comp h2)

theorem kAssoc_apply (a : A) (b : B) (c : C) :
    kAssoc.{u} (WithGeneratedByTopology.equiv.symm (WithGeneratedByTopology.equiv.symm (a, b), c)) =
      WithGeneratedByTopology.equiv.symm (a, WithGeneratedByTopology.equiv.symm (b, c)) := rfl

/-- The symmetry `A ×ₖ B ≃ B ×ₖ A`, `(a, b) ↦ (b, a)`. -/
def kSwap : kProd.{u} A B ≃ₜ kProd.{u} B A :=
  kifyHomeomorph (Homeomorph.prodComm A B)

theorem kSwap_apply (a : A) (b : B) :
    kSwap.{u} (WithGeneratedByTopology.equiv.symm (a, b)) = WithGeneratedByTopology.equiv.symm (b, a) :=
  rfl

/-- `k`-products of maps. -/
def kProdMap {A' : Type*} {B' : Type*} [TopologicalSpace A'] [TopologicalSpace B'] (f : C(A, A'))
    (g : C(B, B')) : C(kProd.{u} A B, kProd.{u} A' B') :=
  kifyMap (f.prodMap g)

/-! ### Naturality of the exponential law -/

variable {T : Type*} [TopologicalSpace T] [IsGeneratedBy tests.{u} T]

theorem expEquiv_natural_target {Z' : Type*} [TopologicalSpace Z'] (g : C(Z, Z'))
    (f : C(kProd.{u} A T, Z)) (t : T) (a : A) :
    WithGeneratedByTopology.equiv (expEquiv (g.comp f) t) a =
      g (WithGeneratedByTopology.equiv (expEquiv f t) a) := rfl

theorem expEquiv_natural_parameter {T' : Type*} [TopologicalSpace T'] [IsGeneratedBy tests.{u} T']
    (h : C(T', T)) (f : C(kProd.{u} A T, Z)) :
    expEquiv (f.comp (kProdMap (ContinuousMap.id A) h)) = (expEquiv f).comp h := rfl

theorem expEquiv_natural_source {A' : Type*} [TopologicalSpace A'] (h : C(A', A))
    (f : C(kProd.{u} A T, Z)) (t : T) (a' : A') :
    WithGeneratedByTopology.equiv (expEquiv (f.comp (kProdMap h (ContinuousMap.id T))) t) a' =
      WithGeneratedByTopology.equiv (expEquiv f t) (h a') := rfl

/-! ### Pointed mapping spaces for Hausdorff `A` -/

/-- For a Hausdorff `k`-space `A`, `Map_*(A, Z)` is the `k`-ification of the pointed compact-open
mapping space. -/
def mapStarHomeomorph {A : Type u} [TopologicalSpace A] [IsGeneratedBy tests.{u} A] [T2Space A]
    (a₀ : A) (z₀ : Z) :
    MapStar.{u} a₀ z₀ ≃ₜ kify.{u} {f : C(A, Z) // f a₀ = z₀} :=
  kifyHomeomorph ((homHomeomorphCompactOpen (Z := Z)).subtype fun _ => Iff.rfl)

theorem mapStarHomeomorph_apply {A : Type u} [TopologicalSpace A] [IsGeneratedBy tests.{u} A]
    [T2Space A] (a₀ : A) (z₀ : Z) (f : MapStar.{u} a₀ z₀) (a : A) :
    ((WithGeneratedByTopology.equiv (mapStarHomeomorph a₀ z₀ f)).1 : C(A, Z)) a =
      (WithGeneratedByTopology.equiv f).1 a := rfl

/-! ### Naturality of the smash adjunction in the target -/

theorem smashPointedExpEquiv_natural {Z' : Type*} [TopologicalSpace Z'] (a₀ : A) (z₀ : Z)
    (g : C(Z, Z')) (F : {F : C(Smash.{u} (T := T) a₀, Z) // F (smashBase a₀) = z₀}) (t : T) (a : A) :
    (WithGeneratedByTopology.equiv
      (smashPointedExpEquiv a₀ (g z₀) ⟨g.comp F.1, by simp [F.2]⟩ t)).1 a =
      g ((WithGeneratedByTopology.equiv (smashPointedExpEquiv a₀ z₀ F t)).1 a) := rfl

/-! ### Naturality of the smash adjunction in the source and parameter -/

omit [IsGeneratedBy tests.{u} T] in
/-- The map `A ∧ T'₊ → A' ∧ T₊` induced by a pointed `h : A → A'` and `g : T' → T`. -/
def smashMap {A' : Type*} [TopologicalSpace A'] {T' : Type*} [TopologicalSpace T']
    (a₀ : A) (a₀' : A') (h : C(A, A')) (ha : h a₀ = a₀') (g : C(T', T)) :
    C(Smash.{u} (T := T') a₀, Smash.{u} (T := T) a₀') :=
  ⟨Quot.lift (fun p => Quot.mk _ (kProdMap h ⟨Sum.map g id, g.continuous.sumMap continuous_id⟩ p))
    (by
      rintro p q ⟨hp, hq⟩
      apply Quot.sound
      refine ⟨?_, ?_⟩
      · rcases hp with hp | hp
        · exact Or.inl (by simp [kProdMap, kifyMap, hp, ha])
        · exact Or.inr (by simp [kProdMap, kifyMap, hp])
      · rcases hq with hq | hq
        · exact Or.inl (by simp [kProdMap, kifyMap, hq, ha])
        · exact Or.inr (by simp [kProdMap, kifyMap, hq])),
    continuous_quot_lift _ (continuous_quot_mk.comp (kProdMap h _).continuous)⟩

omit [IsGeneratedBy tests.{u} T] in
theorem smashMap_base {A' : Type*} [TopologicalSpace A'] {T' : Type*} [TopologicalSpace T']
    (a₀ : A) (a₀' : A') (h : C(A, A')) (ha : h a₀ = a₀') (g : C(T', T)) :
    smashMap a₀ a₀' h ha g (smashBase a₀) = smashBase a₀' := by
  simp [smashMap, smashBase, kProdMap, kifyMap, ha]

/-- Naturality of `C_*(A ∧ T₊, Z) ≃ C(T, Map_*(A, Z))` in the pointed source and the parameter. -/
theorem smashPointedExpEquiv_natural_source {A' : Type*} [TopologicalSpace A'] {T' : Type*}
    [TopologicalSpace T'] [IsGeneratedBy tests.{u} T'] (a₀ : A) (a₀' : A') (h : C(A, A'))
    (ha : h a₀ = a₀') (g : C(T', T)) (z₀ : Z)
    (F : {F : C(Smash.{u} (T := T) a₀', Z) // F (smashBase a₀') = z₀}) (t : T') (a : A) :
    (WithGeneratedByTopology.equiv (smashPointedExpEquiv a₀ z₀
      ⟨F.1.comp (smashMap a₀ a₀' h ha g), by rw [ContinuousMap.comp_apply, smashMap_base, F.2]⟩
        t)).1 a =
      (WithGeneratedByTopology.equiv (smashPointedExpEquiv a₀' z₀ F (g t))).1 (h a) := rfl

end StableAdams.ArithmeticFractureSquare.CompactTest
