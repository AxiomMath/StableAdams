module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization and smash products

For pointed simplicial sets `X, Y`, realization gives a natural pointed homeomorphism
`|X ∧ Y| ≃ₜ |X| ∧ |Y|`, where the right side is the compactly generated smash: the quotient of the
kified product `k(|X| × |Y|)` collapsing the wedge. The homeomorphism is the quotient of the
finite-product comparison `|X × Y| ≃ₜ k(|X| × |Y|)`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-- The wedge relation on `k(A × B)`: both points lie in `A × {b₀} ∪ {a₀} × B`. -/
def topWedgeRel {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a₀ : A) (b₀ : B)
    (p q : KSpace (A × B)) : Prop :=
  ((show A × B from p).1 = a₀ ∨ (show A × B from p).2 = b₀) ∧
    ((show A × B from q).1 = a₀ ∨ (show A × B from q).2 = b₀)

/-- The compactly generated smash product `A ∧ B = k(A × B) / (A ∨ B)`. -/
def TopSmash {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a₀ : A) (b₀ : B) :
    Type u :=
  Quot (topWedgeRel a₀ b₀)

instance {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a₀ : A) (b₀ : B) :
    TopologicalSpace (TopSmash a₀ b₀) :=
  inferInstanceAs (TopologicalSpace (Quot (topWedgeRel a₀ b₀)))

/-- The class of a point of `k(A × B)` in the smash. -/
def TopSmash.mk {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B}
    (p : KSpace (A × B)) : TopSmash a₀ b₀ := Quot.mk _ p

lemma TopSmash.continuous_mk {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a₀ : A} {b₀ : B} : Continuous (TopSmash.mk (a₀ := a₀) (b₀ := b₀)) :=
  continuous_quot_mk

namespace PtSSet

open RealizationPiZero ProdSimplex

variable (X Y : PtSSet.{u})

/-- The basepoint `n`-simplex. -/
abbrev ptSimplex (n : ℕ) : (toSSet.obj X) _⦋n⦌ := (X.obj (op ⦋n⦌)).point

/-- Every degreewise basepoint realizes to the basepoint. -/
lemma simplex_point (n : ℕ) (z : stdSimplex ℝ (Fin (n + 1))) :
    simplex (ptSimplex X n) z = realBase X := by
  have : ptSimplex X n = (basepoint X).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) := rfl
  rw [this, ← simplex_naturality, realBase]
  congr 1
  exact Subsingleton.elim _ _

/-- The quotient `X × Y → X ∧ Y` of underlying simplicial sets. -/
def smashQuot : toSSet.obj X ⊗ toSSet.obj Y ⟶ toSSet.obj (smash X Y) where
  app K := TypeCat.ofHom fun p => PointedSmash.mk p.1 p.2

lemma yonedaEquiv_symm_point_app (K : SimplexCategoryᵒᵖ) (a : (Δ[0] : SSet.{u}).obj K) :
    (SSet.yonedaEquiv.symm (ptSimplex X 0)).app K a = ptSimplex X K.unop.len := by
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact (X.map f.op).map_point

/-- The forward map `k(|X| × |Y|) → |X ∧ Y|`. -/
noncomputable def smashFwd : KSpace (|toSSet.obj X| × |toSSet.obj Y|) → |toSSet.obj (smash X Y)| :=
  fun a => SSet.toTop.map (smashQuot X Y) ((cgwhProductHomeo _ _).symm a)

lemma continuous_smashFwd : Continuous (smashFwd X Y) :=
  (SSet.toTop.map _).hom.continuous.comp (cgwhProductHomeo _ _).symm.continuous

lemma smashFwd_wedge (a : KSpace (|toSSet.obj X| × |toSSet.obj Y|))
    (ha : (show _ × _ from a).1 = realBase X ∨ (show _ × _ from a).2 = realBase Y) :
    smashFwd X Y a = realBase (smash X Y) := by
  obtain ⟨a₁, a₂⟩ := a
  change a₁ = realBase X ∨ a₂ = realBase Y at ha
  rcases ha with h | h
  · obtain ⟨n, y, t, rfl⟩ := exists_simplex a₂
    change SSet.toTop.map (smashQuot X Y) ((coordEquiv _ _).symm (a₁, simplex y t)) = _
    rw [show a₁ = simplex (ptSimplex X 0) default from
      h.trans (simplex_point X 0 default).symm, coordEquiv_symm_simplex,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    apply toTop_map_const_eq_realBase
    rintro K ⟨b₁, b₂⟩
    change PointedSmash.mk ((SSet.yonedaEquiv.symm (ptSimplex X 0)).app K b₁) _ = _
    rw [yonedaEquiv_symm_point_app]
    exact PointedSmash.mk_point_left _
  · obtain ⟨n, x, t, rfl⟩ := exists_simplex a₁
    change SSet.toTop.map (smashQuot X Y) ((coordEquiv _ _).symm (simplex x t, a₂)) = _
    rw [show a₂ = simplex (ptSimplex Y 0) default from
      h.trans (simplex_point Y 0 default).symm, coordEquiv_symm_simplex,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    apply toTop_map_const_eq_realBase
    rintro K ⟨b₁, b₂⟩
    change PointedSmash.mk _ ((SSet.yonedaEquiv.symm (ptSimplex Y 0)).app K b₂) = _
    rw [yonedaEquiv_symm_point_app]
    exact PointedSmash.mk_point_right _

/-- The map `|X| ∧ |Y| → |X ∧ Y|`. -/
noncomputable def smashToReal : TopSmash (realBase X) (realBase Y) → |toSSet.obj (smash X Y)| :=
  Quot.lift (smashFwd X Y) fun a b ⟨ha, hb⟩ =>
    (smashFwd_wedge X Y a ha).trans (smashFwd_wedge X Y b hb).symm

lemma continuous_smashToReal : Continuous (smashToReal X Y) :=
  continuous_quot_lift _ (continuous_smashFwd X Y)

/-- The composite `|X × Y| → k(|X| × |Y|) → |X| ∧ |Y|`. -/
noncomputable def prodToTopSmash : C(|toSSet.obj X ⊗ toSSet.obj Y|,
    TopSmash (realBase X) (realBase Y)) :=
  ⟨fun z => TopSmash.mk (cgwhProductHomeo _ _ z),
    TopSmash.continuous_mk.comp (cgwhProductHomeo _ _).continuous⟩

/-- The target as a topological space. -/
noncomputable abbrev topSmashCat : TopCat.{u} := TopCat.of (TopSmash (realBase X) (realBase Y))

lemma adjunct_apply {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) {n : ℕ} (s : A _⦋n⦌)
    (z : stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquivSet _ _ (((sSetTopAdj.homEquiv _ _) f).app _ s) z = f (simplex s z) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- The descended simplicial map `X ∧ Y → Sing (|X| ∧ |Y|)`. -/
noncomputable def smashToSing : toSSet.obj (smash X Y) ⟶ TopCat.toSSet.obj (topSmashCat X Y) where
  app K := TypeCat.ofHom (Quot.lift
    (fun p => ((sSetTopAdj.homEquiv _ _) (TopCat.ofHom (prodToTopSmash X Y))).app K p) (by
      rintro p p' ⟨hp, hp'⟩
      obtain ⟨n⟩ := K
      induction n using SimplexCategory.rec with | _ n => ?_
      apply (TopCat.toSSetObjEquivSet _ _).injective
      ext z
      refine (adjunct_apply (TopCat.ofHom (prodToTopSmash X Y))
        (show (toSSet.obj X ⊗ toSSet.obj Y) _⦋n⦌ from p) z).trans (Eq.trans ?_
        (adjunct_apply (TopCat.ofHom (prodToTopSmash X Y))
          (show (toSSet.obj X ⊗ toSSet.obj Y) _⦋n⦌ from p') z).symm)
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨p₁', p₂'⟩ := p'
      change TopSmash.mk (cgwhProductHomeo _ _ (simplex
          (show (toSSet.obj X ⊗ toSSet.obj Y) _⦋n⦌ from (p₁, p₂)) z)) =
        TopSmash.mk (cgwhProductHomeo _ _ (simplex
          (show (toSSet.obj X ⊗ toSSet.obj Y) _⦋n⦌ from (p₁', p₂')) z))
      erw [cgwhProductHomeo_apply, cgwhProductHomeo_apply, ProdSimplex.coord_simplex,
        ProdSimplex.coord_simplex]
      apply Quot.sound
      refine ⟨?_, ?_⟩
      · rcases hp with h | h
        · left; change simplex (show (toSSet.obj X) _⦋n⦌ from p₁) z = _
          rw [show (show (toSSet.obj X) _⦋n⦌ from p₁) = ptSimplex X n from h]
          exact simplex_point X n z
        · right; change simplex (show (toSSet.obj Y) _⦋n⦌ from p₂) z = _
          rw [show (show (toSSet.obj Y) _⦋n⦌ from p₂) = ptSimplex Y n from h]
          exact simplex_point Y n z
      · rcases hp' with h | h
        · left; change simplex (show (toSSet.obj X) _⦋n⦌ from p₁') z = _
          rw [show (show (toSSet.obj X) _⦋n⦌ from p₁') = ptSimplex X n from h]
          exact simplex_point X n z
        · right; change simplex (show (toSSet.obj Y) _⦋n⦌ from p₂') z = _
          rw [show (show (toSSet.obj Y) _⦋n⦌ from p₂') = ptSimplex Y n from h]
          exact simplex_point Y n z))
  naturality K L θ := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    obtain ⟨p, rfl⟩ := Quot.exists_rep w
    have := NatTrans.naturality_apply ((sSetTopAdj.homEquiv _ _)
      (TopCat.ofHom (prodToTopSmash X Y))) θ p
    exact this

lemma smashQuot_comp_smashToSing :
    smashQuot X Y ≫ smashToSing X Y =
      (sSetTopAdj.homEquiv _ _) (TopCat.ofHom (prodToTopSmash X Y)) := rfl

/-- The map `|X ∧ Y| → |X| ∧ |Y|`. -/
noncomputable def realToSmash : |toSSet.obj (smash X Y)| ⟶ topSmashCat X Y :=
  ((sSetTopAdj.homEquiv _ _).symm (smashToSing X Y))

lemma realToSmash_smashQuot (z : |toSSet.obj X ⊗ toSSet.obj Y|) :
    realToSmash X Y (SSet.toTop.map (smashQuot X Y) z) = prodToTopSmash X Y z := by
  have := Adjunction.homEquiv_naturality_left_symm sSetTopAdj (smashQuot X Y) (smashToSing X Y)
  rw [smashQuot_comp_smashToSing, Equiv.symm_apply_apply] at this
  exact (ConcreteCategory.congr_hom this z).symm

lemma toTop_smashQuot_surjective : Function.Surjective (SSet.toTop.map (smashQuot X Y)) := by
  intro w
  obtain ⟨n, s, t, rfl⟩ := exists_simplex w
  obtain ⟨p, rfl⟩ := Quot.exists_rep s
  exact ⟨simplex (show (toSSet.obj X ⊗ toSSet.obj Y) _⦋n⦌ from p) t, simplex_naturality _ _ _⟩

/-- **Realization and smash**: `|X ∧ Y| ≃ₜ |X| ∧ |Y|`. -/
noncomputable def realizationSmashHomeo :
    |toSSet.obj (smash X Y)| ≃ₜ TopSmash (realBase X) (realBase Y) where
  toFun := realToSmash X Y
  invFun := smashToReal X Y
  left_inv w := by
    obtain ⟨z, rfl⟩ := toTop_smashQuot_surjective X Y w
    rw [realToSmash_smashQuot]
    change smashFwd X Y (cgwhProductHomeo _ _ z) = _
    unfold smashFwd
    rw [Homeomorph.symm_apply_apply]
  right_inv w := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep w
    change realToSmash X Y (SSet.toTop.map (smashQuot X Y) ((cgwhProductHomeo _ _).symm a)) = _
    rw [realToSmash_smashQuot]
    change TopSmash.mk (cgwhProductHomeo _ _ ((cgwhProductHomeo _ _).symm a)) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  continuous_toFun := (realToSmash X Y).hom.continuous
  continuous_invFun := continuous_smashToReal X Y

/-- The homeomorphism is the quotient of the product comparison. -/
lemma realizationSmashHomeo_smashQuot (z : |toSSet.obj X ⊗ toSSet.obj Y|) :
    realizationSmashHomeo X Y (SSet.toTop.map (smashQuot X Y) z) =
      TopSmash.mk (cgwhProductHomeo _ _ z) :=
  realToSmash_smashQuot X Y z

end PtSSet

end StableAdams.GammaSpaceHomotopyTheory
