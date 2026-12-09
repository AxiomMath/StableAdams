module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightPinchPathObject
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.ProductCylinder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.MappingPathFibration
import StableAdams.AlgebraicTopology.Quasicategory.Functor.PathEvaluation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The section `s : Map^R → Z` is a weak equivalence

Bottom evaluation `b : Z → Map^R` has the section `s(r)(u) = H(r, u)`. The homotopies
`F_t(λ)(u) = H(λ(u), min(u, t))` and `G_t(λ)(u) = H(λ(min(u, t)), u)` stay in `Z` and connect the
identity and `s b` to the diagonal `λ ↦ (u ↦ H(λ(u), u))`; product-cylinder invariance makes `s b` weak,
`b` is a retract of `s b`, hence weak, and `s` is weak by two-out-of-three (`b s = 1`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace RPinch

universe u

open SSet MappingSpace FunComplex PW MapPathT StableAdams.GammaSpaceHomotopyTheory

variable {D : SSet.{u}} (x y : D _⦋0⦌)

/-- The vertices `0, 1` of `Δ[1]`. -/
abbrev c₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
abbrev c₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

lemma Hc_c0 {A : SSet.{u}} (f : A ⟶ CY y) : lift f (SSet.const c₀) ≫ Hc y = f := by
  rw [show lift f (SSet.const c₀) = f ≫ ι₀ from by apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀],
    Category.assoc, Hc_zero, Category.comp_id]

lemma Hc_c1 {A : SSet.{u}} (f : A ⟶ CY y) : lift f (SSet.const c₁) ≫ Hc y = SSet.const (vcone y) := by
  rw [show lift f (SSet.const c₁) = f ≫ ι₁ from by apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁],
    Category.assoc, Hc_one, SSet.comp_const]

lemma Hc_v' {A : SSet.{u}} (t : A ⟶ Δ[1]) : lift (SSet.const (vcone y)) t ≫ Hc y = SSet.const (vcone y) := by
  ext U a
  exact Hc_v y (t.app U a)

lemma min_val {U : SimplexCategoryᵒᵖ} (s t : (Δ[1] : SSet.{u}).obj U) (i) :
    (stdSimplex.objEquiv (ProdCyl.minΔ.app U (s, t))).toOrderHom i =
      min ((stdSimplex.objEquiv s).toOrderHom i) ((stdSimplex.objEquiv t).toOrderHom i) := rfl

lemma const_val {A : SSet.{u}} {U : SimplexCategoryᵒᵖ} (c : Fin 2) (a : A.obj U) (i) :
    (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm c) : A ⟶ (Δ[1] : SSet.{u})).app U a)).toOrderHom i = c :=
  rfl

lemma min_c0 {A : SSet.{u}} (t : A ⟶ Δ[1]) : lift t (SSet.const c₀) ≫ ProdCyl.minΔ = SSet.const c₀ := by
  ext U a
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change min ((stdSimplex.objEquiv (t.app U a)).toOrderHom i) (0 : Fin 2) = (0 : Fin 2)
  exact min_eq_right (Fin.zero_le _)

lemma min_c1 {A : SSet.{u}} (t : A ⟶ Δ[1]) : lift t (SSet.const c₁) ≫ ProdCyl.minΔ = t := by
  ext U a
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change min ((stdSimplex.objEquiv (t.app U a)).toOrderHom i) (1 : Fin 2) = (stdSimplex.objEquiv (t.app U a)).toOrderHom i
  exact min_eq_left (Fin.le_last _)

lemma uncurry_evM {A E : SSet.{u}} (g : A ⟶ pathObj E) : lift (snd _ _ ≫ g) (fst _ _) ≫ evM E = uncurryM g := by
  have := evM_curryM (uncurryM g) (snd (Δ[1] : SSet.{u}) A) (fst _ _)
  rw [curry_uncurry] at this
  rw [this, show lift (fst (Δ[1] : SSet.{u}) A) (snd _ _) = 𝟙 _ from by
    apply CartesianMonoidalCategory.hom_ext <;> simp, Category.id_comp]

/-- The inclusion `Z → C_y^{Δ[1]}`. -/
abbrev Zι : (Zs x y : SSet.{u}) ⟶ pathObj (CY y) := (Zs x y).ι

lemma Zs_one : Zι x y ≫ eval (CY y) 1 = SSet.const (vcone y) := by
  ext U l
  exact l.2.1

lemma Zs_zero : Zι x y ≫ eval (CY y) 0 ≫ py y = SSet.const x := by
  ext U l
  exact l.2.2

/-- Paths into `Z` from curried families. -/
def liftZ {A : SSet.{u}} (G : (Δ[1] : SSet.{u}) ⊗ A ⟶ CY y) (h1 : curryM G ≫ eval (CY y) 1 = SSet.const (vcone y))
    (h0 : curryM G ≫ eval (CY y) 0 ≫ py y = SSet.const x) : A ⟶ (Zs x y : SSet.{u}) :=
  Subcomplex.lift (curryM G) (by
    rintro U _ ⟨a, rfl⟩
    exact ⟨congrArg (fun F => F.app U a) h1, congrArg (fun F => F.app U a) h0⟩)

lemma liftZ_ι {A : SSet.{u}} (G : (Δ[1] : SSet.{u}) ⊗ A ⟶ CY y) (h1) (h0) :
    liftZ x y G h1 h0 ≫ Zι x y = curryM G := rfl

lemma curry_eval' {A E : SSet.{u}} (G : (Δ[1] : SSet.{u}) ⊗ A ⟶ E) (e : Fin 2) :
    curryM G ≫ eval E e = lift (SSet.const (stdSimplex.obj₀Equiv.symm e)) (𝟙 A) ≫ G := curry_eval G e

/-! ### The section, the evaluation and the homotopies -/

/-- The inclusion `Map^R(x, y) → C_y`. -/
def rIncl : RMap x y ⟶ CY y where
  app U := ↾fun σ => ⟨σ.1, σ.2.2⟩
  naturality _ _ _ := rfl

lemma rIncl_py : rIncl x y ≫ py y = SSet.const x := by
  ext U σ
  exact σ.2.1

instance : Mono (rIncl x y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro a b h
  exact Subtype.ext (congrArg (fun z : (CY y).obj U => z.1) h)

/-- `S(u, r) = H(r, u)`. -/
noncomputable def Sfam : (Δ[1] : SSet.{u}) ⊗ RMap x y ⟶ CY y := (β_ _ _).hom ≫ (rIncl x y ▷ _) ≫ Hc y

lemma lift_braid {A B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C) : lift f g ≫ (β_ B C).hom = lift g f := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

lemma lift_whisker {A B B' C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C) (h : B ⟶ B') :
    lift f g ≫ (h ▷ C) = lift (f ≫ h) g := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

lemma Sfam_eval (t : (RMap x y : SSet.{u}) ⟶ Δ[1]) :
    lift t (𝟙 _) ≫ Sfam x y = lift (rIncl x y) t ≫ Hc y := by
  unfold Sfam
  rw [← Category.assoc, lift_braid, ← Category.assoc, lift_whisker, Category.id_comp]

/-- **The section `s : Map^R(x, y) → Z`**, `s(r)(u) = H(r, u)`. -/
noncomputable def sMap : RMap x y ⟶ (Zs x y : SSet.{u}) :=
  liftZ x y (Sfam x y)
    (by rw [curry_eval', Sfam_eval x y, Hc_c1])
    (by rw [← Category.assoc, curry_eval', Sfam_eval x y, Hc_c0, rIncl_py])

/-- **Bottom evaluation `b : Z → Map^R(x, y)`.** -/
def bMap : (Zs x y : SSet.{u}) ⟶ RMap x y where
  app U := ↾fun l => ⟨((eval (CY y) 0).app U l.1).1, l.2.2, ((eval (CY y) 0).app U l.1).2⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun l => by
    refine Subtype.ext ?_
    exact congrArg (fun z : (CY y).obj V => z.1) (NatTrans.naturality_apply (eval (CY y) 0) θ l.1)

lemma bMap_rIncl : bMap x y ≫ rIncl x y = Zι x y ≫ eval (CY y) 0 := by
  ext U l
  rfl

lemma sMap_bMap : sMap x y ≫ bMap x y = 𝟙 _ := by
  rw [← cancel_mono (rIncl x y), Category.assoc, bMap_rIncl, ← Category.assoc]
  change curryM (Sfam x y) ≫ eval (CY y) 0 = _
  rw [curry_eval', Sfam_eval x y, Hc_c0, Category.id_comp]

/-! ### The homotopies -/

variable {A : SSet.{u}}

/-- Evaluation of a family of paths in `Z`: `(a ↦ g(a)(t(a)))`. -/
noncomputable abbrev ev (g : A ⟶ (Zs x y : SSet.{u})) (t : A ⟶ Δ[1]) : A ⟶ CY y := lift (g ≫ Zι x y) t ≫ evM (CY y)

/-- A path family given by a map `Δ[1] × A → C_y` with the endpoint conditions as maps. -/
noncomputable def famZ (G : (Δ[1] : SSet.{u}) ⊗ A ⟶ CY y)
    (h1 : lift (SSet.const c₁) (𝟙 A) ≫ G = SSet.const (vcone y))
    (h0 : lift (SSet.const c₀) (𝟙 A) ≫ G ≫ py y = SSet.const x) : A ⟶ (Zs x y : SSet.{u}) :=
  liftZ x y G (by rw [curry_eval']; exact h1) (by rw [← Category.assoc, curry_eval', Category.assoc]; exact h0)

lemma famZ_ι (G : (Δ[1] : SSet.{u}) ⊗ A ⟶ CY y) (h1) (h0) : famZ x y G h1 h0 ≫ Zι x y = curryM G := rfl

/-- `F'(u, (λ, t)) = H(λ(u), min(u, t))`. -/
noncomputable def Fp : (Δ[1] : SSet.{u}) ⊗ ((Zs x y : SSet.{u}) ⊗ Δ[1]) ⟶ CY y :=
  lift (ev x y (snd _ _ ≫ fst _ _) (fst _ _)) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ ProdCyl.minΔ) ≫ Hc y

/-- `G'(u, (λ, t)) = H(λ(min(u, t)), u)`. -/
noncomputable def Gp : (Δ[1] : SSet.{u}) ⊗ ((Zs x y : SSet.{u}) ⊗ Δ[1]) ⟶ CY y :=
  lift (ev x y (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ ProdCyl.minΔ)) (fst _ _) ≫ Hc y

/-- `Δ'(u, λ) = H(λ(u), u)`. -/
noncomputable def Dp : (Δ[1] : SSet.{u}) ⊗ (Zs x y : SSet.{u}) ⟶ CY y :=
  lift (ev x y (snd _ _) (fst _ _)) (fst _ _) ≫ Hc y

lemma min_c0' {A' : SSet.{u}} (t : A' ⟶ Δ[1]) : lift (SSet.const c₀) t ≫ ProdCyl.minΔ = SSet.const c₀ := by
  ext U a
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change min (0 : Fin 2) ((stdSimplex.objEquiv (t.app U a)).toOrderHom i) = (0 : Fin 2)
  exact min_eq_left (Fin.zero_le _)

lemma Fp_one : lift (SSet.const c₁) (𝟙 _) ≫ Fp x y = SSet.const (vcone y) := by
  simp only [Fp, ev, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, Category.assoc,
    Category.id_comp]
  rw [evM_const, Category.assoc, Zs_one, SSet.comp_const, Hc_v']

lemma Fp_zero : lift (SSet.const c₀) (𝟙 _) ≫ Fp x y ≫ py y = SSet.const x := by
  simp only [Fp, ev, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, Category.assoc,
    Category.id_comp]
  rw [evM_const, min_c0', ← Category.assoc (lift _ _) (Hc y), Hc_c0]
  simp only [Category.assoc]
  rw [Zs_zero, SSet.comp_const]

lemma Gp_one : lift (SSet.const c₁) (𝟙 _) ≫ Gp x y = SSet.const (vcone y) := by
  rw [Gp, ← Category.assoc, comp_lift, lift_fst, Hc_c1]

lemma Gp_zero : lift (SSet.const c₀) (𝟙 _) ≫ Gp x y ≫ py y = SSet.const x := by
  simp only [Gp, ev, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, Category.assoc,
    Category.id_comp]
  rw [min_c0', evM_const, ← Category.assoc (lift _ _) (Hc y), Hc_c0]
  simp only [Category.assoc]
  rw [Zs_zero, SSet.comp_const]

lemma Dp_one : lift (SSet.const c₁) (𝟙 _) ≫ Dp x y = SSet.const (vcone y) := by
  rw [Dp, ← Category.assoc, comp_lift, lift_fst, Hc_c1]

lemma Dp_zero : lift (SSet.const c₀) (𝟙 _) ≫ Dp x y ≫ py y = SSet.const x := by
  simp only [Dp, ev, comp_lift_assoc, lift_fst, lift_fst_assoc, lift_snd_assoc, Category.assoc,
    Category.id_comp]
  rw [evM_const, ← Category.assoc (lift _ _) (Hc y), Hc_c0, Category.assoc, Zs_zero]

/-- The homotopy `F : Z × Δ[1] → Z`. -/
noncomputable def Fmap : (Zs x y : SSet.{u}) ⊗ Δ[1] ⟶ (Zs x y : SSet.{u}) := famZ x y (Fp x y) (Fp_one x y) (Fp_zero x y)

/-- The homotopy `G : Z × Δ[1] → Z`. -/
noncomputable def Gmap : (Zs x y : SSet.{u}) ⊗ Δ[1] ⟶ (Zs x y : SSet.{u}) := famZ x y (Gp x y) (Gp_one x y) (Gp_zero x y)

/-- The diagonal `Z → Z`. -/
noncomputable def Dmap : (Zs x y : SSet.{u}) ⟶ (Zs x y : SSet.{u}) := famZ x y (Dp x y) (Dp_one x y) (Dp_zero x y)

lemma curry_eq_of {A' : SSet.{u}} {g g' : A' ⟶ (Zs x y : SSet.{u})} (h : uncurryM (g ≫ Zι x y) = uncurryM (g' ≫ Zι x y)) :
    g = g' := by
  rw [← cancel_mono (Zι x y), ← curry_uncurry (g ≫ Zι x y), h, curry_uncurry]

lemma uncurry_famZ {A' A'' : SSet.{u}} (k : A' ⟶ A'') (G : (Δ[1] : SSet.{u}) ⊗ A'' ⟶ CY y) (h1) (h0) :
    uncurryM ((k ≫ famZ x y G h1 h0) ≫ Zι x y) = ((Δ[1] : SSet.{u}) ◁ k) ≫ G := by
  rw [Category.assoc, famZ_ι, curryM_comp, uncurry_curry]

lemma uncurry_Zι : uncurryM (𝟙 (Zs x y : SSet.{u}) ≫ Zι x y) = ev x y (snd _ _) (fst _ _) := by
  rw [Category.id_comp, ev, uncurry_evM]

lemma Sfam_whisk : ((Δ[1] : SSet.{u}) ◁ bMap x y) ≫ Sfam x y = lift (snd _ _ ≫ Zι x y ≫ eval (CY y) 0) (fst _ _) ≫ Hc y := by
  rw [Sfam, ← Category.assoc, ← Category.assoc]
  congr 1

/-- `F₀ = 1`. -/
lemma Fmap_zero : ι₀ ≫ Fmap x y = 𝟙 _ := by
  apply curry_eq_of
  rw [Fmap, uncurry_famZ, uncurry_Zι]
  simp only [Fp, Gp, Dp, ev, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc, ι₀_snd_assoc, ι₁_snd_assoc, ι₀_snd, ι₁_snd, ι₀_fst, ι₁_fst, ι₀_fst_assoc, ι₁_fst_assoc, Category.assoc, Category.id_comp, Category.comp_id, MonoidalCategory.whiskerLeft_id, SSet.comp_const]
  rw [min_c0, Hc_c0]

/-- `F₁ = Δ`. -/
lemma Fmap_one : ι₁ ≫ Fmap x y = Dmap x y := by
  apply curry_eq_of
  rw [Fmap, Dmap, uncurry_famZ, ← Category.id_comp (famZ x y (Dp x y) _ _), uncurry_famZ]
  simp only [Fp, Gp, Dp, ev, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc, ι₀_snd_assoc, ι₁_snd_assoc, ι₀_snd, ι₁_snd, ι₀_fst, ι₁_fst, ι₀_fst_assoc, ι₁_fst_assoc, Category.assoc, Category.id_comp, Category.comp_id, MonoidalCategory.whiskerLeft_id, SSet.comp_const]
  rw [min_c1]

/-- `G₁ = Δ`. -/
lemma Gmap_one : ι₁ ≫ Gmap x y = Dmap x y := by
  apply curry_eq_of
  rw [Gmap, Dmap, uncurry_famZ, ← Category.id_comp (famZ x y (Dp x y) _ _), uncurry_famZ]
  simp only [Fp, Gp, Dp, ev, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc, ι₀_snd_assoc, ι₁_snd_assoc, ι₀_snd, ι₁_snd, ι₀_fst, ι₁_fst, ι₀_fst_assoc, ι₁_fst_assoc, Category.assoc, Category.id_comp, Category.comp_id, MonoidalCategory.whiskerLeft_id, SSet.comp_const]
  rw [min_c1]

/-- `G₀ = s b`. -/
lemma Gmap_zero : ι₀ ≫ Gmap x y = bMap x y ≫ sMap x y := by
  apply curry_eq_of
  rw [Gmap, uncurry_famZ, sMap, Category.assoc, liftZ_ι, curryM_comp, uncurry_curry, Sfam_whisk]
  simp only [Fp, Gp, Dp, ev, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc, ι₀_snd_assoc, ι₁_snd_assoc, ι₀_snd, ι₁_snd, ι₀_fst, ι₁_fst, ι₀_fst_assoc, ι₁_fst_assoc, Category.assoc, Category.id_comp, Category.comp_id, MonoidalCategory.whiskerLeft_id, SSet.comp_const]
  rw [min_c0, evM_const, Category.assoc]

/-! ### The section is a weak equivalence -/

/-- **`s b` is weak**: the zigzag `1 ~F~ Δ ~G~ s b`. -/
theorem sb_weq : SSetW.IsWeakEquivalence (bMap x y ≫ sMap x y) := by
  have h : Relation.EqvGen (fun a b : (Zs x y : SSet.{u}) ⟶ (Zs x y : SSet.{u}) =>
      ∃ H : (Zs x y : SSet.{u}) ⊗ Δ[1] ⟶ (Zs x y : SSet.{u}), ι₀ ≫ H = a ∧ ι₁ ≫ H = b) (𝟙 _) (bMap x y ≫ sMap x y) :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨Fmap x y, Fmap_zero x y, Fmap_one x y⟩)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨Gmap x y, Gmap_zero x y, Gmap_one x y⟩))
  exact (ProdCyl.zigzag_weq_iff _ h).1 (SSetW.isWeakEquivalence_id _)

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **`b` is weak**: a retract of `s b`. -/
theorem bMap_weq : SSetW.IsWeakEquivalence (bMap x y) := by
  let ret : RetractArrow (bMap x y) (bMap x y ≫ sMap x y) :=
    { i := Arrow.homMk (𝟙 _) (sMap x y) (by simp)
      r := Arrow.homMk (𝟙 _) (bMap x y) (by
        change 𝟙 _ ≫ bMap x y = (bMap x y ≫ sMap x y) ≫ bMap x y
        rw [Category.assoc, sMap_bMap, Category.comp_id, Category.id_comp])
      retract := by
        apply Arrow.hom_ext
        · simp
        · exact sMap_bMap x y }
  have h := (KanQuillen.weakEquivalence_iff _).2 (sb_weq x y)
  rw [← KanQuillen.weakEquivalence_iff, HomotopicalAlgebra.weakEquivalence_iff] at *
  exact MorphismProperty.of_retract ret h

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **`s` is weak**: `b s = 1`. -/
theorem sMap_weq : SSetW.IsWeakEquivalence (sMap x y) := by
  haveI := (KanQuillen.weakEquivalence_iff _).2 (bMap_weq x y)
  haveI : WeakEquivalence (sMap x y ≫ bMap x y) := by
    rw [sMap_bMap]; exact (KanQuillen.weakEquivalence_iff _).2 (SSetW.isWeakEquivalence_id _)
  exact (KanQuillen.weakEquivalence_iff _).1 (weakEquivalence_of_postcomp (sMap x y) (bMap x y))

end RPinch

end StableAdams.SectionedFibrationClassification
