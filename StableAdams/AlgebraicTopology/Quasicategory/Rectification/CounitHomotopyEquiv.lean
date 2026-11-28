module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CounitHomotopy
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.ProjectivelyCofibrant
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The counit of comma rectification is a natural objectwise simplicial homotopy equivalence

The homotopy is the identity at the zero flag and `s_b ε_b` at the one flag; `ε_b s_b = 1`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve CutChain KanFib

variable {B : Type u} [SmallCategory B] (Y : B ⥤ SSet.{u}) (b : B)

/-- The zero flag at `[n]`. -/
abbrev t₀ (n : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (⦋n⦌.const ⦋0⦌ 0).op (KanFib.vtx 0))

/-- The one flag at `[n]`. -/
abbrev t₁ (n : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map (⦋n⦌.const ⦋0⦌ 0).op (KanFib.vtx 1))

lemma map_eq_id_app {X : B} (g : X ⟶ X) (hg : g = 𝟙 X) {U : SimplexCategoryᵒᵖ} (x : (Y.obj X).obj U) :
    (Y.map g).app U x = x := by
  subst hg
  rw [Y.map_id]
  rfl

/-- The top value of a fiber simplex (over a category; cf. `RelNerve.topv_fiberSimp` over a preorder). -/
lemma topv_fiberSimp' {q : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) : topv (fiberSimp Y b x) = x := by
  change (tr Y ((Functor.const _).obj b) (Fin.le_last _)).app _
    ((stdSimplex.face Finset.univ).ι.app _ (fs _ (𝟙 _) (fun _ => Finset.mem_univ _)) |>
      (yonedaEquiv.symm x).app _) = x
  change (Y.map (𝟙 b)).app _ _ = x
  rw [Y.map_id]
  change (yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (𝟙 _)) = x
  exact (yonedaEquiv_symm_app_objEquiv_symm x (𝟙 _)).trans (by rw [op_id, Functor.map_id_apply])

/-- The last-vertex values of a fiber simplex are its restrictions (over a category). -/
lemma ev_fiberSimp' {q m' : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) (β : ⦋m'⦌ ⟶ ⦋q⦌) :
    ev (fiberSimp Y b x) β = (Y.obj b).map β.op x := by
  change topv (mapSimp Y β (fiberSimp Y b x)) = _
  have := congrArg (fun F => F x) ((fiberIncl Y b).naturality β.op)
  change fiberSimp Y b ((Y.obj b).map β.op x) = mapSimp Y β (fiberSimp Y b x) at this
  exact eq_of_heq ((topv_heq this).symm.trans (heq_of_eq (topv_fiberSimp' Y b _)))

/-- The cut chain at the zero flag is the original chain. -/
lemma cut_zero {n : ℕ} {x y : ComposableArrows B n} (γ : x ⟶ y) : cut γ (t₀.{u} n) = x :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun k k' f => by
    change (cut γ (t₀.{u} n)).map f = 𝟙 _ ≫ x.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, cut_map]
    change ((Γ γ).obj k).map (𝟙 (0 : Fin 2)) ≫ x.map f = x.map f
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp (x.map f))

/-- **At the zero flag the cut simplex is the original one.** -/
lemma hSimp_zero {n : ℕ} (σ : Simp Y n) {y : ComposableArrows B n} (γ : σ.b ⟶ y) : hSimp σ γ (t₀.{u} n) = σ := by
  refine ext_ev (cut_zero γ) fun m' β => ?_
  exact heq_of_eq ((ev_hSimp σ γ _ β).trans (map_eq_id_app Y _ (((Γ γ).obj _).map_id 0) _))

/-- The cut chain at the one flag is constant at `b`. -/
lemma cut_one {n : ℕ} {x : ComposableArrows B n} (γ : x ⟶ (Functor.const (Fin (n + 1))).obj b) :
    cut γ (t₁.{u} n) = (Functor.const (Fin (n + 1))).obj b :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun k k' f => by
    change (cut γ (t₁.{u} n)).map f = 𝟙 b ≫ 𝟙 b ≫ 𝟙 b
    rw [Category.id_comp, Category.id_comp, cut_map]
    change ((Γ γ).obj k).map (𝟙 (1 : Fin 2)) ≫ 𝟙 b = 𝟙 b
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp (𝟙 b))

/-- **At the one flag the cut simplex is the fiber simplex of `Y(β) y_{[n]}`.** -/
lemma hSimp_one {n : ℕ} (σ : Simp Y n) (β : σ.b.obj (Fin.last n) ⟶ b) :
    hSimp σ (cone b σ.b β) (t₁.{u} n) = fiberSimp Y b ((Y.map β).app _ (topv σ)) := by
  refine ext_ev (cut_one b _) fun m' β₀ => heq_of_eq ?_
  refine (ev_hSimp σ _ _ β₀).trans (Eq.trans ?_ (ev_fiberSimp' Y b _ β₀).symm)
  change (Y.map (σ.b.map (homOfLE (Fin.le_last _)) ≫ β)).app _ (ev σ β₀) = _
  rw [← NatTrans.naturality_apply (Y.map β), RelNerve.topv_map, Y.map_comp]
  rfl

lemma comp_eqToHom_of_id {X Z : B} (e : X = X) (f : X ⟶ X) (hf : f = 𝟙 X) (β : X ⟶ Z) :
    f ≫ β = eqToHom e ≫ β := by
  subst hf
  simp

lemma id_eqToHom_of_id {X : B} (e : X = X) (f : X ⟶ X) (hf : f = 𝟙 X) : f = eqToHom e ≫ 𝟙 X := by
  subst hf
  simp

/-- At the zero flag the homotopy is the identity on pairs. -/
lemma hP_zero {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) :
    hP Y b σ β (t₀.{u} n) = ofPair (proj Y) σ β := by
  refine ofPair_eq_of Y b (hSimp_zero Y (σ : Simp Y n) (cone b _ β)) _ _ ?_
  change (cone b (σ : Simp Y n).b β).app (Fin.last n) = _
  exact comp_eqToHom_of_id _ _ (((σ : Simp Y n).b.map_id _)) β

/-- At the one flag the homotopy is `s_b ε_b` on pairs. -/
lemma hP_one {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) :
    hP Y b σ β (t₁.{u} n) = secFun Y b ((Y.map β).app _ (topR Y σ)) := by
  refine ofPair_eq_of Y b (hSimp_one Y b (σ : Simp Y n) β) _ _ ?_
  exact id_eqToHom_of_id _ _ (((Γ (cone b (σ : Simp Y n).b β)).obj (Fin.last n)).map_id 1)

/-- **The homotopy starts at the identity.** -/
lemma homotC_zero : endIncl _ 0 ≫ homotC Y b = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
  obtain ⟨⟨n⟩⟩ := U
  change hfun Y b s (t₀.{u} n) = s
  rw [eq_ofPair_betaOf Y s]
  exact (hfun_ofPair Y b _ _ _).trans (hP_zero Y b _ _)

/-- **The homotopy ends at `s_b ε_b`.** -/
lemma homotC_one : endIncl _ 1 ≫ homotC Y b = counitApp Y b ≫ secC Y b := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
  obtain ⟨⟨n⟩⟩ := U
  change hfun Y b s (t₁.{u} n) = secFun Y b ((counitApp Y b).app _ s)
  rw [eq_ofPair_betaOf Y s, counitApp_ofPair]
  exact (hfun_ofPair Y b _ _ _).trans (hP_one Y b _ _)

/-- **The section is a section**: `ε_b s_b = 1`. -/
lemma secC_counit : secC Y b ≫ counitApp Y b = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
  obtain ⟨⟨n⟩⟩ := U
  change (counitApp Y b).app _ (secFun Y b y) = y
  exact (counitApp_ofPair Y _ _).trans ((map_eq_id_app Y _ rfl _).trans (topv_fiberSimp' Y b y))

/-- The explicit contraction `1 ≃ s_b ε_b`. -/
noncomputable def counitHomotopy : SSet.Homotopy (𝟙 (LB (proj Y) b)) (counitApp Y b ≫ secC Y b) :=
  ⟨homotC Y b, homotC_zero Y b, homotC_one Y b, bot_tensor_ext _ _⟩

end CommaRect

open CommaRect ProjModel in
/-- **A natural counit with an explicit objectwise contraction.** For every strict diagram `Y : B ⥤ sSet`
(no Kan hypothesis), the actual counit `ε_Y : L_B R_B Y → Y` is natural in `Y`, and at each `b` it is a
simplicial homotopy equivalence: the constant-string section `s_b` satisfies `ε_b s_b = 1` and there is an
explicit simplicial homotopy `1 ≃ s_b ε_b`; hence `ε_b` is a Kan–Quillen weak equivalence. The source
`L_B R_B Y` is projectively cofibrant. -/
theorem relative_nerve_rectification_counit_contraction {B : Type u} [SmallCategory B] (Y : B ⥤ SSet.{u}) :
    (∀ {Y' : B ⥤ SSet.{u}} (φ : Y ⟶ Y'), Lfun.map (Rfun.map φ) ≫ counit Y' = counit Y ≫ φ) ∧
    (∀ b : B, ∃ s : Y.obj b ⟶ (Lfun.obj (Rfun.obj Y)).obj b, s ≫ (counit Y).app b = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (𝟙 _) ((counit Y).app b ≫ s)) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((counit Y).app b)) ∧
    HomotopicalAlgebra.IsCofibrant (PL (Rfun.obj Y)) :=
  ⟨fun φ => counit_nat φ, fun b => ⟨secC Y b, secC_counit Y b, ⟨counitHomotopy Y b⟩,
    (weak_of_retraction_homotopy _ _ (secC_counit Y b) (counitHomotopy Y b)).2⟩, Lfun_isCofibrant _⟩

end StableAdams.SectionedFibrationClassification
