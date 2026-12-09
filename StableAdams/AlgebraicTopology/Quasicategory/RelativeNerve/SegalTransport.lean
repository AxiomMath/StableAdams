module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Localization.WeakTransformationCoherence
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianFibration
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Product.Binary
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.FirstVariableSection
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Segal transports of the relative nerve over `N(Fin_*)`

For a small category `B`, a strict diagram `Y : B ⥤ SSet` and an arrow `α : b ⟶ c`:

* `cyl α : Y(b) ⊗ Δ[1] ⟶ R_B Y`, the **transport cylinder** over `α`: at `(x, θ)` the bar simplex of
  `Y(0 → θ 0) x` over the chain `α ∘ θ`; it lies over `α` (`cyl_proj`), starts at the fiber inclusion
  of `Y(b)` (`cyl_zero`) and ends at `Y(α)` followed by the fiber inclusion of `Y(c)` (`cyl_one`); when
  every `Y(b)` is a quasicategory each of its vertex edges is coCartesian (`cyl_edge_isCoCartesian`);
* `fibIso b : fib (proj Y) b ≅ Y(b)`, the strict fiber;
* for `B = Fin_*`: **`segalTransport Y n`**, actual Segal transport data along the inert `ρ^i`, with
  fiber maps `Y(ρ^i)` (`segalTransport_t`), and **`isSymMonPresentation_of_segal`**: the relative nerve
  `R Y → N(Fin_*)` is a symmetric monoidal presentation (`CoCart.IsSymMonPresentation`) as soon as the
  Segal maps `(Y(ρ^i))_i : Y⟨n⟩ ⟶ ∏_i Y⟨1⟩` are categorical equivalences.
-/

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

/-! ### Categorical equivalences conjugated by isomorphisms -/

lemma isCatEquivJ_conj {X X' Y Y' : SSet.{u}} (e₁ : X' ≅ X) {f : X ⟶ Y} (e₂ : Y ≅ Y')
    (hf : JInv.IsCatEquivJ f) : JInv.IsCatEquivJ (e₁.hom ≫ f ≫ e₂.hom) := by
  intro D _
  obtain ⟨g, ⟨H1⟩, ⟨H2⟩⟩ := hf D
  have p : JInv.pre D (e₁.hom ≫ f ≫ e₂.hom) =
      JInv.pre D e₂.hom ≫ JInv.pre D f ≫ JInv.pre D e₁.hom := by
    rw [StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_comp', StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_comp', Category.assoc]
  have i1 : JInv.pre D e₁.hom ≫ JInv.pre D e₁.inv = 𝟙 _ := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_comp', e₁.inv_hom_id, pre_id']
  have i1' : JInv.pre D e₁.inv ≫ JInv.pre D e₁.hom = 𝟙 _ := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_comp', e₁.hom_inv_id, pre_id']
  have i2 : JInv.pre D e₂.hom ≫ JInv.pre D e₂.inv = 𝟙 _ := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_comp', e₂.inv_hom_id, pre_id']
  have i2' : JInv.pre D e₂.inv ≫ JInv.pre D e₂.hom = 𝟙 _ := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.pre_comp', e₂.hom_inv_id, pre_id']
  refine ⟨JInv.pre D e₁.inv ≫ g ≫ JInv.pre D e₂.inv, ⟨jCast (CTest.JHomotopy.post
    (CTest.JHomotopy.pre H1 (JInv.pre D e₂.hom)) (JInv.pre D e₂.inv)) ?_ ?_⟩,
    ⟨jCast (CTest.JHomotopy.post (CTest.JHomotopy.pre H2 (JInv.pre D e₁.inv)) (JInv.pre D e₁.hom)) ?_ ?_⟩⟩
  · rw [p]; simp only [Category.assoc, reassoc_of% i1]
  · rw [Category.comp_id, i2]
  · rw [p]; simp only [Category.assoc, reassoc_of% i2']
  · rw [Category.comp_id, i1']

/-! ### The transport cylinder -/

section Cyl

variable {B : Type u} [SmallCategory B] {Y : B ⥤ SSet.{u}} {b c : B} (α : b ⟶ c)

/-- The chain `α ∘ θ` over `θ : [q] → [1]`. -/
abbrev cch {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋1⦌) : ComposableArrows B q :=
  (ComposableArrows.mk₁ α).whiskerLeft (SimplexCategory.toCat.map θ).toFunctor

variable (Y) in
/-- The transported initial value `Y(0 → θ 0) x`. -/
def cylV {q : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) (θ : ⦋q⦌ ⟶ ⦋1⦌) : (Y.obj ((cch α θ).obj 0)).obj (op ⦋q⦌) :=
  (tr Y (ComposableArrows.mk₁ α) (Fin.zero_le (θ.toOrderHom 0))).app _ x

variable (Y) in
/-- The cylinder simplex at `(x, θ)`. -/
def cylS {q : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) (θ : ⦋q⦌ ⟶ ⦋1⦌) : Simp Y q :=
  barSimp Y (cch α θ) (cylV Y α x θ)

lemma mapSimp_cylS {p q : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) (θ : ⦋q⦌ ⟶ ⦋1⦌) (φ : ⦋p⦌ ⟶ ⦋q⦌) :
    mapSimp Y φ (cylS Y α x θ) = cylS Y α ((Y.obj b).map φ.op x) (φ ≫ θ) := by
  refine (mapSimp_barSimp _ _ _).trans (barSimp_congr rfl _ _ (heq_of_eq ?_))
  unfold cylV
  erw [← NatTrans.naturality_apply]
  exact congrArg (fun g => g.app _ ((Y.obj b).map φ.op x))
    (tr_comp (Y := Y) (ComposableArrows.mk₁ α) (Fin.zero_le (θ.toOrderHom 0))
      (θ.toOrderHom.monotone (Fin.zero_le (φ.toOrderHom 0))) (Fin.zero_le _))

/-- **The transport cylinder** `Y(b) ⊗ Δ[1] ⟶ R_B Y` over `α`. -/
def cyl : Y.obj b ⊗ Δ[1] ⟶ RN Y where
  app U := ↾fun p => (cylS Y α (q := U.unop.len) p.1 (stdSimplex.objEquiv p.2) : (RN Y).obj U)
  naturality U V f := by
    ext ⟨x, t⟩
    exact (mapSimp_cylS α x (stdSimplex.objEquiv t) f.unop).symm

/-- **The cylinder lies over `α`.** -/
lemma cyl_proj : cyl α ≫ proj Y = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α) := by
  ext U ⟨x, t⟩
  rfl

lemma mk1_map_const (j k k' : Fin 2) (g : k ⟶ k') (hk : k = j) (hk' : k' = j) :
    (ComposableArrows.mk₁ α).map g = eqToHom (by rw [hk, hk']) := by
  subst hk hk'
  rw [Subsingleton.elim g (𝟙 _)]
  exact (ComposableArrows.mk₁ α).map_id _

lemma cch_const (j : Fin 2) {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋1⦌) (hθ : ∀ k, θ.toOrderHom k = j) :
    cch α θ = (Functor.const (Fin (q + 1))).obj ((ComposableArrows.mk₁ α).obj j) :=
  CategoryTheory.Functor.ext (fun k => congrArg (ComposableArrows.mk₁ α).obj (hθ k)) fun X Y f => by
    refine (mk1_map_const α j _ _ ((SimplexCategory.toCat.map θ).toFunctor.map f) (hθ X) (hθ Y)).trans ?_
    rw [show ((Functor.const (Fin (q + 1))).obj ((ComposableArrows.mk₁ α).obj j)).map f = 𝟙 _ from rfl,
      Category.id_comp]
    exact (eqToHom_trans _ _).symm

lemma cch_const0 {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋1⦌) (hθ : ∀ k, θ.toOrderHom k = 0) :
    cch α θ = (Functor.const (Fin (q + 1))).obj b := cch_const α 0 θ hθ

lemma cch_const1 {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋1⦌) (hθ : ∀ k, θ.toOrderHom k = 1) :
    cch α θ = (Functor.const (Fin (q + 1))).obj c := cch_const α 1 θ hθ

lemma tr_heq0 {q : ℕ} (k : Fin 2) (hk : k = 0) (h : 0 ≤ k) (x : (Y.obj b).obj (op ⦋q⦌)) :
    HEq ((tr Y (ComposableArrows.mk₁ α) h).app _ x) x := by
  subst hk
  rw [tr_refl]
  rfl

lemma tr_heq1 {q : ℕ} (k : Fin 2) (hk : k = 1) (h : 0 ≤ k) (x : (Y.obj b).obj (op ⦋q⦌)) :
    HEq ((tr Y (ComposableArrows.mk₁ α) h).app _ x) ((Y.map α).app _ x) := by
  subst hk
  rfl

lemma cylS_const0 {q : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) (θ : ⦋q⦌ ⟶ ⦋1⦌) (hθ : ∀ k, θ.toOrderHom k = 0) :
    cylS Y α x θ = fiberSimp Y b x := by
  rw [fiberSimp_eq_barSimp, cylS]
  exact barSimp_congr (cch_const0 α θ hθ) _ _ (tr_heq0 α _ (hθ 0) (Fin.zero_le _) x)

lemma cylS_const1 {q : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) (θ : ⦋q⦌ ⟶ ⦋1⦌) (hθ : ∀ k, θ.toOrderHom k = 1) :
    cylS Y α x θ = fiberSimp Y c ((Y.map α).app _ x) := by
  rw [fiberSimp_eq_barSimp, cylS]
  exact barSimp_congr (cch_const1 α θ hθ) _ _ (tr_heq1 α _ (hθ 0) (Fin.zero_le _) x)

/-- **The cylinder starts at the fiber inclusion of `Y(b)`.** -/
lemma cyl_zero : CoCart.vI _ 0 ≫ cyl α = fiberIncl Y b := by
  ext U x
  exact cylS_const0 α x _ (fun _ => rfl)

/-- **The cylinder ends at `Y(α)` followed by the fiber inclusion of `Y(c)`.** -/
lemma cyl_one : CoCart.vI _ 1 ≫ cyl α = Y.map α ≫ fiberIncl Y c := by
  ext U x
  exact cylS_const1 α x _ (fun _ => rfl)

/-- **The vertex edges of the cylinder are coCartesian.** -/
theorem cyl_edge_isCoCartesian [∀ b, Quasicategory (Y.obj b)] (x : (Δ[0] : SSet.{u}) ⟶ Y.obj b) :
    PrefixSlice.IsCoCartesian (proj Y)
      (lift (SSet.const (SSet.yonedaEquiv x)) (𝟙 (Δ[1] : SSet.{u})) ≫ cyl α) := by
  set y := SSet.yonedaEquiv x
  have ht : SSet.yonedaEquiv (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ cyl α) =
      (cylS Y α ((Y.obj b).map (SimplexCategory.σ 0).op y) (𝟙 ⦋1⦌) : (RN Y).obj (op ⦋1⦌)) := by
    rw [SSet.yonedaEquiv_comp]
    change cylS Y α (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})))).1
      (stdSimplex.objEquiv (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})))).2) = _
    congr 1
    exact congrArg (fun f => (Y.obj b).map f.op y)
      (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0))
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ cyl α), ht]
  let t := cylS Y α ((Y.obj b).map (SimplexCategory.σ 0).op y) (𝟙 ⦋1⦌)
  refine isCoCartesian_of_topv_degenerate t
    ((tr Y (cch α (𝟙 ⦋1⦌)) (Fin.zero_le _)).app _
      ((tr Y (ComposableArrows.mk₁ α) (Fin.zero_le ((𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom 0))).app (op ⦋0⦌) y))
    (eq_of_heq ((topv_eq_ev t).trans (heq_of_eq ?_)))
  refine (ev_barSimp _ _ _).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id, types_id_apply]
  unfold cylV
  erw [NatTrans.naturality_apply (tr Y (ComposableArrows.mk₁ α) _),
    NatTrans.naturality_apply (tr Y (cch α (𝟙 ⦋1⦌)) _)]
  rfl

end Cyl

/-! ### The strict fiber -/

section Fiber

variable {B : Type u} [SmallCategory B] (Y : B ⥤ SSet.{u}) (b : B) (v : (nerve B) _⦋0⦌)
  (hv : v = nerveEquiv.symm b)

include hv in
lemma fib_ι_proj : (CoCart.fib (proj Y) v).ι ≫ proj Y = toPt _ ≫ RelNerve.pt b := by
  subst hv
  ext U ⟨σ, hσ⟩
  exact hσ

lemma fiberIncl_mem : fiberIncl Y b ≫ proj Y = toPt _ ≫ RelNerve.pt b := (fiber_isPullback (Y := Y) b).w

include hv in
lemma fiberIncl_le : Subcomplex.range (fiberIncl Y b) ≤ CoCart.fib (proj Y) v := by
  subst hv
  rintro U _ ⟨x, rfl⟩
  exact congrArg (fun φ => φ.app U x) (fiberIncl_mem Y b)

/-- **The strict fiber** `fib (proj Y) b ≅ Y(b)`. -/
def fibIso : (CoCart.fib (proj Y) v : SSet.{u}) ≅ Y.obj b where
  hom := (fiber_isPullback (Y := Y) b).lift (CoCart.fib (proj Y) v).ι (toPt _) (fib_ι_proj Y b v hv)
  inv := Subcomplex.lift (fiberIncl Y b) (fiberIncl_le Y b v hv)
  hom_inv_id := by
    rw [← cancel_mono (CoCart.fib (proj Y) v).ι, Category.assoc,
      Subcomplex.lift_ι (fiberIncl Y b) (fiberIncl_le Y b v hv), IsPullback.lift_fst, Category.id_comp]
  inv_hom_id := by
    refine (fiber_isPullback (Y := Y) b).hom_ext ?_ (toPt_uniq _ _)
    rw [Category.assoc, IsPullback.lift_fst, Subcomplex.lift_ι (fiberIncl Y b) (fiberIncl_le Y b v hv),
      Category.id_comp]

lemma fibIso_hom_incl : (fibIso Y b v hv).hom ≫ fiberIncl Y b = (CoCart.fib (proj Y) v).ι :=
  IsPullback.lift_fst _ _ _ _

lemma fibIso_inv_ι : (fibIso Y b v hv).inv ≫ (CoCart.fib (proj Y) v).ι = fiberIncl Y b :=
  Subcomplex.lift_ι (fiberIncl Y b) (fiberIncl_le Y b v hv)

end Fiber

/-! ### Segal transports over `N(Fin_*)` -/

section Segal

variable (Y : CoCart.FinS.{u} ⥤ SSet.{u})

lemma vtx_eq (n : ℕ) : CoCart.vtx.{u} n = nerveEquiv.symm (CoCart.pt n) := rfl

/-- The inert arrow `ρ^i : ⟨n⟩ → ⟨1⟩` of `Fin_*`. -/
abbrev rhoA {n : ℕ} (i : Fin n) : CoCart.pt.{u} n ⟶ CoCart.pt.{u} 1 := AsSmall.up.map (CoCart.ρ i)

/-- The fiber map along `ρ^i`. -/
abbrev segT {n : ℕ} (i : Fin n) :
    (CoCart.fib (proj Y) (CoCart.vtx n) : SSet.{u}) ⟶ (CoCart.fib (proj Y) (CoCart.vtx 1) : SSet.{u}) :=
  (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ≫ Y.map (rhoA i) ≫ (fibIso Y (CoCart.pt 1) (CoCart.vtx 1) (vtx_eq 1)).inv

/-- **Segal transport data of the relative nerve** along the inert `ρ^i`. -/
def segalTransport [∀ b, Quasicategory (Y.obj b)] (n : ℕ) : CoCart.SegalTransport (proj Y) n where
  h i := ((fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ▷ Δ[1]) ≫ cyl (rhoA i)
  t i := segT Y i
  h_zero i := by
    rw [← Category.assoc, show CoCart.vI _ 0 ≫ ((fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ▷ Δ[1]) =
      (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ≫ CoCart.vI _ 0 from by
        apply CartesianMonoidalCategory.hom_ext <;> simp [CoCart.vI],
      Category.assoc, cyl_zero, fibIso_hom_incl]
  h_one i := by
    rw [← Category.assoc, show CoCart.vI _ 1 ≫ ((fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ▷ Δ[1]) =
      (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ≫ CoCart.vI _ 1 from by
        apply CartesianMonoidalCategory.hom_ext <;> simp [CoCart.vI],
      Category.assoc, cyl_one, segT, Category.assoc, Category.assoc, fibIso_inv_ι]
  h_over i := by
    rw [Category.assoc, cyl_proj, ← Category.assoc, whiskerRight_snd]
    rfl
  h_coCart i x := by
    have e : lift (SSet.const (SSet.yonedaEquiv x)) (𝟙 (Δ[1] : SSet.{u})) ≫
        ((fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ▷ Δ[1]) =
        lift (SSet.const (SSet.yonedaEquiv (x ≫ (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom))) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst,
          SSet.yonedaEquiv_comp]
        ext U z
        exact NatTrans.naturality_apply (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom
          (U.unop.const _ 0).op (SSet.yonedaEquiv x)
      · simp
    rw [← Category.assoc, e]
    exact cyl_edge_isCoCartesian (rhoA i) _

lemma segalTransport_t [∀ b, Quasicategory (Y.obj b)] (n : ℕ) (i : Fin n) :
    (segalTransport Y n).t i = (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ≫ Y.map (rhoA i) ≫ (fibIso Y (CoCart.pt 1) (CoCart.vtx 1) (vtx_eq 1)).inv :=
  rfl

/-- **The relative nerve of a quasicategory-valued diagram over `Fin_*` is a symmetric monoidal
presentation** as soon as its Segal maps `(Y(ρ^i))_i : Y⟨n⟩ ⟶ ∏_i Y⟨1⟩` are categorical
equivalences. -/
theorem isSymMonPresentation_of_segal [∀ b, Quasicategory (Y.obj b)]
    (hS : ∀ n : ℕ, JInv.IsCatEquivJ (Pi.lift fun i : Fin n => Y.map (rhoA i))) :
    CoCart.IsSymMonPresentation (proj Y) := by
  refine ⟨proj_coCartesianFibration, fun n => ⟨segalTransport Y n, ?_⟩⟩
  have e : (Pi.lift (segalTransport Y n).t : (CoCart.fib (proj Y) (CoCart.vtx n) : SSet.{u}) ⟶ _) =
      (fibIso Y (CoCart.pt n) (CoCart.vtx n) (vtx_eq n)).hom ≫ Pi.lift (fun i : Fin n => Y.map (rhoA i)) ≫
        (Pi.mapIso fun _ : Fin n => (fibIso Y (CoCart.pt 1) (CoCart.vtx 1) (vtx_eq 1)).symm).hom := by
    ext i
    simp [segalTransport_t]
  rw [e]
  exact isCatEquivJ_conj _ _ (hS n)

end Segal

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
