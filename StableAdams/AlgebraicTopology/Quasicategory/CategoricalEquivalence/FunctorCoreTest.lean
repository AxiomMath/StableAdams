module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionLifting
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
public import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categorical equivalences: the functor-core tests agree

For a map `f : X → Y` of quasicategories the following agree:

1. an inverse `g` up to equivalence edges in `X^X`, `Y^Y`;
2. an inverse `g` up to `J`-homotopies;
3. for every quasicategory `D`, precomposition `𝓕(Y, D) → 𝓕(X, D)` on cores is a Kan–Quillen weak
   equivalence;
4. for every quasicategory `D`, it is a bijection on components.

(1 ⇔ 2) is the walking-inverse extension; (2 ⇒ 3): the transported `J`-homotopies restrict to the cores
(every edge of `𝓕 × J` is an equivalence), and restricting to `Δ[1] ⊆ J` gives simplicial homotopy
inverses; (3 ⇒ 4): weak equivalences are bijective on components; (4 ⇒ 2): components of cores are
equivalence classes, tested at `D = X` (surjectivity) and `D = Y` (injectivity). In the inverse case
`f` is a categorical equivalence on all full functor `∞`-categories.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CET

open SSet QCat Core CTest JInv PW SimpWeak

/-- **Every edge of `J` is an equivalence.** -/
lemma isEquivEdge_J (s : J.{u} _⦋1⦌) : IsEquivEdge (SSet.Edge.mk' s) := by
  have h : s = m1 (B := 𝒥.{u}) (x := s.obj 0) (y := s.obj 1) default :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  haveI : IsIso (X := s.obj 0) (Y := s.obj 1) (default : s.obj 0 ⟶ s.obj 1) :=
    ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact MarkedRect.isEquivEdge_of_eq h.symm (isEquivEdge_nerve_iso' _)

lemma coreMap_comp {K L M : SSet.{u}} [K.Quasicategory] [L.Quasicategory] [M.Quasicategory] (a : K ⟶ L) (b : L ⟶ M) :
    coreMap (a ≫ b) = coreMap a ≫ coreMap b := by
  rw [← cancel_mono (core M).ι]
  simp only [Category.assoc, coreMap_ι]
  rw [← Category.assoc (coreMap a), coreMap_ι, Category.assoc]

lemma coreMap_id (K : SSet.{u}) [K.Quasicategory] : coreMap (𝟙 K) = 𝟙 _ := by
  rw [← cancel_mono (core K).ι, coreMap_ι, Category.comp_id, Category.id_comp]

/-- **`J`-homotopies of maps of quasicategories restrict to the cores.** -/
noncomputable def coreJHom {K L : SSet.{u}} [K.Quasicategory] [L.Quasicategory] {a b : K ⟶ L} (H : JHomotopy a b) :
    JHomotopy (coreMap a) (coreMap b) := by
  haveI : KanComplex (core K : SSet.{u}) := core_kanComplex
  exact
  { H := Subcomplex.lift (((core K).ι ▷ J.{u}) ≫ H.H) (by
      rintro U _ ⟨z, rfl⟩ α
      rw [← NatTrans.naturality_apply]
      let s := ((core K : SSet.{u}) ⊗ J.{u}).map α.op z
      have hs : IsEquivEdge (SSet.Edge.mk' s) := (isEquivEdge_prod_iff s).2 ⟨isEquivEdge_kan _, isEquivEdge_J _⟩
      let φ : (core K : SSet.{u}) ⊗ J.{u} ⟶ L := ((core K).ι ▷ J.{u}) ≫ H.H
      exact (isEquivEdge_congr ((SSet.Edge.mk' s).map φ) (SSet.Edge.mk' (φ.app _ s)) rfl).1 (isEquivEdge_map φ hs))
    h₀ := by
      rw [← cancel_mono (core L).ι, Category.assoc]
      change lift (𝟙 _) (SSet.const (jVertex 0)) ≫ ((core K).ι ▷ J.{u}) ≫ H.H = _
      rw [coreMap_ι, ← Category.assoc,
        show lift (𝟙 _) (SSet.const (jVertex 0)) ≫ ((core K).ι ▷ J.{u}) = (core K).ι ≫ lift (𝟙 K) (SSet.const (jVertex 0)) from by
          apply CartesianMonoidalCategory.hom_ext <;> simp, Category.assoc, H.h₀]
    h₁ := by
      rw [← cancel_mono (core L).ι, Category.assoc]
      change lift (𝟙 _) (SSet.const (jVertex 1)) ≫ ((core K).ι ▷ J.{u}) ≫ H.H = _
      rw [coreMap_ι, ← Category.assoc,
        show lift (𝟙 _) (SSet.const (jVertex 1)) ≫ ((core K).ι ▷ J.{u}) = (core K).ι ≫ lift (𝟙 K) (SSet.const (jVertex 1)) from by
          apply CartesianMonoidalCategory.hom_ext <;> simp, Category.assoc, H.h₁] }

/-- **A `J`-homotopy gives a simplicial homotopy** (restrict along `Δ[1] ⊆ J`). -/
lemma simpHom_of_J {K L : SSet.{u}} {a b : K ⟶ L} (H : JHomotopy a b) : SimpHomotopic a b := by
  have e0 : ι₀ ≫ (K ◁ ΔJ) ≫ H.H = a := by
    rw [← Category.assoc]
    refine Eq.trans ?_ H.h₀
    congr 1
  have e1 : ι₁ ≫ (K ◁ ΔJ) ≫ H.H = b := by
    rw [← Category.assoc]
    refine Eq.trans ?_ H.h₁
    congr 1
  exact SimpHomotopic.of_homotopy
    { h := (K ◁ ΔJ) ≫ H.H
      h₀ := e0
      h₁ := e1
      rel := bot_tensor_ext _ _ }

/-- Components of the core are equivalence classes. -/
lemma pi0_iff {Z : SSet.{u}} [Z.Quasicategory] (a b : Z _⦋0⦌) :
    SSet.π₀.mk (cv a) = SSet.π₀.mk (cv b) ↔ EqRel Z a b := by
  rw [core_π₀_iff]
  constructor
  · rintro ⟨φ⟩
    obtain ⟨e, he⟩ := cls_surjective φ.hom
    refine ⟨e, ?_⟩
    change IsIso (cls e); rw [he]; infer_instance
  · rintro ⟨e, he⟩
    exact ⟨@asIso _ _ _ _ (cls e) he⟩

lemma cr_cv {X Y D : SSet.{u}} [D.Quasicategory] (f : X ⟶ Y) (a : Y ⟶ D) :
    (CoreRes.cr D f).app _ (cv (toV a)) = cv (toV (f ≫ a)) :=
  Subtype.ext (by change (f ▷ _) ≫ fst _ _ ≫ a = fst _ _ ≫ f ≫ a; rw [whiskerRight_fst_assoc])

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)

/-- Test 1: an inverse up to equivalence edges. -/
def T1 : Prop := ∃ g : Y ⟶ X, EqRel (Fun X X) (toV (f ≫ g)) (toV (𝟙 X)) ∧ EqRel (Fun Y Y) (toV (g ≫ f)) (toV (𝟙 Y))

/-- Test 2: an inverse up to `J`-homotopies. -/
def T2 : Prop := ∃ g : Y ⟶ X, Nonempty (JHomotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (JHomotopy (g ≫ f) (𝟙 Y))

/-- Test 3: precomposition on cores is a weak equivalence for every quasicategory `D`. -/
def T3 : Prop := ∀ (D : SSet.{u}) [D.Quasicategory], StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (CoreRes.cr D f)

/-- Test 4: precomposition on cores is a bijection on components for every quasicategory `D`. -/
def T4 : Prop := ∀ (D : SSet.{u}) [D.Quasicategory], Function.Bijective (SSet.mapπ₀ (CoreRes.cr D f))

theorem t1_iff_t2 : T1 f ↔ T2 f := by
  constructor
  · rintro ⟨g, ⟨e1, h1⟩, ⟨e2, h2⟩⟩
    exact ⟨g, jHomotopy_of_edge _ _ e1 h1, jHomotopy_of_edge _ _ e2 h2⟩
  · rintro ⟨g, ⟨B⟩, ⟨A⟩⟩
    exact ⟨g, eqRel_of_jHomotopy B, eqRel_of_jHomotopy A⟩

theorem t2_t3 (h : T2 f) : T3 f := by
  obtain ⟨g, ⟨B⟩, ⟨A⟩⟩ := h
  intro D _
  obtain ⟨-, -, ⟨HY⟩, ⟨HX⟩, -⟩ := jInverse_precomp D f g A B
  have h1 := simpHom_of_J (coreJHom HY)
  have h2 := simpHom_of_J (coreJHom HX)
  rw [coreMap_comp, coreMap_id] at h1 h2
  exact (simplicial_homotopy_equivalence_weak (CoreRes.cr D f) (CoreRes.cr D g) h1 h2).1

theorem t3_t4 (h : T3 f) : T4 f := fun D _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.bijective_mapπ₀ (h D)

theorem t4_t2 (h : T4 f) : T2 f := by
  obtain ⟨c, hc⟩ := (h X).2 (SSet.π₀.mk (cv (toV (𝟙 X))))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  let g : Y ⟶ X := lift (𝟙 Y) (RelNerve.toPt Y) ≫ (v.1 : Y ⊗ Δ[0] ⟶ X)
  have hv : v = cv (toV g) := Subtype.ext (eq_fst_comp v.1)
  rw [hv, SSet.mapπ₀_mk, cr_cv, pi0_iff] at hc
  obtain ⟨e1, h1⟩ := hc
  obtain ⟨B⟩ := jHomotopy_of_edge _ _ e1 h1
  have e2 := eqRel_of_jHomotopy (JHomotopy.post B f)
  have hc2 : SSet.mapπ₀ (CoreRes.cr Y f) (SSet.π₀.mk (cv (toV (g ≫ f)))) =
      SSet.mapπ₀ (CoreRes.cr Y f) (SSet.π₀.mk (cv (toV (𝟙 Y)))) := by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, cr_cv, cr_cv, pi0_iff]
    exact eqRel_cast e2 (by rw [Category.assoc]) (by rw [Category.id_comp, Category.comp_id])
  have hc3 := (h Y).1 hc2
  rw [pi0_iff] at hc3
  obtain ⟨e3, h3⟩ := hc3
  exact ⟨g, ⟨B⟩, jHomotopy_of_edge _ _ e3 h3⟩

end CET

open CET in
/-- **Categorical-equivalence tests** (assembled): for a map `f : X → Y` of quasicategories, having an
inverse up to equivalence edges in the functor quasicategories, having an inverse up to
`J`-homotopies, every core precomposition `𝓕(Y, D) → 𝓕(X, D)` being a Kan–Quillen weak equivalence,
and every such map being a bijection on components are equivalent; in the inverse case `f` is a
categorical equivalence on all full functor `∞`-categories (`JInv.IsCatEquivJ`), with the original
precomposition maps. -/
theorem categorical_equivalence_functor_core_test {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) :
    (T1 f ↔ T2 f) ∧ (T2 f ↔ T3 f) ∧ (T3 f ↔ T4 f) ∧ (T2 f → JInv.IsCatEquivJ f) :=
  ⟨t1_iff_t2 f, ⟨t2_t3 f, fun h => t4_t2 f (t3_t4 f h)⟩, ⟨t3_t4 f, fun h => t2_t3 f (t4_t2 f h)⟩,
    fun ⟨g, ⟨B⟩, ⟨A⟩⟩ => JInv.isCatEquivJ_of_jInverse f g A B⟩

end StableAdams.SectionedFibrationClassification
