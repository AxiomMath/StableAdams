module

public import Mathlib.Algebra.Group.End
public import StableAdams.AlgebraicTopology.SimplicialSet.Join.GluingEquiv
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornCell
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.JoinIdentification
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.RelativeRightFibration

@[expose] public section

/-!
# The endpoint slice `Z_{/y}`, its fibers and boundary lifting

For a vertex `y` of `Z`, `q : Z_{/y} → Z` is the suffix slice at `y` (the suffix `Δ[0]`), whose
`a`-simplices are maps `Δ[a] ⋆ Δ[0] → Z` with final vertex `y`. Its fiber over a vertex `x` is the
right mapping space: simplices constant at `x` on the initial `Δ[a]`, with operators extended by the
last vertex. For a quasicategory `Z`, `q` is a right fibration and `Z_{/y}` is a quasicategory.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex

variable {Z : SSet.{u}}

/-- The vertex `y` as a map from the suffix `Δ[0]`. -/
def vtx (y : Z _⦋0⦌) : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Z :=
  (⊤ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y

/-- **The endpoint slice `Z_{/y}`.** -/
abbrev endSlice (y : Z _⦋0⦌) : SSet.{u} := slice (⊤ : (Δ[0] : SSet.{u}).Subcomplex) (vtx y)

/-- **The projection `q : Z_{/y} → Z`** (restriction to the initial simplex). -/
abbrev endProj (y : Z _⦋0⦌) : endSlice y ⟶ Z := sliceProj _ (vtx y)

/-- **For a quasicategory `Z`, `q : Z_{/y} → Z` is a right fibration and `Z_{/y}` is a
quasicategory.** -/
theorem endProj_rightFibration [Quasicategory Z] (y : Z _⦋0⦌) :
    rightFibrations (endProj y) ∧ Quasicategory (endSlice y) := by
  have hq := sliceProj_rightFibration (vtx y)
  have : InnerFibration (endProj y) := ⟨rightFibrations_closure.2.2.1 _ hq⟩
  exact ⟨hq, quasicategory_of_innerFibration (endProj y)⟩

/-- **The right mapping space `Map^R(x, y)`**: simplices `Δ[a] ⋆ Δ[0] → Z` with final vertex `y`
that are constant at `x` on the initial `Δ[a]`, with operators extended by the last vertex. -/
def rightMap (x y : Z _⦋0⦌) : SSet.{u} where
  obj U := {f : (endSlice y).obj U // preIncl (q := U.unop.len) _ ≫ f.1 = const x}
  map {U V} φ := ↾fun f => ⟨(endSlice y).map φ f.1, by
    change preIncl _ ≫ jMap _ φ.unop ≫ f.1.1 = const x
    rw [← Category.assoc, ← map_preIncl, Category.assoc, f.2, comp_const]⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    exact congrArg (fun F => F f.1) ((endSlice y).map_id U)
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    exact congrArg (fun F => F f.1) ((endSlice y).map_comp φ ψ)

/-- The inclusion `Map^R(x, y) → Z_{/y}`. -/
def rightMapIncl (x y : Z _⦋0⦌) : rightMap x y ⟶ endSlice y where
  app _ := ↾fun f => f.1
  naturality _ _ _ := rfl

lemma const_eq_yonedaEquiv {U : SimplexCategoryᵒᵖ} (x : Z _⦋0⦌) :
    yonedaEquiv (const x : (stdSimplex.obj U.unop : SSet.{u}) ⟶ Z) = Z.map (U.unop.const _ 0).op x := rfl

lemma endProj_app_rightMap {x y : Z _⦋0⦌} {U : SimplexCategoryᵒᵖ} (f : (endSlice y).obj U) :
    (endProj y).app U f = Z.map (U.unop.const _ 0).op x ↔ preIncl (q := U.unop.len) _ ≫ f.1 = const x := by
  rw [sliceProj_app, ← const_eq_yonedaEquiv (U := op ⦋U.unop.len⦌), yonedaEquiv.apply_eq_iff_eq]

/-- **The fiber of `q : Z_{/y} → Z` over `x` is exactly `Map^R(x, y)`.** -/
theorem rightMap_isPullback (x y : Z _⦋0⦌) :
    IsPullback (rightMapIncl x y) (const (obj₀Equiv.symm 0)) (endProj y) (const (X := Δ[0]) x) := by
  have w : rightMapIncl x y ≫ endProj y = const (obj₀Equiv.symm 0) ≫ const (X := Δ[0]) x := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
    rw [comp_const]
    exact (endProj_app_rightMap (x := x) f.1).2 f.2
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => { app U := ↾fun t => ⟨s.fst.app U t, (endProj_app_rightMap _).1 (by
        have := congrArg (fun F => F.app U t) s.condition
        rw [comp_const] at this
        exact this)⟩
                naturality U V φ := by
                  refine ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
                  exact NatTrans.naturality_apply s.fst φ t })
    (fun _ => rfl) (fun s => ?_) (fun s m h₁ _ => ?_))
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun t => ?_)
    apply objEquiv.injective
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_)
    exact congrArg (fun F => F.app U t) h₁

/-! ### Boundary lifting -/

section Boundary

variable {k : ℕ}

lemma face_le_boundary_iff {n : ℕ} (P : Finset (Fin (n + 1))) : face P ≤ boundary.{u} n ↔ P ≠ Finset.univ := by
  constructor
  · rintro h rfl
    obtain ⟨d, x, hx⟩ := exists_vset (Finset.univ : Finset (Fin (n + 1))) Finset.univ_nonempty
    have hmem := h _ ((mem_face_iff_vset _ _).2 hx.le)
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x).1 hmem
    have : j ∈ vset x := by rw [hx]; exact Finset.mem_univ _
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 this
    exact hj ⟨l, hl⟩
  · intro hP
    obtain ⟨j, -, hj⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.2 hP)
    refine le_trans ((face_le_face_iff _ _).2 ?_) (face_singleton_compl_le_boundary j)
    intro l hl
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl; exact hj hl

/-- The initial face `Δ[k] ⋆ ∅` lies in `∂Δ[k + 1]`. -/
lemma join_top_bot_le_boundary :
    join (⊤ : (Δ[k] : SSet.{u}).Subcomplex) (⊥ : (Δ[0] : SSet.{u}).Subcomplex) ≤ boundary (k + 1 + 0) := by
  intro U z hz
  rw [mem_boundary_iff_notMem_range (d := U.unop.len)]
  refine ⟨Fin.last _, fun ⟨l, hl⟩ => ?_⟩
  have := join_bot ⊤ ⟨z, hz⟩ l
  change ((objEquiv z).toOrderHom l).val < k + 1 at this
  have hl' := congrArg Fin.val hl
  change ((objEquiv z).toOrderHom l).val = k + 1 + 0 at hl'
  omega

/-- The joined boundary `∂Δ[k] ⋆ Δ[0]` lies in `∂Δ[k + 1]`. -/
lemma join_boundary_top_le_boundary :
    join (boundary.{u} k) (⊤ : (Δ[0] : SSet.{u}).Subcomplex) ≤ boundary (k + 1 + 0) := by
  intro U z hz
  obtain ⟨j, -, hj⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_univ_iff.2 ((face_le_boundary_iff _).1 hz.1))
  rw [mem_boundary_iff_notMem_range (d := U.unop.len)]
  refine ⟨pre 0 j, fun ⟨l, hl⟩ => hj ((mem_preSet _ _).2 ⟨l, hl⟩)⟩

/-- **`∂Δ[k + 1] = Δ[k] ∪ (∂Δ[k] ⋆ {k + 1})` and the two pieces meet in `∂Δ[k]`.** -/
lemma boundary_bicartSq : Subcomplex.BicartSq
    (join (boundary.{u} k) (⊥ : (Δ[0] : SSet.{u}).Subcomplex))
    (join (⊤ : (Δ[k] : SSet.{u}).Subcomplex) (⊥ : (Δ[0] : SSet.{u}).Subcomplex))
    (join (boundary.{u} k) (⊤ : (Δ[0] : SSet.{u}).Subcomplex)) (boundary (k + 1 + 0)) where
  sup_eq := by
    refine le_antisymm (sup_le join_top_bot_le_boundary join_boundary_top_le_boundary) ?_
    intro U z hz
    obtain ⟨v, hv⟩ := (mem_boundary_iff_notMem_range (d := U.unop.len) z).1 hz
    by_cases hvr : v.val < k + 1
    · right
      refine ⟨(face_le_boundary_iff _).2 fun e => hv ?_, le_top⟩
      have : (⟨v, hvr⟩ : Fin (k + 1)) ∈ preSet (objEquiv z) := by rw [e]; exact Finset.mem_univ _
      obtain ⟨l, hl⟩ := (mem_preSet _ _).1 this
      exact ⟨l, hl.trans (Fin.ext rfl)⟩
    · left
      refine ⟨le_top, ?_⟩
      have : sufSet (objEquiv z) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun j hj => hv ?_
        obtain ⟨l, hl⟩ := (mem_sufSet _ _).1 hj
        refine ⟨l, hl.trans (Fin.ext ?_)⟩
        have := j.2; simp only [suf]; omega
      rw [this, face_empty]
  inf_eq := by rw [join_inf_join, top_inf_eq, bot_inf_eq]

/-- The prefix inclusion `A → A ⋆ K`. -/
def preInclA {r m : ℕ} (A : (Δ[r] : SSet.{u}).Subcomplex) (K : (Δ[m] : SSet.{u}).Subcomplex) :
    (A : SSet.{u}) ⟶ (join A K : SSet.{u}) :=
  Subcomplex.lift (A.ι ≫ stdSimplex.map (preHom m)) (by
    rintro U _ ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · change face (preSet (objEquiv a.1 ≫ preHom m)) ≤ A
      refine le_trans ((face_le_face_iff _ _).2 fun i hi => ?_) (face_image_le (d := U.unop.len) a.2)
      obtain ⟨l, hl⟩ := (mem_preSet _ _).1 hi
      exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, pre_injective hl⟩
    · change face (sufSet (objEquiv a.1 ≫ preHom m)) ≤ K
      rw [sufSet_preHom, face_empty]; exact bot_le)

/-- **Prefix restriction of a transposed map is the restriction to the prefix.** -/
lemma restrictJoin_sliceProj {r m : ℕ} {A : (Δ[r] : SSet.{u}).Subcomplex} {K : (Δ[m] : SSet.{u}).Subcomplex}
    {C : SSet.{u}} {τ : (K : SSet.{u}) ⟶ C} (F : (join A K : SSet.{u}) ⟶ C) (hF : sufIncl A K ≫ F = τ) :
    restrictJoin F hF ≫ sliceProj K τ = preInclA A K ≫ F := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => ?_)
  change F.app _ ((joinMap K (objEquiv a.1) (objEquiv_mem a)).app _ ((preIncl K).app _ (objEquiv.symm (𝟙 _)))) =
    F.app U ((preInclA A K).app U a)
  congr 1
  apply Subtype.ext
  apply objEquiv.injective
  change (𝟙 _ ≫ preHom m) ≫ joinHom m (objEquiv a.1) = objEquiv a.1 ≫ preHom m
  rw [Category.id_comp, preHom_joinHom]

variable (y : Z _⦋0⦌) (b : (boundary.{u} (k + 1 + 0) : SSet.{u}) ⟶ Z)

/-- The initial face `σ̄ : Δ[k] → Z` of `b`. -/
def bInit : (Δ[k] : SSet.{u}) ⟶ Z :=
  preIncl (q := k) (⊥ : (Δ[0] : SSet.{u}).Subcomplex) ≫ Subcomplex.homOfLE join_top_bot_le_boundary ≫ b

/-- The transposed joined boundary `u : ∂Δ[k] → Z_{/y}`. -/
def bTrans (hb : sufIncl (boundary.{u} k) ⊤ ≫ Subcomplex.homOfLE join_boundary_top_le_boundary ≫ b = vtx y) :
    (boundary.{u} k : SSet.{u}) ⟶ endSlice y :=
  restrictJoin (Subcomplex.homOfLE join_boundary_top_le_boundary ≫ b) hb

/-- **`q u = σ̄|∂Δ[k]`.** -/
lemma bTrans_proj (hb : sufIncl (boundary.{u} k) ⊤ ≫ Subcomplex.homOfLE join_boundary_top_le_boundary ≫ b = vtx y) :
    bTrans y b hb ≫ endProj y = (boundary k).ι ≫ bInit b := by
  rw [bTrans, restrictJoin_sliceProj]
  rfl

instance isIso_join_top_top_ι :
    IsIso (join (⊤ : (Δ[k] : SSet.{u}).Subcomplex) (⊤ : (Δ[0] : SSet.{u}).Subcomplex)).ι := by
  have : ∀ U, IsIso ((join (⊤ : (Δ[k] : SSet.{u}).Subcomplex) (⊤ : (Δ[0] : SSet.{u}).Subcomplex)).ι.app U) :=
    fun U => (isIso_iff_bijective _).2 ⟨fun a b e => Subtype.ext e, fun z => ⟨⟨z, le_top, le_top⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

lemma last_mem_boundary : (obj₀Equiv.symm (Fin.last (k + 1 + 0)) : (Δ[k + 1 + 0] : SSet.{u}) _⦋0⦌) ∈
    (boundary.{u} (k + 1 + 0)).obj _ :=
  (mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨l, hl⟩ => by
    have := congrArg Fin.val hl
    change (Fin.last (k + 1 + 0)).val = 0 at this
    simp at this⟩

/-- **Boundary lifting**: lifts `v : Δ[k] → Z_{/y}` of `σ̄` extending `u` correspond bijectively to
extensions of `b` to `Δ[k + 1] → Z`. -/
noncomputable def boundaryLiftEquiv
    (hb : sufIncl (boundary.{u} k) ⊤ ≫ Subcomplex.homOfLE join_boundary_top_le_boundary ≫ b = vtx y) :
    {v : (Δ[k] : SSet.{u}) ⟶ endSlice y // (boundary k).ι ≫ v = bTrans y b hb ∧ v ≫ endProj y = bInit b} ≃
      {β : (Δ[k + 1 + 0] : SSet.{u}) ⟶ Z // (boundary (k + 1 + 0)).ι ≫ β = b} := by
  let T := (⊤ : (Δ[k] : SSet.{u}).Subcomplex)
  let jι := (join T (⊤ : (Δ[0] : SSet.{u}).Subcomplex)).ι
  have hβ : ∀ β : {β : (Δ[k + 1 + 0] : SSet.{u}) ⟶ Z // (boundary (k + 1 + 0)).ι ≫ β = b},
      sufIncl T ⊤ ≫ jι ≫ β.1 = vtx y := fun β => by
    calc sufIncl T ⊤ ≫ jι ≫ β.1 = sufIncl (boundary.{u} k) ⊤ ≫
          Subcomplex.homOfLE join_boundary_top_le_boundary ≫ (boundary (k + 1 + 0)).ι ≫ β.1 := rfl
      _ = vtx y := by rw [β.2, hb]
  refine
    { toFun := fun v => ⟨inv jι ≫ glue (T.ι ≫ v.1), ?_⟩
      invFun := fun β => ⟨(Subcomplex.topIso _).inv ≫ restrictJoin (jι ≫ β.1) (hβ β), ?_, ?_⟩
      left_inv := fun v => ?_
      right_inv := fun β => ?_ }
  · obtain ⟨v, hv₁, hv₂⟩ := v
    refine (boundary_bicartSq (k := k)).isPushout.hom_ext ?_ ?_
    · rw [← cancel_epi (preIncl (q := k) (⊥ : (Δ[0] : SSet.{u}).Subcomplex))]
      have e : preIncl (q := k) (⊥ : (Δ[0] : SSet.{u}).Subcomplex) ≫
          Subcomplex.homOfLE (boundary_bicartSq (k := k)).le₂₄ ≫ (boundary (k + 1 + 0)).ι ≫ inv jι =
            (Subcomplex.topIso _).inv ≫ preInclA T ⊤ := by
        rw [← cancel_mono jι, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]
        rfl
      calc preIncl ⊥ ≫ Subcomplex.homOfLE (boundary_bicartSq (k := k)).le₂₄ ≫ (boundary (k + 1 + 0)).ι ≫
            inv jι ≫ glue (T.ι ≫ v)
          = (Subcomplex.topIso _).inv ≫ preInclA T ⊤ ≫ glue (T.ι ≫ v) := by
            simp only [← Category.assoc] at e ⊢; rw [e]
        _ = (Subcomplex.topIso _).inv ≫ restrictJoin (glue (T.ι ≫ v)) (sufIncl_glue _) ≫ endProj y := by
            rw [restrictJoin_sliceProj]
        _ = v ≫ endProj y := by
            rw [restrictJoin_glue, ← Category.assoc, ← Category.assoc, Subcomplex.topIso_inv_ι, Category.id_comp]
        _ = _ := by rw [hv₂]; rfl
    · have e2 : Subcomplex.homOfLE (boundary_bicartSq (k := k)).le₃₄ ≫ (boundary (k + 1 + 0)).ι ≫ inv jι =
          Subcomplex.homOfLE (join_mono (le_top : boundary k ≤ T) le_rfl) := by
        rw [← cancel_mono jι, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rfl
      calc Subcomplex.homOfLE (boundary_bicartSq (k := k)).le₃₄ ≫ (boundary (k + 1 + 0)).ι ≫
            inv jι ≫ glue (T.ι ≫ v)
          = (Subcomplex.homOfLE (boundary_bicartSq (k := k)).le₃₄ ≫ (boundary (k + 1 + 0)).ι ≫ inv jι) ≫
              glue (T.ι ≫ v) := by simp only [Category.assoc]
        _ = Subcomplex.homOfLE (join_mono (le_top : boundary k ≤ T) le_rfl) ≫ glue (T.ι ≫ v) := by rw [e2]
        _ = Subcomplex.homOfLE join_boundary_top_le_boundary ≫ b := by
          refine eq_of_restrictJoin_eq (by rw [← Category.assoc]; exact sufIncl_glue _) hb ?_
          rw [restrictJoin_homOfLE (le_top : boundary k ≤ T) _ (sufIncl_glue _), restrictJoin_glue]
          exact hv₁
  · change Subcomplex.homOfLE (le_top : boundary k ≤ T) ≫ restrictJoin (jι ≫ β.1) (hβ β) = _
    rw [← restrictJoin_homOfLE]
    refine restrictJoin_congr ?_ _ _
    change Subcomplex.homOfLE join_boundary_top_le_boundary ≫ (boundary (k + 1 + 0)).ι ≫ β.1 = _
    rw [β.2]
  · rw [Category.assoc, restrictJoin_sliceProj]
    calc stdSimplex.map (preHom 0) ≫ β.1 = preIncl ⊥ ≫ Subcomplex.homOfLE join_top_bot_le_boundary ≫
          (boundary (k + 1 + 0)).ι ≫ β.1 := rfl
      _ = _ := by rw [β.2]; rfl
  · apply Subtype.ext
    change (Subcomplex.topIso _).inv ≫ restrictJoin (jι ≫ inv jι ≫ glue (T.ι ≫ v.1)) _ = v.1
    rw [restrictJoin_congr (IsIso.hom_inv_id_assoc jι _) _ (sufIncl_glue _), restrictJoin_glue,
      ← Category.assoc, Subcomplex.topIso_inv_ι, Category.id_comp]
  · apply Subtype.ext
    change inv jι ≫ glue (T.ι ≫ (Subcomplex.topIso _).inv ≫ restrictJoin (jι ≫ β.1) (hβ β)) = β.1
    have e : T.ι ≫ (Subcomplex.topIso _).inv = 𝟙 _ := (Subcomplex.topIso _).hom_inv_id
    rw [← Category.assoc, e, Category.id_comp, glue_restrictJoin, IsIso.inv_hom_id_assoc]

end Boundary

end OrdJoin

end StableAdams.SectionedFibrationClassification
