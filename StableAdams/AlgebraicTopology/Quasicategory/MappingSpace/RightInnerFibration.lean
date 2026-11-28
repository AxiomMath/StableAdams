module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.RelativeMonoLifting
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.VertexSlice
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Slice.JoinIdentification
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightKan

@[expose] public section

/-!
# Right mapping spaces along an inner fibration

For an inner fibration `p : E → B` and vertices `x, y` of `E`, the actual map
`Map^R_E(x, y) → Map^R_B(px, py)` (postcomposition with `p`) is a base change of the relative slice
map `q : E_{/y} → E ×_B B_{/py}`. Hence it is a right fibration, it lifts every boundary when `p` does,
right mapping spaces of quasicategories are Kan, and for quasicategories the mapping map is a Kan
fibration.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex

variable {Z : SSet.{u}}

/-- **The right mapping space relative to a suffix vertex map `τ`**. -/
def rmap (τ : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Z) (x : Z _⦋0⦌) : SSet.{u} where
  obj U := {f : (slice ⊤ τ).obj U // preIncl (q := U.unop.len) _ ≫ f.1 = const x}
  map {U V} φ := ↾fun f => ⟨(slice ⊤ τ).map φ f.1, by
    change preIncl _ ≫ jMap _ φ.unop ≫ f.1.1 = const x
    rw [← Category.assoc, ← map_preIncl, Category.assoc, f.2, comp_const]⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    exact congrArg (fun F => F f.1) ((slice ⊤ τ).map_id U)
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    exact congrArg (fun F => F f.1) ((slice ⊤ τ).map_comp φ ψ)

lemma rmap_eq (x y : Z _⦋0⦌) : rmap (vtx y) x = rightMap x y := rfl

/-- The inclusion `rmap τ x → Z_{/τ}`. -/
def rmapIncl (τ : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Z) (x : Z _⦋0⦌) :
    rmap τ x ⟶ slice ⊤ τ where
  app _ := ↾fun f => f.1
  naturality _ _ _ := rfl

lemma rmap_congr {τ τ' : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Z} (e : τ = τ') (x : Z _⦋0⦌) :
    rmap τ x = rmap τ' x := by rw [e]

variable {E B : SSet.{u}} (p : E ⟶ B) (τ : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E) (x : E _⦋0⦌)

/-- **The mapping map** `Map^R_E(x, y) → Map^R_B(px, py)`: postcomposition with `p`. -/
def mm : rmap τ x ⟶ rmap (τ ≫ p) (p.app _ x) where
  app U := ↾fun f => ⟨(slicePost ⊤ τ p).app U f.1, by
    change preIncl _ ≫ f.1.1 ≫ p = const (p.app _ x)
    rw [← Category.assoc, f.2, SSet.const_comp]⟩
  naturality _ _ _ := rfl

lemma bot_le_top : (⊥ : (Δ[0] : SSet.{u}).Subcomplex) ≤ ⊤ := bot_le

/-- The constant `x` element of `E_{/∅}`. -/
def cstBot (U : SimplexCategoryᵒᵖ) :
    (slice (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (Subcomplex.homOfLE bot_le_top ≫ τ)).obj U :=
  ⟨const x, by
    ext V a
    exact absurd a.2 (Set.notMem_empty _)⟩

/-- `Map^R_B(px, py) → E ×_B B_{/py}`, `s ↦ (x, s)`. -/
def jj : rmap (τ ≫ p) (p.app _ x) ⟶ relPullback p bot_le_top τ where
  app U := ↾fun s => ⟨(cstBot τ x U, s.1), by
    apply Subtype.ext
    change const x ≫ p = Subcomplex.homOfLE (join_mono le_rfl bot_le_top) ≫ s.1.1
    rw [SSet.const_comp]
    rw [← cancel_epi (preIncl (q := U.unop.len) (⊥ : (Δ[0] : SSet.{u}).Subcomplex))]
    rw [comp_const]
    exact s.2.symm⟩
  naturality U V φ := by
    ext s
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    exact (comp_const _ _).symm

/-- **The mapping map is a base change of the relative slice map.** -/
theorem mm_isPullback : IsPullback (rmapIncl τ x) (mm p τ x) (relQ p bot_le_top τ) (jj p τ x) := by
  have w : rmapIncl τ x ≫ relQ p bot_le_top τ = mm p τ x ≫ jj p τ x := by
    ext U f
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change Subcomplex.homOfLE (join_mono le_rfl bot_le_top) ≫ f.1.1 = const x
    rw [← cancel_epi (preIncl (q := U.unop.len) (⊥ : (Δ[0] : SSet.{u}).Subcomplex)), comp_const]
    exact f.2
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => { app U := ↾fun t => ⟨s.fst.app U t, by
        have e := congrArg (fun F => ((F.app U t).1.1).1) s.condition
        change Subcomplex.homOfLE (join_mono le_rfl bot_le_top) ≫ (s.fst.app U t).1 = const x at e
        rw [← cancel_epi (preIncl (q := U.unop.len) (⊥ : (Δ[0] : SSet.{u}).Subcomplex)), comp_const] at e
        exact e⟩
                naturality U V φ := by
                  refine ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
                  exact NatTrans.naturality_apply s.fst φ t })
    (fun _ => rfl) (fun s => ?_) (fun s m h₁ _ => ?_))
  · ext U t
    apply Subtype.ext
    have e := congrArg (fun F => ((F.app U t).1.2)) s.condition
    exact e
  · ext U t
    apply Subtype.ext
    exact congrArg (fun F => F.app U t) h₁

/-! ### Consequences -/

/-- **For an inner fibration, the mapping map is a right fibration.** -/
theorem mm_rightFibration [InnerFibration p] : rightFibrations (mm p τ x) :=
  rightFibrations_closure.2.1.of_isPullback (mm_isPullback p τ x) (relQ_rightFibration p bot_le_top τ)

lemma gDom_boundary (n : ℕ) :
    gDom (boundary.{u} n) (⊤ : (Δ[0] : SSet.{u}).Subcomplex) ⊥ = boundary (n + 1 + 0) := by
  rw [gDom, sup_comm]
  exact (boundary_bicartSq (k := n)).sup_eq

/-- `(∂Δ[n] ⋆ Δ[0]) ∪ Δ[n] ↪ Δ[n] ⋆ Δ[0]` is the boundary inclusion of `Δ[n + 1]`. -/
noncomputable def gDomBoundaryArrowIso (n : ℕ) :
    Arrow.mk (Subcomplex.homOfLE (gDom_le (boundary.{u} n) (⊤ : (Δ[0] : SSet.{u}).Subcomplex) bot_le_top)) ≅
      Arrow.mk (boundary.{u} (n + 1 + 0)).ι :=
  Arrow.isoMk (Subcomplex.eqToIso (gDom_boundary n))
    (asIso (join (⊤ : (Δ[n] : SSet.{u}).Subcomplex) (⊤ : (Δ[0] : SSet.{u}).Subcomplex)).ι) rfl

/-- **If `p` lifts every boundary, so does the mapping map.** -/
theorem mm_boundary (hp : ∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι p) (n : ℕ) :
    HasLiftingProperty (boundary.{u} n).ι (mm p τ x) := by
  let P : MorphismProperty SSet.{u} := (MorphismProperty.ofHoms fun _ : Unit => (boundary.{u} n).ι).rlp
  have hq : P (relQ p bot_le_top τ) := by
    rintro _ _ _ ⟨⟩
    refine relQ_hasLiftingProperty_gen p bot_le_top τ (boundary n) ?_
    rw [HasLiftingProperty.iff_of_arrow_iso_left (gDomBoundaryArrowIso n)]
    exact hp _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (mm_isPullback p τ x) hq _
    (MorphismProperty.ofHoms.mk ())

lemma endProj_app_rightMap' {U : SimplexCategoryᵒᵖ} (f : (slice ⊤ τ).obj U) :
    (sliceProj ⊤ τ).app U f = E.map (U.unop.const _ 0).op x ↔ preIncl (q := U.unop.len) _ ≫ f.1 = const x := by
  rw [sliceProj_app, ← const_eq_yonedaEquiv (U := op ⦋U.unop.len⦌), yonedaEquiv.apply_eq_iff_eq]

/-- `rmap τ x → Δ[0]` is the base change of the prefix projection along `x`. -/
theorem rmap_isPullback : IsPullback (rmapIncl τ x) (const (obj₀Equiv.symm 0)) (sliceProj ⊤ τ) (const (X := Δ[0]) x) := by
  have w : rmapIncl τ x ≫ sliceProj ⊤ τ = const (obj₀Equiv.symm 0) ≫ const (X := Δ[0]) x := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
    rw [comp_const]
    exact (endProj_app_rightMap' τ x f.1).2 f.2
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => { app U := ↾fun t => ⟨s.fst.app U t, (endProj_app_rightMap' τ x _).1 (by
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

/-- **Right mapping spaces of a quasicategory are Kan.** -/
theorem rmap_kanComplex [Quasicategory E] : KanComplex (rmap τ x) := by
  apply kanComplex_of_rightKan
  have h1 : rightFibrations (const (X := rmap τ x) (obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)) :=
    rightFibrations_closure.2.1.of_isPullback (rmap_isPullback τ x) (sliceProj_rightFibration τ)
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    ⟨⟨terminal.from _ ≫ const (obj₀Equiv.symm 0), by
      ext U a, terminal.hom_ext _ _⟩⟩
  have h2 : rightFibrations (terminal.from (Δ[0] : SSet.{u})) := rightFibrations_of_isIso _
  have h := rightFibrations_closure.1.comp_mem _ _ h1 h2
  rwa [show const (X := rmap τ x) (obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) ≫ terminal.from _ =
    terminal.from _ from terminal.hom_ext _ _] at h

open SSet.modelCategoryQuillen in
/-- **For an inner fibration of quasicategories, the mapping map is a Kan fibration.** -/
theorem mm_fibration [InnerFibration p] [Quasicategory B] : Fibration (mm p τ x) := by
  have : Quasicategory E := quasicategory_of_innerFibration p
  have := rmap_kanComplex τ x
  have := rmap_kanComplex (τ ≫ p) (p.app _ x)
  exact fibration_of_rightFibration _ (mm_rightFibration p τ x)

lemma vtx_comp (y : E _⦋0⦌) : vtx y ≫ p = vtx (p.app _ y) := by
  unfold vtx
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- **The actual mapping map** `Map^R_E(x, y) → Map^R_B(px, py)`. -/
noncomputable def mapR (x y : E _⦋0⦌) : rightMap x y ⟶ rightMap (p.app _ x) (p.app _ y) :=
  mm p (vtx y) x ≫ eqToHom (rmap_congr (vtx_comp p y) (p.app _ x))

lemma mapR_val (x y : E _⦋0⦌) {U : SimplexCategoryᵒᵖ} (f : (rightMap x y).obj U) :
    ((mapR p x y).app U f).1.1 = f.1.1 ≫ p := by
  unfold mapR
  have key : ∀ (τ' : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B) (e : vtx y ≫ p = τ')
      (g : (rmap (vtx y ≫ p) (p.app _ x)).obj U),
      ((eqToHom (rmap_congr e (p.app _ x))).app U g).1.1 = g.1.1 := by
    intro τ' e g
    subst e
    rfl
  change ((eqToHom (rmap_congr (vtx_comp p y) (p.app _ x))).app U ((mm p (vtx y) x).app U f)).1.1 = _
  exact key _ (vtx_comp p y) _

open SSet.modelCategoryQuillen in
/-- **Right mapping spaces along an inner fibration** (assembled): for an inner fibration
`p : E → B` and vertices `x, y`, the actual map `Map^R_E(x, y) → Map^R_B(px, py)` (postcomposition
with `p`) is a right fibration; when `B` is a quasicategory it is a Kan fibration between Kan
complexes; if `p` lifts every boundary, so does it; and the right mapping spaces of a quasicategory
are Kan. -/
theorem inner_fibration_right_mapping_lifting [InnerFibration p] (x y : E _⦋0⦌) :
    (∀ {U : SimplexCategoryᵒᵖ} (f : (rightMap x y).obj U), ((mapR p x y).app U f).1.1 = f.1.1 ≫ p) ∧
    rightFibrations (mapR p x y) ∧
    ([Quasicategory B] → Fibration (mapR p x y) ∧ KanComplex (rightMap x y) ∧
      KanComplex (rightMap (p.app _ x) (p.app _ y))) ∧
    ((∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι p) → ∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι (mapR p x y)) := by
  refine ⟨fun f => mapR_val p x y f, ?_, ?_, fun hp n => ?_⟩
  · exact rightFibrations_closure.1.comp_mem _ _ (mm_rightFibration p (vtx y) x)
      (rightFibrations_of_isIso (eqToHom (rmap_congr (vtx_comp p y) (p.app _ x))))
  · intro _
    have : Quasicategory E := quasicategory_of_innerFibration p
    have h1 := rmap_kanComplex (vtx y) x
    have h2 := rmap_kanComplex (vtx (p.app _ y)) (p.app _ x)
    refine ⟨?_, h1, h2⟩
    have h3 := mm_fibration p (vtx y) x
    rw [HomotopicalAlgebra.fibration_iff] at h3 ⊢
    exact (fibrations SSet.{u}).comp_mem _ _ h3 ((fibrations SSet.{u}).of_isIso (eqToHom (rmap_congr (vtx_comp p y) (p.app _ x))))
  · let P : MorphismProperty SSet.{u} := (MorphismProperty.ofHoms fun _ : Unit => (boundary.{u} n).ι).rlp
    have h3 : P (mm p (vtx y) x) := by
      rintro _ _ _ ⟨⟩
      exact mm_boundary p (vtx y) x hp n
    have h4 : P (mapR p x y) := P.comp_mem _ _ h3 (MorphismProperty.rlp_of_isIso _ (eqToHom (rmap_congr (vtx_comp p y) (p.app _ x))))
    exact h4 _ (MorphismProperty.ofHoms.mk ())

/-! ### Right mapping spaces of pullbacks -/

section Pullback

variable {E₁ E₂ : SSet.{u}} (p₁ : E₁ ⟶ B) (p₂ : E₂ ⟶ B)

/-- Pairs of simplices of the factor right mapping spaces over the same simplex of `B`. -/
abbrev PairT (x y : (pullback p₁ p₂) _⦋0⦌) (U : SimplexCategoryᵒᵖ) : Type u :=
  {pr : (rightMap ((pullback.fst p₁ p₂).app _ x) ((pullback.fst p₁ p₂).app _ y)).obj U ×
      (rightMap ((pullback.snd p₁ p₂).app _ x) ((pullback.snd p₁ p₂).app _ y)).obj U //
    pr.1.1.1 ≫ p₁ = pr.2.1.1 ≫ p₂}

/-- The pairing map. -/
noncomputable def pairInv (x y : (pullback p₁ p₂) _⦋0⦌) (U : SimplexCategoryᵒᵖ) (pr : PairT p₁ p₂ x y U) :
    (rightMap x y).obj U :=
  ⟨⟨pullback.lift pr.1.1.1.1 pr.1.2.1.1 pr.2, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pr.1.1.1.2, vtx_comp]
      · rw [Category.assoc, pullback.lift_snd, pr.1.2.1.2, vtx_comp]⟩, by
    apply pullback.hom_ext
    · change (preIncl _ ≫ pullback.lift pr.1.1.1.1 pr.1.2.1.1 pr.2) ≫ pullback.fst p₁ p₂ = _
      rw [Category.assoc, pullback.lift_fst, pr.1.1.2, SSet.const_comp]
    · change (preIncl _ ≫ pullback.lift pr.1.1.1.1 pr.1.2.1.1 pr.2) ≫ pullback.snd p₁ p₂ = _
      rw [Category.assoc, pullback.lift_snd, pr.1.2.2, SSet.const_comp]⟩

lemma pairInv_val (x y : (pullback p₁ p₂) _⦋0⦌) (U : SimplexCategoryᵒᵖ) (pr : PairT p₁ p₂ x y U) :
    (pairInv p₁ p₂ x y U pr).1.1 = pullback.lift pr.1.1.1.1 pr.1.2.1.1 pr.2 := rfl

end Pullback

end OrdJoin

end StableAdams.SectionedFibrationClassification
