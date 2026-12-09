module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.CoendIsoDiagonal
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The skeletal coend filtration as subcomplexes of the diagonal

For a bisimplicial
set `E` and `n : ℕ`:

* `skelSub E n ⊆ diag E`: the simplices `z ∈ E_{r,r}` of the form `E(τ) y` with
  `τ : [r] → [m]`, `m ≤ n`, `y ∈ (E_m)_r`;
* `ιF E n : F_n E ⟶ diag E`, `[x, β] ↦ E(β) x` (`ι_ιF`), and `skelIso E n : F_n E ≅ skelSub E n`:
  every class has the normal form `[y, τ]` with `y` outer-nondegenerate and `τ` surjective
  (`ch_eq_nf`: two-step normalization by the image factorization and the Eilenberg–Zilber
  lemma, then Eilenberg–Zilber uniqueness);
* hence `ιF E n` is a monomorphism, the transition maps `F_n E ⟶ F_{n+1} E` (`skelMap`) and
  `F_n E ⟶ F_∞ E` (`skelToInf`) are monomorphisms commuting with the comparison to the diagonal.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelFilt

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag

variable (E : BisSet.{u})

/-- The outer simplicial set `E_{•, r}` at inner degree `r`. -/
abbrev col (r : SimplexCategoryᵒᵖ) : SSet.{u} := E.flip.obj r

/-- **The subcomplex `Sk_n` of the diagonal**: simplices `E(τ) y` with `τ : [r] → [m]`,
`m ≤ n`. -/
def skelSub (n : ℕ) : (diag.obj E).Subcomplex where
  obj r := {z | ∃ (m : ℕ) (_ : m ≤ n) (τ : r.unop ⟶ ⦋m⦌) (y : (E.obj (op ⦋m⦌)).obj r),
    z = (E.map τ.op).app r y}
  map {r r'} θ := by
    rintro z ⟨m, hm, τ, y, rfl⟩
    refine ⟨m, hm, θ.unop ≫ τ, (E.obj (op ⦋m⦌)).map θ y, ?_⟩
    change (E.obj r').map θ ((E.map θ).app r ((E.map τ.op).app r y)) = _
    rw [← NatTrans.naturality_apply (E.map θ) θ, ← NatTrans.naturality_apply (E.map τ.op) θ y]
    change ((E.map τ.op ≫ E.map θ).app r') _ = _
    rw [← E.map_comp]
    rfl

/-! ### Normal forms in `F_n E` -/

/-- The chart in morphism form: `(x, β) ↦ [x, β]` for `β : [r] → [j]`. -/
noncomputable abbrev ch (n j : ℕ) (hj : j ≤ n) (r : SimplexCategoryᵒᵖ)
    (x : (E.obj (op ⦋j⦌)).obj r) (β : r.unop ⟶ ⦋j⦌) : (skelF E n).obj r :=
  (chart E n j hj).app r (x, SSet.stdSimplex.objEquiv.symm β)

/-- The relation `[E(α) x, β] = [x, β α]` in morphism form. -/
lemma ch_rel {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (α : ⦋i⦌ ⟶ ⦋j⦌) (r : SimplexCategoryᵒᵖ)
    (x : (E.obj (op ⦋j⦌)).obj r) (β : r.unop ⟶ ⦋i⦌) :
    ch E n i hi r ((E.map α.op).app r x) β = ch E n j hj r x (β ≫ α) :=
  chart_rel E hi hj α r x _

/-- **Normal form.** If `(m, f, y)` is an Eilenberg–Zilber decomposition (in the outer simplicial
set `E_{•,r}`) of `E(β) x`, then `[x, β] = [y, f]` and `m ≤ j`. -/
theorem ch_eq_nf {n j : ℕ} (hj : j ≤ n) (r : SimplexCategoryᵒᵖ) (x : (E.obj (op ⦋j⦌)).obj r)
    (β : r.unop ⟶ ⦋j⦌) {m : ℕ} (f : ⦋r.unop.len⦌ ⟶ ⦋m⦌) [Epi f] (y : (col E r).nonDegenerate m)
    (hz : (E.map β.op).app r x = (E.map f.op).app r y.1) :
    ∃ hm : m ≤ j, ch E n j hj r x β = ch E n m (hm.trans hj) r y.1 f := by
  -- image factorization `β = σ ≫ δ`
  let σ := factorThruImage β
  let δ := image.ι β
  have hβ : σ ≫ δ = β := image.fac β
  have hk : (image β).len ≤ j := SimplexCategory.len_le_of_mono δ
  -- Eilenberg–Zilber for `E(δ) x`
  obtain ⟨m₁, e, he, y₁, hy₁⟩ := (col E r).exists_nonDegenerate (n := (image β).len)
    ((E.map δ.op).app r x)
  have hm₁ : m₁ ≤ (image β).len := SimplexCategory.len_le_of_epi e
  have h1 : ch E n j hj r x β = ch E n m₁ ((hm₁.trans hk).trans hj) r y₁.1 (σ ≫ e) := by
    have e1 : ch E n j hj r x β = ch E n j hj r x (σ ≫ δ) := by rw [hβ]
    rw [e1, ← ch_rel E (hk.trans hj) hj δ r x σ]
    rw [hy₁]
    exact ch_rel E (hk.trans hj) ((hm₁.trans hk).trans hj) e r y₁.1 σ
  have hz₁ : (E.map β.op).app r x = (E.map (σ ≫ e).op).app r y₁.1 := by
    have e1 : (E.map β.op).app r x = (E.map (σ ≫ δ).op).app r x := by rw [hβ]
    rw [e1]
    change (E.map (δ.op ≫ σ.op)).app r x = (E.map (e.op ≫ σ.op)).app r y₁.1
    rw [E.map_comp, E.map_comp]
    change (E.map σ.op).app r ((E.map δ.op).app r x) = (E.map σ.op).app r ((E.map e.op).app r y₁.1)
    rw [hy₁]
    rfl
  have : Epi (σ ≫ e) := epi_comp _ _
  have hz' : (col E r).map f.op y.1 = (col E r).map (σ ≫ e).op y₁.1 := hz.symm.trans hz₁
  obtain rfl := (col E r).unique_nonDegenerate_dim (n := r.unop.len) _ f y rfl (σ ≫ e) y₁ hz'
  obtain rfl := (col E r).unique_nonDegenerate_map (n := r.unop.len) _ f y rfl (σ ≫ e) y₁ hz'
  obtain rfl := (col E r).unique_nonDegenerate_simplex (n := r.unop.len) _ (σ ≫ e) y rfl (σ ≫ e) y₁ hz'
  exact ⟨hm₁.trans hk, h1⟩

/-! ### `F_n E ≅ Sk_n` -/

lemma diag_map_E {r r' : SimplexCategoryᵒᵖ} (θ : r ⟶ r') {m : ℕ} (f : r.unop ⟶ ⦋m⦌)
    (y : (E.obj (op ⦋m⦌)).obj r) :
    (E.obj r').map θ ((E.map θ).app r ((E.map f.op).app r y)) =
      (E.map (θ.unop ≫ f).op).app r' ((E.obj (op ⦋m⦌)).map θ y) := by
  rw [← NatTrans.naturality_apply (E.map θ) θ, ← NatTrans.naturality_apply (E.map f.op) θ y]
  change ((E.map f.op ≫ E.map θ).app r') _ = _
  rw [← E.map_comp]
  rfl

/-- An Eilenberg–Zilber decomposition in the outer simplicial set `E_{•,r}`. -/
structure EZ (r : SimplexCategoryᵒᵖ) (z : (E.obj r).obj r) where
  /-- the dimension -/
  m : ℕ
  /-- the degeneracy -/
  f : ⦋r.unop.len⦌ ⟶ ⦋m⦌
  epi : Epi f
  /-- the nondegenerate simplex -/
  y : (col E r).nonDegenerate m
  eq : z = (E.map f.op).app r y.1

/-- The chosen decomposition. -/
noncomputable def ez (r : SimplexCategoryᵒᵖ) (z : (E.obj r).obj r) : EZ E r z := by
  have h := (col E r).exists_nonDegenerate (n := r.unop.len) z
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose_spec⟩

lemma ez_le {n : ℕ} {r : SimplexCategoryᵒᵖ} {z : (E.obj r).obj r} (hz : z ∈ (skelSub E n).obj r) :
    (ez E r z).m ≤ n := by
  obtain ⟨m', hm', τ, y', hz'⟩ := hz
  have := (ez E r z).epi
  obtain ⟨h, -⟩ := ch_eq_nf E hm' r y' τ (ez E r z).f (ez E r z).y (hz'.symm.trans (ez E r z).eq)
  exact h.trans hm'

/-- The chart into `Sk_n`. -/
def compS (n : ℕ) (j : SimplexCategory.Truncated n) :
    E.obj (op j.obj) ⊗ SSet.stdSimplex.obj j.obj ⟶ (skelSub E n).toSSet :=
  SSet.Subcomplex.lift (comp E j.obj) (by
    rintro r _ ⟨⟨x, β⟩, rfl⟩
    exact ⟨j.obj.len, j.property, SSet.stdSimplex.objEquiv β, x, rfl⟩)

/-- `F_n E ⟶ Sk_n`, `[x, β] ↦ E(β) x`. -/
noncomputable def toSkel (n : ℕ) : skelF E n ⟶ (skelSub E n).toSSet :=
  coend.desc (compS E n) fun i j g => by
    rw [← cancel_mono (skelSub E n).ι]
    simp only [Category.assoc, compS, SSet.Subcomplex.lift_ι]
    exact comp_cowedge E g.hom

lemma ι_toSkel (n : ℕ) (j : SimplexCategory.Truncated n) :
    coend.ι (skelDiag E n) j ≫ toSkel E n = compS E n j :=
  coend.ι_desc (F := skelDiag E n) _ _ j

lemma toSkel_ch (n j : ℕ) (hj : j ≤ n) (r : SimplexCategoryᵒᵖ) (x : (E.obj (op ⦋j⦌)).obj r)
    (β : r.unop ⟶ ⦋j⦌) : ((toSkel E n).app r (ch E n j hj r x β)).1 = (E.map β.op).app r x := by
  change ((coend.ι (skelDiag E n) ⟨⦋j⦌, hj⟩ ≫ toSkel E n).app r
    (x, SSet.stdSimplex.objEquiv.symm β)).1 = _
  rw [ι_toSkel]
  rfl

lemma fromSkel_nat (n : ℕ) {r r' : SimplexCategoryᵒᵖ} (θ : r ⟶ r')
    (z : (skelSub E n).toSSet.obj r) :
    ch E n (ez E r' ((skelSub E n).toSSet.map θ z).1).m (ez_le E ((skelSub E n).toSSet.map θ z).2)
        r' (ez E r' ((skelSub E n).toSSet.map θ z).1).y.1
        (ez E r' ((skelSub E n).toSSet.map θ z).1).f =
      (skelF E n).map θ (ch E n (ez E r z.1).m (ez_le E z.2) r (ez E r z.1).y.1
        (ez E r z.1).f) := by
  have hnat : (chart E n (ez E r z.1).m (ez_le E z.2)).app r'
      ((E.obj (op ⦋(ez E r z.1).m⦌) ⊗ Δ[(ez E r z.1).m]).map θ
        ((ez E r z.1).y.1, SSet.stdSimplex.objEquiv.symm (ez E r z.1).f)) =
      (skelF E n).map θ ((chart E n (ez E r z.1).m (ez_le E z.2)).app r
        ((ez E r z.1).y.1, SSet.stdSimplex.objEquiv.symm (ez E r z.1).f)) :=
    NatTrans.naturality_apply _ _ _
  refine Eq.trans ?_ hnat
  change _ = ch E n (ez E r z.1).m (ez_le E z.2) r' ((E.obj _).map θ (ez E r z.1).y.1)
    (θ.unop ≫ (ez E r z.1).f)
  have := (ez E r' ((skelSub E n).toSSet.map θ z).1).epi
  obtain ⟨_, h⟩ := ch_eq_nf E (ez_le E z.2) r' ((E.obj _).map θ (ez E r z.1).y.1)
    (θ.unop ≫ (ez E r z.1).f) (ez E r' ((skelSub E n).toSSet.map θ z).1).f
    (ez E r' ((skelSub E n).toSSet.map θ z).1).y (by
      rw [← (ez E r' ((skelSub E n).toSSet.map θ z).1).eq]
      change _ = (E.obj r').map θ ((E.map θ).app r z.1)
      conv_rhs => rw [(ez E r z.1).eq]
      exact (diag_map_E E θ _ _).symm)
  exact h.symm

/-- `Sk_n ⟶ F_n E`, `z ↦ [y, f]` for the Eilenberg–Zilber decomposition `z = E(f) y`. -/
noncomputable def fromSkel (n : ℕ) : (skelSub E n).toSSet ⟶ skelF E n where
  app r := TypeCat.ofHom fun z =>
    ch E n (ez E r z.1).m (ez_le E z.2) r (ez E r z.1).y.1 (ez E r z.1).f
  naturality {r r'} θ := by
    ext z
    exact fromSkel_nat E n θ z

lemma fromSkel_toSkel (n : ℕ) : fromSkel E n ≫ toSkel E n = 𝟙 _ := by
  ext r z
  apply Subtype.ext
  change ((toSkel E n).app r (ch E n _ _ r _ _)).1 = z.1
  rw [toSkel_ch]
  exact (ez E r z.1).eq.symm

lemma toSkel_fromSkel (n : ℕ) : toSkel E n ≫ fromSkel E n = 𝟙 _ := by
  refine coend.hom_ext (F := skelDiag E n) fun j => ?_
  erw [Category.comp_id, ← Category.assoc, ι_toSkel]
  ext r ⟨x, b⟩
  obtain ⟨β, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
  change ch E n _ _ r _ _ = ch E n j.obj.len j.property r x β
  have := (ez E r ((E.map β.op).app r x)).epi
  obtain ⟨_, h⟩ := ch_eq_nf E j.property r x β (ez E r ((E.map β.op).app r x)).f
    (ez E r ((E.map β.op).app r x)).y (ez E r ((E.map β.op).app r x)).eq
  exact h.symm

/-- **`F_n E ≅ Sk_n E`.** -/
noncomputable def skelIso (n : ℕ) : skelF E n ≅ (skelSub E n).toSSet where
  hom := toSkel E n
  inv := fromSkel E n
  hom_inv_id := toSkel_fromSkel E n
  inv_hom_id := fromSkel_toSkel E n

/-- **The comparison `F_n E ⟶ diag E`**, `[x, β] ↦ E(β) x`, a monomorphism. -/
noncomputable def ιF (n : ℕ) : skelF E n ⟶ diag.obj E := toSkel E n ≫ (skelSub E n).ι

instance mono_ιF (n : ℕ) : Mono (ιF E n) := by
  unfold ιF
  have : IsIso (toSkel E n) := (skelIso E n).isIso_hom
  infer_instance

lemma ι_ιF (n : ℕ) (j : SimplexCategory.Truncated n) :
    coend.ι (skelDiag E n) j ≫ ιF E n = comp E j.obj := by
  erw [ιF, ← Category.assoc, ι_toSkel]; rfl

lemma range_ιF (n : ℕ) : SSet.Subcomplex.range (ιF E n) = skelSub E n := by
  have : IsIso (toSkel E n) := (skelIso E n).isIso_hom
  unfold ιF
  rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top]
  ext r z
  constructor
  · rintro ⟨w, rfl⟩; exact w.2
  · intro hz; exact ⟨⟨z, hz⟩, rfl⟩

/-! ### The mono sequence and its colimit -/

/-- The transition `F_n E ⟶ F_{n+1} E` induced by the inclusion of truncations. -/
noncomputable def skelMap (n : ℕ) : skelF E n ⟶ skelF E (n + 1) :=
  coend.desc (fun j => coend.ι (skelDiag E (n + 1)) ⟨j.obj, j.property.trans (Nat.le_succ n)⟩)
    fun i j g => coend.condition (skelDiag E (n + 1)) (i := ⟨i.obj, i.property.trans (Nat.le_succ n)⟩)
      (j := ⟨j.obj, j.property.trans (Nat.le_succ n)⟩) (ObjectProperty.homMk g.hom)

lemma ι_skelMap (n : ℕ) (j : SimplexCategory.Truncated n) :
    coend.ι (skelDiag E n) j ≫ skelMap E n =
      coend.ι (skelDiag E (n + 1)) ⟨j.obj, j.property.trans (Nat.le_succ n)⟩ :=
  coend.ι_desc (F := skelDiag E n) _ _ j

lemma skelMap_ιF (n : ℕ) : skelMap E n ≫ ιF E (n + 1) = ιF E n := by
  refine coend.hom_ext (F := skelDiag E n) fun j => ?_
  erw [← Category.assoc, ι_skelMap, ι_ιF, ι_ιF]

/-- **The transitions are monomorphisms.** -/
instance mono_skelMap (n : ℕ) : Mono (skelMap E n) := by
  have : Mono (skelMap E n ≫ ιF E (n + 1)) := by rw [skelMap_ιF]; infer_instance
  exact mono_of_mono _ (ιF E (n + 1))

/-- `F_n E ⟶ F_∞ E`. -/
noncomputable def skelToInf (n : ℕ) : skelF E n ⟶ skelFInf E :=
  coend.desc (fun j => coend.ι (skelDiagInf E) j.obj)
    fun i j g => coend.condition (skelDiagInf E) (i := i.obj) (j := j.obj) g.hom

lemma ι_skelToInf (n : ℕ) (j : SimplexCategory.Truncated n) :
    coend.ι (skelDiag E n) j ≫ skelToInf E n = coend.ι (skelDiagInf E) j.obj :=
  coend.ι_desc (F := skelDiag E n) _ _ j

lemma skelToInf_toDiag (n : ℕ) : skelToInf E n ≫ toDiag E = ιF E n := by
  refine coend.hom_ext (F := skelDiag E n) fun j => ?_
  erw [← Category.assoc, ι_skelToInf, ι_toDiag, ι_ιF]

/-- **`F_n E ⟶ F_∞ E` is a monomorphism.** -/
instance mono_skelToInf (n : ℕ) : Mono (skelToInf E n) := by
  have : Mono (skelToInf E n ≫ toDiag E) := by rw [skelToInf_toDiag]; infer_instance
  exact mono_of_mono _ (toDiag E)

lemma skelMap_skelToInf (n : ℕ) : skelMap E n ≫ skelToInf E (n + 1) = skelToInf E n := by
  have : IsIso (toDiag E) := (skelFInfIso E).isIso_hom
  rw [← cancel_mono (toDiag E), Category.assoc, skelToInf_toDiag, skelToInf_toDiag,
    skelMap_ιF]

/-- **The sequence** `F_0 E ⟶ F_1 E ⟶ ⋯`. -/
noncomputable def skelSeq : ℕ ⥤ SSet.{u} := Functor.ofSequence (skelMap E)

/-- The cocone `F_n E ⟶ F_∞ E`. -/
noncomputable def skelCocone : Cocone (skelSeq E) where
  pt := skelFInf E
  ι := NatTrans.ofSequence (fun n => skelToInf E n) fun n => by
    simp only [skelSeq, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_obj,
      Functor.const_obj_map]
    exact (skelMap_skelToInf E n).trans (Category.comp_id _).symm

lemma skelSeq_map_comp_ιF {i k : ℕ} (f : i ⟶ k) : (skelSeq E).map f ≫ ιF E k = ιF E i := by
  have h := (skelCocone E).w f
  change (skelSeq E).map f ≫ skelToInf E k = skelToInf E i at h
  rw [← skelToInf_toDiag, ← skelToInf_toDiag]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toDiag E) h)

lemma toDiag_injective (r : SimplexCategoryᵒᵖ) : Function.Injective ((toDiag E).app r) := by
  rw [← mono_iff_injective]
  have : IsIso (toDiag E) := (skelFInfIso E).isIso_hom
  infer_instance

/-- **`F_∞ E = colim_n F_n E`.** -/
noncomputable def skelColimit : IsColimit (skelCocone E) :=
  evaluationJointlyReflectsColimits _ fun r => by
    refine Types.FilteredColimit.isColimitOf _ _ (fun x => ?_) (fun i k xi xk h => ?_)
    · -- every simplex of `F_∞` comes from `F_{r}`
      have hz : (toDiag E).app r x ∈ (skelSub E r.unop.len).obj r :=
        ⟨r.unop.len, le_rfl, 𝟙 _, (toDiag E).app r x, by
          change _ = (E.map (𝟙 r)).app r _
          rw [E.map_id]; rfl⟩
      rw [← range_ιF] at hz
      obtain ⟨w, hw⟩ := hz
      refine ⟨r.unop.len, w, toDiag_injective E r ?_⟩
      change _ = ((skelToInf E _ ≫ toDiag E).app r) w
      rw [skelToInf_toDiag]
      exact hw.symm
    · refine ⟨max i k, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
      have hi : Mono (ιF E (max i k)) := inferInstance
      rw [NatTrans.mono_iff_mono_app] at hi
      have := hi r
      rw [mono_iff_injective] at this
      apply this
      change ((skelSeq E).map _ ≫ ιF E _).app r xi = ((skelSeq E).map _ ≫ ιF E _).app r xk
      rw [skelSeq_map_comp_ιF, skelSeq_map_comp_ιF]
      change (skelToInf E i).app r xi = (skelToInf E k).app r xk at h
      rw [← skelToInf_toDiag, ← skelToInf_toDiag]
      exact congrArg ((toDiag E).app r) h

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelFilt
