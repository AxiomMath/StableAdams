module

public import StableAdams.CategoryTheory.Monoidal.Cartesian.OrderedFiniteProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModel
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed-index sphere action models
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (P : GradedPermCat C) {n : ℕ} (I : Fin n → ℕ)

/-- The comparison subsets `𝒯ₙ`: (the nonzero parts of) pointed subsets of `{0, …, n}` with at
least two nonzero elements. -/
abbrev CompSub (n : ℕ) : Type := {T : Finset (Fin n) // 2 ≤ T.card}

/-- The total grade `μ_I(T) = ∑_{t ∈ T} i_t`. -/
def muI (T : Finset (Fin n)) : ℕ := ∑ t ∈ T, I t

/-- A fixed enumeration of the comparison subsets. -/
noncomputable def compEnum (n : ℕ) : Fin (Fintype.card (CompSub n)) ≃ CompSub n :=
  (Fintype.equivFin _).symm

/-- The comparison group `H_I = ∏_{T ∈ 𝒯ₙ} G_{μ_I(T)}`. -/
noncomputable abbrev HI : C := finProd _ fun k => P.G (muI I (compEnum n k).1)

/-- The singleton group `G^I = ∏ₜ G_{i_t}`. -/
noncomputable abbrev GI : C := finProd n fun t => P.G (I t)

/-- The arrow-label group `K_I = G^I × H_I`. -/
noncomputable abbrev KI : C := P.GI I ⊗ P.HI I

/-- The increasing enumeration of a subset of `{1, …, n}`. -/
noncomputable abbrev sEnum (S : Finset (Fin n)) : Fin S.card → Fin n := S.orderEmbOfFin rfl

/-- The singleton object factor `∏_{t ∈ S} X^{i_t}_s`, in increasing order. -/
noncomputable abbrev XIS (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) : C :=
  finProd S.card fun k => (P.X (I (sEnum S k))).obj s

/-- The object scheme `O_{I,S} = (∏_{t ∈ S} X^{i_t}) × H_I`. -/
noncomputable abbrev OIS (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) : C := P.XIS I s S ⊗ P.HI I

/-- The full object scheme `O_I = O_{I,{1,…,n}}`. -/
noncomputable abbrev OI (s : SimplexCategoryᵒᵖ) : C := P.OIS I s Finset.univ

section action

variable (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n))

/-- The `k`-th singleton coordinate of `O_{I,S}`. -/
noncomputable abbrev xc (k : Fin S.card) : P.OIS I s S ⟶ (P.X (I (sEnum S k))).obj s :=
  fst _ _ ≫ finπ _ k

/-- The comparison coordinates of `O_{I,S}`. -/
noncomputable abbrev cc : P.OIS I s S ⟶ P.HI I := snd _ _

/-- The singleton label `g_t` of `K_I`. -/
noncomputable abbrev gc (t : Fin n) : P.KI I ⟶ P.G (I t) := fst _ _ ≫ finπ _ t

/-- The comparison labels `h_T` of `K_I`. -/
noncomputable abbrev hc : P.KI I ⟶ P.HI I := snd _ _

/-- The factorwise right action `(x_t, c_T)(g_t, h_T) = (x_t g_t, c_T h_T)`. -/
noncomputable def actMap : P.OIS I s S ⊗ P.KI I ⟶ P.OIS I s S :=
  lift (finLift _ fun k => lift (fst _ _ ≫ P.xc I s S k) (snd _ _ ≫ P.gc I (sEnum S k)) ≫ (P.act _ s).act)
    ((fst _ _ ≫ P.cc I s S) * (snd _ _ ≫ P.hc I))

variable {s S}

@[reassoc] lemma actMap_xc {T : C} (o : T ⟶ P.OIS I s S) (g : T ⟶ P.KI I) (k : Fin S.card) :
    lift o g ≫ P.actMap I s S ≫ P.xc I s S k =
      lift (o ≫ P.xc I s S k) (g ≫ P.gc I (sEnum S k)) ≫ (P.act _ s).act := by
  simp only [actMap, xc, gc, lift_fst_assoc, finLift_π, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

@[reassoc] lemma actMap_cc {T : C} (o : T ⟶ P.OIS I s S) (g : T ⟶ P.KI I) :
    lift o g ≫ P.actMap I s S ≫ P.cc I s S = (o ≫ P.cc I s S) * (g ≫ P.hc I) := by
  simp only [actMap, cc, hc, lift_snd, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]

lemma OIS_ext {T : C} {u w : T ⟶ P.OIS I s S} (hx : ∀ k, u ≫ P.xc I s S k = w ≫ P.xc I s S k)
    (hc' : u ≫ P.cc I s S = w ≫ P.cc I s S) : u = w := by
  apply CartesianMonoidalCategory.hom_ext
  · exact finProd_ext _ fun k => by simpa only [Category.assoc] using hx k
  · exact hc'

variable (s S)

/-- The right action of `K_I` on `O_{I,S}`. -/
noncomputable def actIS : InternalRightAct (P.OIS I s S) (P.KI I) where
  act := P.actMap I s S
  act_one {T} o := by
    refine P.OIS_ext I (fun k => ?_) ?_
    · rw [Category.assoc, actMap_xc]
      have : (1 : T ⟶ P.KI I) ≫ P.gc I (sEnum S k) = 1 := by
        rw [gc, ← Category.assoc, MonObj.one_comp, one_finπ]
      rw [this, (P.act _ s).act_one]
    · rw [Category.assoc, actMap_cc, MonObj.one_comp, _root_.mul_one]
  act_mul {T} o g h := by
    refine P.OIS_ext I (fun k => ?_) ?_
    · simp only [Category.assoc, actMap_xc]
      rw [(P.act _ s).act_mul]
      congr 2
      rw [gc, ← Category.assoc, MonObj.mul_comp]
      simp only [Category.assoc]
    · simp only [Category.assoc, actMap_cc]
      rw [MonObj.mul_comp, _root_.mul_assoc]

/-- The chosen object: sphere basepoints and identity comparison elements. -/
noncomputable def ptIS : 𝟙_ C ⟶ P.OIS I s S := lift (finLift _ fun k => P.pt _ s) 1

lemma ptIS_xc (k : Fin S.card) : P.ptIS I s S ≫ P.xc I s S k = P.pt _ s := by
  simp [ptIS, xc]

lemma ptIS_cc : P.ptIS I s S ≫ P.cc I s S = 1 := by simp [ptIS, cc]

end action

section insertion

variable (s : SimplexCategoryᵒᵖ)

/-- The position of `t ∈ R` in the increasing enumeration of `R`. -/
noncomputable def idx {R : Finset (Fin n)} {t : Fin n} (h : t ∈ R) : Fin R.card :=
  (R.orderIsoOfFin rfl).symm ⟨t, h⟩

lemma sEnum_idx {R : Finset (Fin n)} {t : Fin n} (h : t ∈ R) : sEnum R (idx h) = t := by
  rw [sEnum, ← Finset.coe_orderIsoOfFin_apply, idx, OrderIso.apply_symm_apply]

lemma idx_sEnum (R : Finset (Fin n)) (j : Fin R.card) : idx (Finset.orderEmbOfFin_mem R rfl j) = j := by
  apply (R.orderEmbOfFin rfl).injective
  exact sEnum_idx _

/-- Equality transport between singleton factors. -/
noncomputable abbrev castX {t t' : Fin n} (e : t = t') : (P.X (I t)).obj s ⟶ (P.X (I t')).obj s :=
  eqToHom (congrArg (fun r => (P.X (I r)).obj s) e)

/-- The insertion `O_{I,R} ⟶ O_{I,S}` for `R ⊆ S`: omitted singleton coordinates are the sphere
basepoint sections. -/
noncomputable def ins (R S : Finset (Fin n)) : P.OIS I s R ⟶ P.OIS I s S :=
  lift (finLift _ fun k =>
      if h : sEnum S k ∈ R then P.xc I s R (idx h) ≫ P.castX I s (sEnum_idx h)
      else toUnit _ ≫ P.pt _ s)
    (P.cc I s R)

/-- The retraction `O_{I,S} ⟶ O_{I,R}` for `R ⊆ S`, projecting away the other singleton factors. -/
noncomputable def retr {R S : Finset (Fin n)} (hRS : R ⊆ S) : P.OIS I s S ⟶ P.OIS I s R :=
  lift (finLift _ fun j =>
      P.xc I s S (idx (hRS (Finset.orderEmbOfFin_mem R rfl j))) ≫
        P.castX I s (sEnum_idx (hRS (Finset.orderEmbOfFin_mem R rfl j))))
    (P.cc I s S)

lemma ins_xc_mem (R S : Finset (Fin n)) (k : Fin S.card) (h : sEnum S k ∈ R) :
    P.ins I s R S ≫ P.xc I s S k = P.xc I s R (idx h) ≫ P.castX I s (sEnum_idx h) := by
  simp only [ins, xc, lift_fst_assoc, finLift_π]
  exact dite_eq_left h

lemma ins_xc_not_mem (R S : Finset (Fin n)) (k : Fin S.card) (h : sEnum S k ∉ R) :
    P.ins I s R S ≫ P.xc I s S k = toUnit _ ≫ P.pt _ s := by
  simp only [ins, xc, lift_fst_assoc, finLift_π]
  exact dite_eq_right h

lemma xc_cast {R : Finset (Fin n)} {j j' : Fin R.card} (e : j = j') :
    P.xc I s R j ≫ P.castX I s (congrArg (sEnum R) e) = P.xc I s R j' := by
  subst e; simp

lemma retr_xc {R S : Finset (Fin n)} (hRS : R ⊆ S) (j : Fin R.card) :
    P.retr I s hRS ≫ P.xc I s R j = P.xc I s S (idx (hRS (Finset.orderEmbOfFin_mem R rfl j))) ≫
      P.castX I s (sEnum_idx (hRS (Finset.orderEmbOfFin_mem R rfl j))) := by
  simp only [retr, xc, lift_fst_assoc, finLift_π]

/-- The retraction is a left inverse of the insertion. -/
theorem ins_retr {R S : Finset (Fin n)} (hRS : R ⊆ S) : P.ins I s R S ≫ P.retr I s hRS = 𝟙 _ := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc, retr_xc, ← Category.assoc,
      ins_xc_mem (h := by rw [sEnum_idx]; exact Finset.orderEmbOfFin_mem R rfl j), Category.assoc,
      eqToHom_trans, Category.id_comp]
    have e : idx (show sEnum S (idx (hRS (Finset.orderEmbOfFin_mem R rfl j))) ∈ R by
        rw [sEnum_idx]; exact Finset.orderEmbOfFin_mem R rfl j) = j := by
      apply (R.orderEmbOfFin rfl).injective
      rw [show (R.orderEmbOfFin rfl) _ = sEnum R _ from rfl, sEnum_idx, sEnum_idx]
    exact P.xc_cast I s e
  · simp [ins, retr, cc]

end insertion

section simplicial

variable {s s' s'' : SimplexCategoryᵒᵖ} (S : Finset (Fin n))

/-- The simplicial operators of `O_{I,S}`: coordinatewise on the singleton factors and the
identity on the comparison factors. -/
noncomputable def OISmap (α : s ⟶ s') : P.OIS I s S ⟶ P.OIS I s' S :=
  lift (finLift _ fun k => P.xc I s S k ≫ (P.X (I (sEnum S k))).map α) (P.cc I s S)

@[reassoc] lemma OISmap_xc (α : s ⟶ s') (k : Fin S.card) :
    P.OISmap I S α ≫ P.xc I s' S k = P.xc I s S k ≫ (P.X (I (sEnum S k))).map α := by
  simp [OISmap, xc]

@[reassoc] lemma OISmap_cc (α : s ⟶ s') : P.OISmap I S α ≫ P.cc I s' S = P.cc I s S := by
  simp [OISmap, cc]

theorem OISmap_id : P.OISmap I S (𝟙 s) = 𝟙 _ :=
  P.OIS_ext I (fun k => by rw [OISmap_xc, (P.X _).map_id, Category.comp_id, Category.id_comp])
    (by rw [OISmap_cc, Category.id_comp])

theorem OISmap_comp (α : s ⟶ s') (β : s' ⟶ s'') :
    P.OISmap I S (α ≫ β) = P.OISmap I S α ≫ P.OISmap I S β :=
  P.OIS_ext I (fun k => by simp only [Category.assoc, OISmap_xc, OISmap_xc_assoc, Functor.map_comp])
    (by simp only [Category.assoc, OISmap_cc])

/-- The right action of `K_I` is simplicial. -/
theorem actIS_natural (α : s ⟶ s') {T : C} (o : T ⟶ P.OIS I s S) (g : T ⟶ P.KI I) :
    lift (o ≫ P.OISmap I S α) g ≫ (P.actIS I s' S).act = (lift o g ≫ (P.actIS I s S).act) ≫ P.OISmap I S α := by
  refine P.OIS_ext I (fun k => ?_) ?_
  · show (lift (o ≫ P.OISmap I S α) g ≫ P.actMap I s' S) ≫ _ = ((lift o g ≫ P.actMap I s S) ≫ _) ≫ _
    simp only [Category.assoc, actMap_xc, OISmap_xc, actMap_xc_assoc]
    have := P.act_natural _ α (o ≫ P.xc I s S k) (g ≫ P.gc I (sEnum S k))
    simpa only [Category.assoc] using this
  · show (lift (o ≫ P.OISmap I S α) g ≫ P.actMap I s' S) ≫ _ = ((lift o g ≫ P.actMap I s S) ≫ _) ≫ _
    simp only [Category.assoc, actMap_cc, OISmap_cc]

theorem ptIS_natural (α : s ⟶ s') : P.ptIS I s S ≫ P.OISmap I S α = P.ptIS I s' S :=
  P.OIS_ext I (fun k => by rw [Category.assoc, OISmap_xc, ← Category.assoc, ptIS_xc, ptIS_xc, P.pt_natural])
    (by rw [Category.assoc, OISmap_cc, ptIS_cc, ptIS_cc])

end simplicial

section nerve

variable [HasFiniteProducts C] (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n))

/-- The basepoint of the based nerve in degree `r`: the identity chain `(∗, 1, …, 1)` at the chosen
object. -/
noncomputable def nervePt (r : ℕ) : 𝟙_ C ⟶ nerveObj (P.OIS I s S) (P.KI I) r :=
  lift (P.ptIS I s S) (Pi.lift fun _ => 1)

lemma nervePt_fst (r : ℕ) : P.nervePt I s S r ≫ fst _ _ = P.ptIS I s S := lift_fst _ _

lemma nervePt_label (r : ℕ) (k : Fin r) : P.nervePt I s S r ≫ snd _ _ ≫ Pi.π _ k = 1 := by
  simp [nervePt]

end nerve

end GradedPermCat

/-! ### The three sphere systems over `Spec ℂ` -/

/-- The base `Spec ℂ`. -/
noncomputable abbrev specC : AlgebraicGeometry.Scheme.{0} := AlgebraicGeometry.Spec (.of ℂ)

/-- The fixed-index models of the `(Dʲ, GLⱼ)` system over `Spec ℂ`. -/
noncomputable abbrev fixedDGL : GradedPermCat (Over specC) := (sphereDGL specC).toGradedPermCat

/-- The fixed-index models of the `(Eʲ, Nⱼ)` system over `Spec ℂ`. -/
noncomputable abbrev fixedEN : GradedPermCat (Over specC) := (sphereEN specC).toGradedPermCat

/-- The fixed-index models of the `(Sʲ, Nⱼ)` system over `Spec ℂ`. -/
noncomputable abbrev fixedSN : GradedPermCat (Over specC) := (sphereSN specC).toGradedPermCat

end StableAdams.AlgebraicPermutativeCategories
