module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.PointCategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.RankDecomposition
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed-rank points of the all-rank action category

For a test object `T` over `B`, a map `y : T ⟶ Xʳ` gives the rank-`r` object point `rkO r y` of the
category of `T`-points, and a map `z : T ⟶ Xʳ × Gʳ` gives a rank-`r` arrow point. Source, target and
identity of rank-`r` arrows are the projection, the action and the unit section. Tensor products and
the unit are computed rankwise. Rank rigidity: an arrow whose source has rank `r` has rank `r`. Thus
arrows out of a rank-`r` object point `rkO r y` are exactly the maps `T ⟶ Gʳ`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B}

/-- The rank-`r` object point of a map `T ⟶ Xʳ`. -/
noncomputable abbrev rkO (r : ℕ) (y : T ⟶ P.Xs s r) : P.PtO s T.hom :=
  ⟨y.left ≫ P.ιO s r, by rw [Category.assoc, ι_pO]; exact Over.w y⟩

/-- The rank-`r` arrow point of a map `T ⟶ Xʳ × Gʳ`. -/
noncomputable abbrev rkM (r : ℕ) (z : T ⟶ P.Ms s r) : P.PtM s T.hom :=
  ⟨z.left ≫ P.ιM s r, by rw [Category.assoc, ι_pM]; exact Over.w z⟩

variable {r : ℕ}

lemma src_rkM (z : T ⟶ P.Ms s r) : srcW (rkM r z) = rkO r (z ≫ fst _ _) := Subtype.ext (by
  show (z.left ≫ P.ιM s r) ≫ P.srcT s = (z ≫ fst _ _).left ≫ P.ιO s r
  rw [Category.assoc, ι_srcT, Over.comp_left, Category.assoc])

lemma tgt_rkM (z : T ⟶ P.Ms s r) : tgtW (rkM r z) = rkO r (z ≫ (P.act r s).act) := Subtype.ext (by
  show (z.left ≫ P.ιM s r) ≫ P.tgtT s = (z ≫ (P.act r s).act).left ≫ P.ιO s r
  rw [Category.assoc, ι_tgtT, Over.comp_left, Category.assoc])

lemma ident_rkO (y : T ⟶ P.Xs s r) : identW (rkO r y) = rkM r (lift y 1) := Subtype.ext (by
  show (y.left ≫ P.ιO s r) ≫ P.identT s = (lift y 1).left ≫ P.ιM s r
  rw [Category.assoc, ι_identT, ← Category.assoc, ← Over.comp_left, comp_lift, Category.comp_id, comp_one])

lemma rkO_injective {y y' : T ⟶ P.Xs s r} (h : rkO r y = rkO r y') : y = y' := by
  apply Over.OverMorphism.ext
  exact (cancel_mono (P.ιO s r)).mp (congrArg Subtype.val h)

lemma rkM_injective {z z' : T ⟶ P.Ms s r} (h : rkM r z = rkM r z') : z = z' := by
  apply Over.OverMorphism.ext
  exact (cancel_mono (P.ιM s r)).mp (congrArg Subtype.val h)

/-- Rank rigidity: an arrow whose source has rank `r` is a rank-`r` arrow. -/
theorem exists_rkM {f : P.PtM s T.hom} {y : T ⟶ P.Xs s r} (h : srcW f = rkO r y) :
    ∃ z : T ⟶ P.Ms s r, f = rkM r z := by
  have hs : f.1 ≫ P.srcT s = y.left ≫ P.ιO s r := congrArg Subtype.val h
  have hr : Set.range f.1 ⊆ Set.range (P.ιM s r) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ rankPiece (f.1 ≫ P.srcT s) r := by
      rw [hs, mem_rankPiece]; exact ⟨y.left x, rfl⟩
    rw [rankPiece_srcT] at hx
    exact hx
  refine ⟨Over.homMk (IsOpenImmersion.lift (P.ιM s r) f.1 hr) ?_, ?_⟩
  · rw [← ι_pM, ← Category.assoc, IsOpenImmersion.lift_fac]; exact f.2
  · exact Subtype.ext (IsOpenImmersion.lift_fac _ _ _).symm

lemma rkM_src_eq {z : T ⟶ P.Ms s r} {y : T ⟶ P.Xs s r} (h : srcW (rkM r z) = rkO r y) : z ≫ fst _ _ = y :=
  rkO_injective ((src_rkM z).symm.trans h)

variable (r) in
/-- Arrows out of a rank-`r` object point `rkO r y` are the maps `T ⟶ Gʳ`. -/
noncomputable def arrFrom (y : T ⟶ P.Xs s r) : {f : P.PtM s T.hom // srcW f = rkO r y} ≃ (T ⟶ P.G r) where
  toFun f := (exists_rkM f.2).choose ≫ snd _ _
  invFun g := ⟨rkM r (lift y g), by rw [src_rkM, lift_fst]⟩
  left_inv f := by
    obtain ⟨f, hf⟩ := f
    apply Subtype.ext
    have hz := (exists_rkM hf).choose_spec
    have hy : (exists_rkM hf).choose ≫ fst _ _ = y := rkM_src_eq (by rw [← hz]; exact hf)
    refine Eq.trans ?_ hz.symm
    show rkM r (lift y ((exists_rkM hf).choose ≫ snd _ _)) = rkM r (exists_rkM hf).choose
    congr 1
    calc lift y ((exists_rkM hf).choose ≫ snd _ _)
        = lift ((exists_rkM hf).choose ≫ fst _ _) ((exists_rkM hf).choose ≫ snd _ _) := by rw [hy]
      _ = _ := lift_fst_snd_comp _
  right_inv g := by
    dsimp only
    generalize_proofs h
    rw [← rkM_injective h.choose_spec, lift_snd]

lemma arrFrom_symm_val (y : T ⟶ P.Xs s r) (g : T ⟶ P.G r) : ((arrFrom r y).symm g).1 = rkM r (lift y g) := rfl

/-! ### Unit and tensor -/

lemma unitW_rk : unitW P s T.hom = rkO 0 (toUnit T ≫ P.pt 0 s) := Subtype.ext (by
  show T.hom ≫ P.unitT s = (toUnit T ≫ P.pt 0 s).left ≫ P.ιO s 0
  rw [unitT, Over.comp_left, Category.assoc]
  congr 1)

lemma tensObW_rk {i j : ℕ} (y : T ⟶ P.Xs s i) (y' : T ⟶ P.Xs s j) :
    tensObW (rkO i y) (rkO j y') = rkO (i + j) (lift y y' ≫ P.tX i j s) := by
  apply Subtype.ext
  show pullback.lift (y.left ≫ P.ιO s i) (y'.left ≫ P.ιO s j) _ ≫ P.tensO s = (lift y y' ≫ P.tX i j s).left ≫ P.ιO s (i + j)
  have e : pullback.lift (y.left ≫ P.ιO s i) (y'.left ≫ P.ιO s j)
      ((rkO i y).2.trans (rkO j y').2.symm) = (lift y y').left ≫ P.ιOO s i j := by
    apply pullback.hom_ext
    · rw [sch_lift_fst, Category.assoc, ιOO_fst, Over.lift_left, sch_lift_fst_assoc]
    · rw [sch_lift_snd, Category.assoc, ιOO_snd, Over.lift_left, sch_lift_snd_assoc]
  rw [e, Category.assoc, ιOO_tensO, ← Category.assoc, ← Over.comp_left]

/-- Transport of a rank along an equality of ranks. -/
lemma rkO_cast {a b : ℕ} (h : a = b) (y : T ⟶ P.Xs s a) :
    rkO a y = rkO b (y ≫ eqToHom (congrArg (fun r => P.Xs s r) h)) := by
  subst h; simp

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
