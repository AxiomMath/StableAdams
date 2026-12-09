module

public import StableAdams.CategoryTheory.Extensive.PullbackAlongCoproduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashHom
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cone product `D^i ×_B D^j ⟶ D^{i+j}`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

section labels

variable {s : SimplexCategory}

/-- The pointwise minimum of two labels `[s] ⟶ [1]`. -/
def labelMin (a b : s ⟶ ⦋1⦌) : s ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun r => min (a.toOrderHom r) (b.toOrderHom r),
    fun _ _ h => min_le_min (a.toOrderHom.monotone h) (b.toOrderHom.monotone h)⟩

@[simp] lemma labelMin_apply (a b : s ⟶ ⦋1⦌) (r) :
    (labelMin a b).toOrderHom r = min (a.toOrderHom r) (b.toOrderHom r) := rfl

lemma comp_labelMin {r : SimplexCategory} (α : r ⟶ s) (a b : s ⟶ ⦋1⦌) :
    α ≫ labelMin a b = labelMin (α ≫ a) (α ≫ b) := rfl

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma labelMin_mixed (a b : Mixed s) : ¬ IsConst0 (labelMin a.1 b.1) ∧ ¬ IsConst1 (labelMin a.1 b.1) := by
  obtain ⟨a, ha0, ha1⟩ := a
  obtain ⟨b, hb0, hb1⟩ := b
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [IsConst0, not_forall] at ha0 hb0
    obtain ⟨r, hr⟩ := ha0
    obtain ⟨r', hr'⟩ := hb0
    have har : a.toOrderHom r = 1 := (fin2_eq_zero_or_one _).resolve_left hr
    have hbr : b.toOrderHom r' = 1 := (fin2_eq_zero_or_one _).resolve_left hr'
    have h1 : a.toOrderHom (max r r') = 1 := by
      have := a.toOrderHom.monotone (le_max_left r r'); rw [har] at this
      exact le_antisymm (Fin.le_last _) this
    have h2 : b.toOrderHom (max r r') = 1 := by
      have := b.toOrderHom.monotone (le_max_right r r'); rw [hbr] at this
      exact le_antisymm (Fin.le_last _) this
    have := h (max r r')
    rw [labelMin_apply, h1, h2] at this
    exact absurd this (by decide)
  · simp only [IsConst1, not_forall] at ha1
    obtain ⟨r, hr⟩ := ha1
    have har : a.toOrderHom r = 0 := (fin2_eq_zero_or_one _).resolve_right hr
    have := h r
    rw [labelMin_apply, har] at this
    exact absurd this (by simp)

/-- The minimum of two mixed labels is mixed. -/
def mixedMin (a b : Mixed s) : Mixed s := ⟨labelMin a.1 b.1, labelMin_mixed a b⟩

lemma labelMin_one_left {a b : s ⟶ ⦋1⦌} (ha : IsConst1 a) : labelMin a b = b := by
  ext r : 3
  simp only [labelMin_apply, ha r]
  exact min_eq_right (Fin.le_last _)

lemma labelMin_one_right {a b : s ⟶ ⦋1⦌} (hb : IsConst1 b) : labelMin a b = a := by
  ext r : 3
  simp only [labelMin_apply, hb r]
  exact min_eq_left (Fin.le_last _)

lemma labelMin_zero_left {a b : s ⟶ ⦋1⦌} (ha : IsConst0 a) : IsConst0 (labelMin a b) := fun r => by
  rw [labelMin_apply, ha r]; exact min_eq_left (Fin.zero_le _)

lemma labelMin_zero_right {a b : s ⟶ ⦋1⦌} (hb : IsConst0 b) : IsConst0 (labelMin a b) := fun r => by
  rw [labelMin_apply, hb r]; exact min_eq_right (Fin.zero_le _)

end labels

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0})

/-- The structure map of `A_n`. -/
noncomputable abbrev pA (n : ℕ) : AffA B n ⟶ B := AffA B n ↘ B

/-- The structure map of `U_n`. -/
noncomputable abbrev pU (n : ℕ) : AffU B n ⟶ B := (puncturedOpens B n).ι ≫ pA B n

variable {B}

lemma concatHom_over_fst (i j : ℕ) :
    concatHom B i j ≫ pA B (i + j) = pullback.fst (pA B i) (pA B j) ≫ pA B i := by
  rw [concatHom, AffineSpace.homOfVector_over]

lemma range_subset_of_factor {T X Y : Scheme.{0}} {g : T ⟶ Y} {ι : X ⟶ Y} (u : T ⟶ X)
    (h : u ≫ ι = g) : Set.range g ⊆ Set.range ι := by
  rintro _ ⟨t, rfl⟩
  exact ⟨u t, by rw [← h]; rfl⟩

/-- Concatenation lands in `U_{i+j}` once the first block lands in `U_i`. -/
lemma concat_factors_left {i j : ℕ} {T : Scheme.{0}} (f : T ⟶ AffProd B i j)
    (h : ∃ u : T ⟶ AffU B i, u ≫ (puncturedOpens B i).ι = f ≫ pullback.fst _ _) :
    ∃ u : T ⟶ AffU B (i + j), u ≫ (puncturedOpens B (i + j)).ι = f ≫ concatHom B i j := by
  rw [factors_through_punctured_iff] at h ⊢
  rw [eq_top_iff]
  refine h.ge.trans (iSup_le fun r => le_iSup_of_le (Fin.castAdd j r) (le_of_eq ?_))
  congr 1
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, concatHom_appTop_coord, Fin.append_left]

/-- Concatenation lands in `U_{i+j}` once the second block lands in `U_j`. -/
lemma concat_factors_right {i j : ℕ} {T : Scheme.{0}} (f : T ⟶ AffProd B i j)
    (h : ∃ u : T ⟶ AffU B j, u ≫ (puncturedOpens B j).ι = f ≫ pullback.snd _ _) :
    ∃ u : T ⟶ AffU B (i + j), u ≫ (puncturedOpens B (i + j)).ι = f ≫ concatHom B i j := by
  rw [factors_through_punctured_iff] at h ⊢
  rw [eq_top_iff]
  refine h.ge.trans (iSup_le fun r => le_iSup_of_le (Fin.natAdd i r) (le_of_eq ?_))
  congr 1
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, concatHom_appTop_coord, Fin.append_right]

variable (B)

/-- `U_i ×_B A_j ⟶ A_i ×_B A_j`. -/
noncomputable def jUA (i j : ℕ) : pullback (pU B i) (pA B j) ⟶ AffProd B i j :=
  pullback.map _ _ _ _ (puncturedOpens B i).ι (𝟙 _) (𝟙 B) (by rw [Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])

/-- `A_i ×_B U_j ⟶ A_i ×_B A_j`. -/
noncomputable def jAU (i j : ℕ) : pullback (pA B i) (pU B j) ⟶ AffProd B i j :=
  pullback.map _ _ _ _ (𝟙 _) (puncturedOpens B j).ι (𝟙 B) (by rw [Category.comp_id,
    Category.id_comp]) (by rw [Category.comp_id])

/-- `U_i ×_B U_j ⟶ A_i ×_B A_j`. -/
noncomputable def jUU (i j : ℕ) : pullback (pU B i) (pU B j) ⟶ AffProd B i j :=
  pullback.map _ _ _ _ (puncturedOpens B i).ι (puncturedOpens B j).ι (𝟙 B)
    (by rw [Category.comp_id]) (by rw [Category.comp_id])

/-- Concatenation `U_i ×_B A_j ⟶ U_{i+j}`. -/
noncomputable def concatUA (i j : ℕ) : pullback (pU B i) (pA B j) ⟶ AffU B (i + j) :=
  IsOpenImmersion.lift (puncturedOpens B (i + j)).ι (jUA B i j ≫ concatHom B i j)
    (by
      obtain ⟨u, hu⟩ := concat_factors_left (jUA B i j) ⟨pullback.fst _ _, by
        rw [jUA, pullback.lift_fst]⟩
      exact range_subset_of_factor u hu)

/-- Concatenation `A_i ×_B U_j ⟶ U_{i+j}`. -/
noncomputable def concatAU (i j : ℕ) : pullback (pA B i) (pU B j) ⟶ AffU B (i + j) :=
  IsOpenImmersion.lift (puncturedOpens B (i + j)).ι (jAU B i j ≫ concatHom B i j)
    (by
      obtain ⟨u, hu⟩ := concat_factors_right (jAU B i j) ⟨pullback.snd _ _, by
        rw [jAU, pullback.lift_snd]⟩
      exact range_subset_of_factor u hu)

/-- Concatenation `U_i ×_B U_j ⟶ U_{i+j}`. -/
noncomputable def concatUU (i j : ℕ) : pullback (pU B i) (pU B j) ⟶ AffU B (i + j) :=
  IsOpenImmersion.lift (puncturedOpens B (i + j)).ι (jUU B i j ≫ concatHom B i j)
    (by
      obtain ⟨u, hu⟩ := concat_factors_left (jUU B i j) ⟨pullback.fst _ _, by
        rw [jUU, pullback.lift_fst]⟩
      exact range_subset_of_factor u hu)

@[reassoc (attr := simp)] lemma concatUA_ι (i j : ℕ) :
    concatUA B i j ≫ (puncturedOpens B (i + j)).ι = jUA B i j ≫ concatHom B i j :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)] lemma concatAU_ι (i j : ℕ) :
    concatAU B i j ≫ (puncturedOpens B (i + j)).ι = jAU B i j ≫ concatHom B i j :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)] lemma concatUU_ι (i j : ℕ) :
    concatUU B i j ≫ (puncturedOpens B (i + j)).ι = jUU B i j ≫ concatHom B i j :=
  IsOpenImmersion.lift_fac _ _ _

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

/-- Transport between pullbacks of equal maps. -/
noncomputable def pbT {X Y Z : Scheme.{0}} {f f' : X ⟶ Z} {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') :
    pullback f g ⟶ pullback f' g' :=
  pullback.map f g f' g' (𝟙 X) (𝟙 Y) (𝟙 Z) (by rw [hf, Category.comp_id, Category.id_comp])
    (by rw [hg, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)] lemma pbT_fst {X Y Z : Scheme.{0}} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (hf : f = f') (hg : g = g') : pbT hf hg ≫ pullback.fst f' g' = pullback.fst f g := by
  rw [pbT, pbMap_fst, Category.comp_id]

@[reassoc (attr := simp)] lemma pbT_snd {X Y Z : Scheme.{0}} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (hf : f = f') (hg : g = g') : pbT hf hg ≫ pullback.snd f' g' = pullback.snd f g := by
  rw [pbT, pbMap_snd, Category.comp_id]

variable (B : Scheme.{0})

/-- The complement structure map of `D^n_s`. -/
noncomputable abbrev σD (n : ℕ) (s : SimplexCategory) :
    (AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n) ⟶ B := (sphereSplitD B n).p s

/-- The degree-`s` target `D^{k}_s = B ⨿ (A_k ⨿ ∐ U_k)`. -/
noncomputable abbrev DTarget (k : ℕ) (s : SimplexCategory) : Scheme.{0} :=
  coneObj B (AffU B k) (AffA B k) s

variable {B}

lemma eA (n : ℕ) (s : SimplexCategory) : coprod.inl ≫ σD B n s = pA B n := by
  change coprod.inl ≫ coprod.desc _ _ = _
  exact coprod.inl_desc _ _

lemma eU (n : ℕ) {s : SimplexCategory} (a : Mixed s) :
    Sigma.ι (fun _ : Mixed s => AffU B n) a ≫ coprod.inr ≫ σD B n s = pU B n := by
  change Sigma.ι _ a ≫ coprod.inr ≫ coprod.desc _ _ = _
  rw [coprod.inr_desc, Sigma.ι_desc]

variable (B) (i j : ℕ) (s : SimplexCategory)

/-- Piece `(A, A)`: concatenation into the `A_{i+j}` summand. -/
noncomputable def cAA :
    pullback (coprod.inl ≫ σD B i s) (coprod.inl ≫ σD B j s) ⟶ DTarget B (i + j) s :=
  pbT (eA i s) (eA j s) ≫ concatHom B i j ≫ coprod.inl ≫ coprod.inr

/-- Piece `(A, U_b)`: concatenation into the `U_{i+j}` summand of label `b`. -/
noncomputable def cAU (b : Mixed s) :
    pullback (coprod.inl ≫ σD B i s)
      (Sigma.ι (fun _ : Mixed s => AffU B j) b ≫ coprod.inr ≫ σD B j s) ⟶ DTarget B (i + j) s :=
  pbT (eA i s) (eU j b) ≫ concatAU B i j ≫
    Sigma.ι (fun _ : Mixed s => AffU B (i + j)) b ≫ coprod.inr ≫ coprod.inr

/-- Piece `(U_a, A)`: concatenation into the `U_{i+j}` summand of label `a`. -/
noncomputable def cUA (a : Mixed s) :
    pullback (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s)
      (coprod.inl ≫ σD B j s) ⟶ DTarget B (i + j) s :=
  pbT (eU i a) (eA j s) ≫ concatUA B i j ≫
    Sigma.ι (fun _ : Mixed s => AffU B (i + j)) a ≫ coprod.inr ≫ coprod.inr

/-- Piece `(U_a, U_b)`: concatenation into the `U_{i+j}` summand of label `a ∧ b`. -/
noncomputable def cUU (a b : Mixed s) :
    pullback (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s)
      (Sigma.ι (fun _ : Mixed s => AffU B j) b ≫ coprod.inr ≫ σD B j s) ⟶ DTarget B (i + j) s :=
  pbT (eU i a) (eU j b) ≫ concatUU B i j ≫
    Sigma.ι (fun _ : Mixed s => AffU B (i + j)) (mixedMin a b) ≫ coprod.inr ≫ coprod.inr

/-- The first-coordinate-in-`A` part. -/
noncomputable def cA : pullback (coprod.inl ≫ σD B i s) (σD B j s) ⟶ DTarget B (i + j) s :=
  (BinaryCofan.IsColimit.desc' (pbRIsColimit (σD B j s) (coprod.inl ≫ σD B i s))
    (cAA B i j s) (sigmaDescR (coprod.inl ≫ σD B i s) (coprod.inr ≫ σD B j s) (cAU B i j s))).1

/-- The first-coordinate-in-`U_a` part. -/
noncomputable def cU (a : Mixed s) :
    pullback (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s) (σD B j s) ⟶
      DTarget B (i + j) s :=
  (BinaryCofan.IsColimit.desc'
    (pbRIsColimit (σD B j s) (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s))
    (cUA B i j s a) (sigmaDescR (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s)
      (coprod.inr ≫ σD B j s) (cUU B i j s a))).1

/-- The cone product on complements `(D^i_s)' ×_B (D^j_s)' ⟶ D^{i+j}_s`. -/
noncomputable def coneProdC : pullback (σD B i s) (σD B j s) ⟶ DTarget B (i + j) s :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (σD B i s) (σD B j s)) (cA B i j s)
    (sigmaDescL (coprod.inr ≫ σD B i s) (σD B j s) (cU B i j s))).1

end StableAdams.AlgebraicPermutativeCategories


namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} (i j : ℕ) (s : SimplexCategory)

/-- Pullback bookkeeping for the cone-product piece formulas. -/
macro "pb_simp" : tactic => `(tactic| simp only [Category.assoc, pullback.lift_fst,
  pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pbL₁_fst, pbL₁_snd,
  pbL₂_fst, pbL₂_snd, pbR₁_fst, pbR₁_snd, pbR₂_fst, pbR₂_snd, pbL₁_fst_assoc, pbL₁_snd_assoc,
  pbL₂_fst_assoc, pbL₂_snd_assoc, pbR₁_fst_assoc, pbR₁_snd_assoc, pbR₂_fst_assoc, pbR₂_snd_assoc,
  pbT_fst, pbT_snd, pbT_fst_assoc, pbT_snd_assoc, sigmaPieceL, sigmaPieceR, pullback.map, jUA, jAU, jUU,
  Category.comp_id, Category.id_comp])

/-- The `A_n` summand of `(D^n_s)'`. -/
noncomputable abbrev inA (n : ℕ) (s : SimplexCategory) :
    AffA B n ⟶ AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n := coprod.inl

/-- The `U_n` summand of `(D^n_s)'` with mixed label `a`. -/
noncomputable abbrev inU (n : ℕ) {s : SimplexCategory} (a : Mixed s) :
    AffU B n ⟶ AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n :=
  Sigma.ι (fun _ : Mixed s => AffU B n) a ≫ coprod.inr

@[reassoc] lemma inA_σD (n : ℕ) : inA (B := B) n s ≫ σD B n s = pA B n := eA n s

@[reassoc] lemma inU_σD (n : ℕ) (a : Mixed s) : inU (B := B) n a ≫ σD B n s = pU B n := by
  rw [inU, Category.assoc]; exact eU n a

lemma pbL₁_coneProdC :
    pbL₁ (σD B i s) (σD B j s) ≫ coneProdC B i j s = cA B i j s :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (σD B i s) (σD B j s)) _ _).2.1

lemma pbL₂_coneProdC : pbL₂ (σD B i s) (σD B j s) ≫ coneProdC B i j s =
    sigmaDescL (coprod.inr ≫ σD B i s) (σD B j s) (cU B i j s) :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (σD B i s) (σD B j s)) _ _).2.2

lemma pbR₁_cA : pbR₁ (σD B j s) (coprod.inl ≫ σD B i s) ≫ cA B i j s = cAA B i j s :=
  (BinaryCofan.IsColimit.desc' (pbRIsColimit (σD B j s) (coprod.inl ≫ σD B i s)) _ _).2.1

lemma pbR₂_cA : pbR₂ (σD B j s) (coprod.inl ≫ σD B i s) ≫ cA B i j s =
    sigmaDescR (coprod.inl ≫ σD B i s) (coprod.inr ≫ σD B j s) (cAU B i j s) :=
  (BinaryCofan.IsColimit.desc' (pbRIsColimit (σD B j s) (coprod.inl ≫ σD B i s)) _ _).2.2

lemma pbR₁_cU (a : Mixed s) : pbR₁ (σD B j s)
    (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s) ≫ cU B i j s a =
      cUA B i j s a :=
  (BinaryCofan.IsColimit.desc' (pbRIsColimit (σD B j s) _) _ _).2.1

lemma pbR₂_cU (a : Mixed s) : pbR₂ (σD B j s)
    (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s) ≫ cU B i j s a =
      sigmaDescR (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s)
        (coprod.inr ≫ σD B j s) (cUU B i j s a) :=
  (BinaryCofan.IsColimit.desc' (pbRIsColimit (σD B j s) _) _ _).2.2

variable {i j s} {T : Scheme.{0}}

/-- Pure-point formula on the piece `(A, A)`. -/
lemma coneProdC_AA (x : T ⟶ AffA B i) (y : T ⟶ AffA B j) (h : x ≫ pA B i = y ≫ pA B j) :
    pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inA i s) (y ≫ inA j s)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) ≫ coneProdC B i j s =
      pullback.lift x y h ≫ concatHom B i j ≫ coprod.inl ≫ coprod.inr := by
  have e : pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inA i s) (y ≫ inA j s)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) =
      pullback.lift (f := coprod.inl ≫ σD B i s) (g := coprod.inl ≫ σD B j s) x y
          (by rw [eA, eA, h]) ≫
        pbR₁ (σD B j s) (coprod.inl ≫ σD B i s) ≫ pbL₁ (σD B i s) (σD B j s) := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, Category.assoc, pbL₁_coneProdC, pbR₁_cA, cAA, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

/-- Pure-point formula on the piece `(A, U_b)`. -/
lemma coneProdC_AU (x : T ⟶ AffA B i) (b : Mixed s) (y : T ⟶ AffU B j)
    (h : x ≫ pA B i = y ≫ pU B j) :
    pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inA i s) (y ≫ inU j b)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) ≫ coneProdC B i j s =
      pullback.lift x y h ≫ concatAU B i j ≫ inU (i + j) b ≫ coprod.inr := by
  have e : pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inA i s) (y ≫ inU j b)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) =
      pullback.lift (f := coprod.inl ≫ σD B i s)
          (g := Sigma.ι (fun _ : Mixed s => AffU B j) b ≫ coprod.inr ≫ σD B j s) x y
          (by rw [eA, eU, h]) ≫
        sigmaPieceR (coprod.inl ≫ σD B i s) (coprod.inr ≫ σD B j s) b ≫
        pbR₂ (σD B j s) (coprod.inl ≫ σD B i s) ≫ pbL₁ (σD B i s) (σD B j s) := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, Category.assoc, Category.assoc, pbL₁_coneProdC, pbR₂_cA,
    sigmaPieceR_descR, cAU, ← Category.assoc]
  simp only [Category.assoc]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

/-- Pure-point formula on the piece `(U_a, A)`. -/
lemma coneProdC_UA (a : Mixed s) (x : T ⟶ AffU B i) (y : T ⟶ AffA B j)
    (h : x ≫ pU B i = y ≫ pA B j) :
    pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inU i a) (y ≫ inA j s)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) ≫ coneProdC B i j s =
      pullback.lift x y h ≫ concatUA B i j ≫ inU (i + j) a ≫ coprod.inr := by
  have e : pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inU i a) (y ≫ inA j s)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) =
      pullback.lift (f := Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s)
          (g := coprod.inl ≫ σD B j s) x y (by rw [eA, eU, h]) ≫
        pbR₁ (σD B j s) (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s) ≫
        sigmaPieceL (coprod.inr ≫ σD B i s) (σD B j s) a ≫ pbL₂ (σD B i s) (σD B j s) := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, Category.assoc, Category.assoc, pbL₂_coneProdC, sigmaPieceL_descL,
    pbR₁_cU, cUA]
  simp only [Category.assoc]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

/-- Pure-point formula on the piece `(U_a, U_b)`. -/
lemma coneProdC_UU (a b : Mixed s) (x : T ⟶ AffU B i) (y : T ⟶ AffU B j)
    (h : x ≫ pU B i = y ≫ pU B j) :
    pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inU i a) (y ≫ inU j b)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) ≫ coneProdC B i j s =
      pullback.lift x y h ≫ concatUU B i j ≫ inU (i + j) (mixedMin a b) ≫ coprod.inr := by
  have e : pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inU i a) (y ≫ inU j b)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) =
      pullback.lift (f := Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s)
          (g := Sigma.ι (fun _ : Mixed s => AffU B j) b ≫ coprod.inr ≫ σD B j s) x y
          (by rw [eU, eU, h]) ≫
        sigmaPieceR (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s)
          (coprod.inr ≫ σD B j s) b ≫
        pbR₂ (σD B j s) (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s) ≫
        sigmaPieceL (coprod.inr ≫ σD B i s) (σD B j s) a ≫ pbL₂ (σD B i s) (σD B j s) := by
    apply pullback.hom_ext <;> pb_simp
  rw [e, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pbL₂_coneProdC,
    sigmaPieceL_descL, pbR₂_cU, sigmaPieceR_descR, cUU]
  simp only [Category.assoc]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {i j : ℕ}

lemma concatUU_pU : concatUU B i j ≫ pU B (i + j) = pullback.fst _ _ ≫ pU B i := by
  show concatUU B i j ≫ (puncturedOpens B (i + j)).ι ≫ pA B (i + j) =
    pullback.fst _ _ ≫ (puncturedOpens B i).ι ≫ pA B i
  rw [concatUU_ι_assoc, jUU, concatHom_over_fst, pbMap_fst_assoc]

lemma concatAU_pU : concatAU B i j ≫ pU B (i + j) = pullback.fst _ _ ≫ pA B i := by
  show concatAU B i j ≫ (puncturedOpens B (i + j)).ι ≫ pA B (i + j) = _
  rw [concatAU_ι_assoc, jAU, concatHom_over_fst, pbMap_fst_assoc, Category.id_comp]

lemma concatUA_pU : concatUA B i j ≫ pU B (i + j) = pullback.fst _ _ ≫ pU B i := by
  show concatUA B i j ≫ (puncturedOpens B (i + j)).ι ≫ pA B (i + j) =
    pullback.fst _ _ ≫ (puncturedOpens B i).ι ≫ pA B i
  rw [concatUA_ι_assoc, jUA, concatHom_over_fst, pbMap_fst_assoc]

lemma concatUU_pU' {Z : Scheme.{0}} (k : B ⟶ Z) :
    concatUU B i j ≫ pU B (i + j) ≫ k = pullback.fst _ _ ≫ pU B i ≫ k := by
  rw [← Category.assoc, concatUU_pU, Category.assoc]

lemma concatAU_pU' {Z : Scheme.{0}} (k : B ⟶ Z) :
    concatAU B i j ≫ pU B (i + j) ≫ k = pullback.fst _ _ ≫ pA B i ≫ k := by
  rw [← Category.assoc, concatAU_pU, Category.assoc]

lemma concatUA_pU' {Z : Scheme.{0}} (k : B ⟶ Z) :
    concatUA B i j ≫ pU B (i + j) ≫ k = pullback.fst _ _ ≫ pU B i ≫ k := by
  rw [← Category.assoc, concatUA_pU, Category.assoc]

variable {T : Scheme.{0}}

/-- Restricting the first factor of a `U × U`-point to `A × U`. -/
@[reassoc] lemma lift_concatAU_ι (x : T ⟶ AffU B i) (y : T ⟶ AffU B j) (h : x ≫ pU B i = y ≫ pU B j) :
    pullback.lift (x ≫ (puncturedOpens B i).ι) y (by rw [Category.assoc]; exact h) ≫
      concatAU B i j = pullback.lift x y h ≫ concatUU B i j := by
  apply (cancel_mono (puncturedOpens B (i + j)).ι).mp
  simp only [Category.assoc, concatAU_ι, concatUU_ι]
  simp only [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

/-- Restricting the second factor of a `U × U`-point to `U × A`. -/
@[reassoc] lemma lift_concatUA_ι (x : T ⟶ AffU B i) (y : T ⟶ AffU B j) (h : x ≫ pU B i = y ≫ pU B j) :
    pullback.lift x (y ≫ (puncturedOpens B j).ι) (by rw [h, Category.assoc]) ≫
      concatUA B i j = pullback.lift x y h ≫ concatUU B i j := by
  apply (cancel_mono (puncturedOpens B (i + j)).ι).mp
  simp only [Category.assoc, concatUA_ι, concatUU_ι]
  simp only [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

/-- `A × U`-points coming from `A × A`. -/
@[reassoc] lemma lift_concatAU_hom (x : T ⟶ AffA B i) (y : T ⟶ AffU B j) (h : x ≫ pA B i = y ≫ pU B j) :
    pullback.lift x y h ≫ concatAU B i j ≫ (puncturedOpens B (i + j)).ι =
      pullback.lift x (y ≫ (puncturedOpens B j).ι) (by rw [h, Category.assoc]) ≫
        concatHom B i j := by
  rw [concatAU_ι, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

/-- `U × A`-points coming from `A × A`. -/
@[reassoc] lemma lift_concatUA_hom (x : T ⟶ AffU B i) (y : T ⟶ AffA B j) (h : x ≫ pU B i = y ≫ pA B j) :
    pullback.lift x y h ≫ concatUA B i j ≫ (puncturedOpens B (i + j)).ι =
      pullback.lift (x ≫ (puncturedOpens B i).ι) y (by rw [Category.assoc, h]) ≫
        concatHom B i j := by
  rw [concatUA_ι, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

variable (i j) {s : SimplexCategory}

/-- Maps out of `(D^i_s)' ×_B (D^j_s)'` are determined on the four kinds of pure points. -/
lemma coneProd_pb_ext {W : Scheme.{0}} {u w : pullback (σD B i s) (σD B j s) ⟶ W}
    (hAA : ∀ {T : Scheme.{0}} (x : T ⟶ AffA B i) (y : T ⟶ AffA B j) (h : x ≫ pA B i = y ≫ pA B j),
      pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inA i s) (y ≫ inA j s)
        (by simp only [inA, Category.assoc, eA]; exact h) ≫ u =
      pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inA i s) (y ≫ inA j s)
        (by simp only [inA, Category.assoc, eA]; exact h) ≫ w)
    (hAU : ∀ {T : Scheme.{0}} (x : T ⟶ AffA B i) (b : Mixed s) (y : T ⟶ AffU B j)
      (h : x ≫ pA B i = y ≫ pU B j),
      pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inA i s) (y ≫ inU j b)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) ≫ u =
      pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inA i s) (y ≫ inU j b)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) ≫ w)
    (hUA : ∀ {T : Scheme.{0}} (a : Mixed s) (x : T ⟶ AffU B i) (y : T ⟶ AffA B j)
      (h : x ≫ pU B i = y ≫ pA B j),
      pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inU i a) (y ≫ inA j s)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) ≫ u =
      pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inU i a) (y ≫ inA j s)
        (by simp only [inA, inU, Category.assoc, eA, eU]; exact h) ≫ w)
    (hUU : ∀ {T : Scheme.{0}} (a b : Mixed s) (x : T ⟶ AffU B i) (y : T ⟶ AffU B j)
      (h : x ≫ pU B i = y ≫ pU B j),
      pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inU i a) (y ≫ inU j b)
        (by simp only [inU, Category.assoc, eU]; exact h) ≫ u =
      pullback.lift (f := σD B i s) (g := σD B j s) (x ≫ inU i a) (y ≫ inU j b)
        (by simp only [inU, Category.assoc, eU]; exact h) ≫ w) : u = w := by
  apply BinaryCofan.IsColimit.hom_ext (pbLIsColimit (σD B i s) (σD B j s))
  · change pbL₁ _ _ ≫ u = pbL₁ _ _ ≫ w
    apply BinaryCofan.IsColimit.hom_ext (pbRIsColimit (σD B j s) (coprod.inl ≫ σD B i s))
    · change pbR₁ _ _ ≫ pbL₁ _ _ ≫ u = pbR₁ _ _ ≫ pbL₁ _ _ ≫ w
      have e : pbR₁ (σD B j s) (coprod.inl ≫ σD B i s) ≫ pbL₁ (σD B i s) (σD B j s) =
          pullback.lift (f := σD B i s) (g := σD B j s) (pullback.fst _ _ ≫ inA i s)
            (pullback.snd _ _ ≫ inA j s) (by
              simp only [inA, Category.assoc, eA]; rw [← eA i s, ← eA j s]
              exact pullback.condition) := by
        apply pullback.hom_ext <;> pb_simp
      have key := hAA (pullback.fst _ _) (pullback.snd _ _)
        (by rw [← eA i s, ← eA j s]; exact pullback.condition)
      rw [← e] at key
      simpa only [Category.assoc] using key
    · change pbR₂ _ _ ≫ pbL₁ _ _ ≫ u = pbR₂ _ _ ≫ pbL₁ _ _ ≫ w
      refine sigmaR_hom_ext _ _ fun b => ?_
      have e : sigmaPieceR (coprod.inl ≫ σD B i s) (coprod.inr ≫ σD B j s) b ≫
          pbR₂ (σD B j s) (coprod.inl ≫ σD B i s) ≫ pbL₁ (σD B i s) (σD B j s) =
          pullback.lift (f := σD B i s) (g := σD B j s) (pullback.fst _ _ ≫ inA i s)
            (pullback.snd _ _ ≫ inU j b) (by
              simp only [inA, inU, Category.assoc, eA, eU]; rw [← eA i s, ← eU j b]
              exact pullback.condition) := by
        apply pullback.hom_ext <;> pb_simp
      have key := hAU (pullback.fst _ _) b (pullback.snd _ _)
        (by rw [← eA i s, ← eU j b]; exact pullback.condition)
      rw [← e] at key
      simpa only [Category.assoc] using key
  · change pbL₂ _ _ ≫ u = pbL₂ _ _ ≫ w
    refine sigmaL_hom_ext _ _ fun a => ?_
    apply BinaryCofan.IsColimit.hom_ext (pbRIsColimit (σD B j s)
      (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s))
    · change pbR₁ _ _ ≫ sigmaPieceL _ _ a ≫ pbL₂ _ _ ≫ u =
        pbR₁ _ _ ≫ sigmaPieceL _ _ a ≫ pbL₂ _ _ ≫ w
      have e : pbR₁ (σD B j s) (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s) ≫
          sigmaPieceL (coprod.inr ≫ σD B i s) (σD B j s) a ≫ pbL₂ (σD B i s) (σD B j s) =
          pullback.lift (f := σD B i s) (g := σD B j s) (pullback.fst _ _ ≫ inU i a)
            (pullback.snd _ _ ≫ inA j s) (by
              simp only [inA, inU, Category.assoc, eA, eU]; rw [← eA j s, ← eU i a]
              exact pullback.condition) := by
        apply pullback.hom_ext <;> pb_simp
      have key := hUA a (pullback.fst _ _) (pullback.snd _ _)
        (by rw [← eU i a, ← eA j s]; exact pullback.condition)
      rw [← e] at key
      simpa only [Category.assoc] using key
    · change pbR₂ _ _ ≫ sigmaPieceL _ _ a ≫ pbL₂ _ _ ≫ u =
        pbR₂ _ _ ≫ sigmaPieceL _ _ a ≫ pbL₂ _ _ ≫ w
      refine sigmaR_hom_ext _ _ fun b => ?_
      have e : sigmaPieceR (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s)
          (coprod.inr ≫ σD B j s) b ≫
          pbR₂ (σD B j s) (Sigma.ι (fun _ : Mixed s => AffU B i) a ≫ coprod.inr ≫ σD B i s) ≫
          sigmaPieceL (coprod.inr ≫ σD B i s) (σD B j s) a ≫ pbL₂ (σD B i s) (σD B j s) =
          pullback.lift (f := σD B i s) (g := σD B j s) (pullback.fst _ _ ≫ inU i a)
            (pullback.snd _ _ ≫ inU j b) (by
              simp only [inU, Category.assoc, eU]; rw [← eU i a, ← eU j b]
              exact pullback.condition) := by
        apply pullback.hom_ext <;> pb_simp
      have key := hUU a b (pullback.fst _ _) (pullback.snd _ _)
        (by rw [← eU i a, ← eU j b]; exact pullback.condition)
      rw [← e] at key
      simpa only [Category.assoc] using key

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

attribute [reassoc] coneProdC_AA coneProdC_AU coneProdC_UA coneProdC_UU

variable {B : Scheme.{0}}

/-- The `U_n`-summand map of `D^n_r` attached to an arbitrary label `c : [r] → [1]`. -/
noncomputable abbrev lab (n : ℕ) {r : SimplexCategory} (c : r ⟶ ⦋1⦌) : AffU B n ⟶ DTarget B n r :=
  coneLabelMap (pU B n) (puncturedOpens B n).ι c

@[reassoc] lemma lab_str (n : ℕ) {r : SimplexCategory} (c : r ⟶ ⦋1⦌) :
    lab (B := B) n c ≫ splitStr (σD B n r) = pU B n :=
  coneLabelMap_str (pU B n) (pA B n) (puncturedOpens B n).ι rfl c

lemma lab_const0 (n : ℕ) {r : SimplexCategory} {c : r ⟶ ⦋1⦌} (h : IsConst0 c) :
    lab (B := B) n c = pU B n ≫ coprod.inl := by
  classical
  unfold lab coneLabelMap; rw [dite_eq_left h]

lemma lab_const1 (n : ℕ) {r : SimplexCategory} {c : r ⟶ ⦋1⦌} (h : IsConst1 c) :
    lab (B := B) n c = (puncturedOpens B n).ι ≫ inA n r ≫ coprod.inr := by
  classical
  unfold lab coneLabelMap; rw [dite_eq_right (not_isConst0_of_isConst1 h), dite_eq_left h]

lemma lab_mixed (n : ℕ) {r : SimplexCategory} {c : r ⟶ ⦋1⦌} (h0 : ¬ IsConst0 c)
    (h1 : ¬ IsConst1 c) : lab (B := B) n c = inU n (⟨c, h0, h1⟩ : Mixed r) ≫ coprod.inr := by
  classical
  unfold lab coneLabelMap; rw [dite_eq_right h0, dite_eq_right h1, Category.assoc]

@[reassoc] lemma inA_inr_str (n : ℕ) (r : SimplexCategory) :
    inA (B := B) n r ≫ coprod.inr ≫ splitStr (σD B n r) = pA B n := by
  rw [inr_splitStr]; exact eA n r

variable {i j : ℕ} (r : SimplexCategory)

/-- The degree-`r` cone product `D^i_r ∧_B D^j_r ⟶ D^{i+j}_r`. -/
noncomputable def coneProdApp : B ⨿ pullback (σD B i r) (σD B j r) ⟶ DTarget B (i + j) r :=
  coprod.desc coprod.inl (coneProdC B i j r)

variable {r} {T : Scheme.{0}}

@[reassoc] lemma lift_smashSec_splitProdMap {X₁ Y₁ X₂ Y₂ : Scheme.{0}} {p₁ : X₁ ⟶ B} {q₁ : Y₁ ⟶ B}
    {p₂ : X₂ ⟶ B} {q₂ : Y₂ ⟶ B} (F : SplitHom p₁ p₂) (G : SplitHom q₁ q₂)
    (u : T ⟶ X₁) (v : T ⟶ Y₁) (h : u ≫ p₁ = v ≫ q₁) :
    pullback.lift u v h ≫ smashSec p₁ q₁ ≫ splitProdMap F G =
      pullback.lift (u ≫ coprod.inr ≫ F.hom) (v ≫ coprod.inr ≫ G.hom) (by
        simp only [Category.assoc, SplitHom.comm, inr_splitStr]; exact h) := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, splitProdMap_fst, smashSec, ← Category.assoc
      (pullback.map _ _ _ _ _ _ _ _ _), pbMap_fst, pullback.lift_fst, ← Category.assoc,
      pullback.lift_fst_assoc, Category.assoc]
  · rw [Category.assoc, Category.assoc, splitProdMap_snd, smashSec, ← Category.assoc
      (pullback.map _ _ _ _ _ _ _ _ _), pbMap_snd, pullback.lift_snd, ← Category.assoc,
      pullback.lift_snd_assoc, Category.assoc]

/-- Labelled-point formula, `A × A`. -/
lemma tau_AA (x : T ⟶ AffA B i) (y : T ⟶ AffA B j) (h : x ≫ pA B i = y ≫ pA B j) :
    pullback.lift (f := splitStr (σD B i r)) (g := splitStr (σD B j r))
        (x ≫ inA i r ≫ coprod.inr) (y ≫ inA j r ≫ coprod.inr)
        (by simp only [inA, Category.assoc, inr_splitStr, eA]; exact h) ≫
        smashQ (σD B i r) (σD B j r) ≫ coneProdApp r =
      pullback.lift x y h ≫ concatHom B i j ≫ inA (i + j) r ≫ coprod.inr := by
  rw [lift_smashQ_of_inr_assoc (x := x ≫ inA i r) (y := y ≫ inA j r) (ha := by
    rw [Category.assoc]) (hb := by rw [Category.assoc]), coneProdApp, coprod.inr_desc]
  exact coneProdC_AA x y h

lemma liftEq {X Y Z : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {u u' : T ⟶ X} {v v' : T ⟶ Y}
    (hu : u = u') (hv : v = v') (h : u ≫ f = v ≫ g) :
    pullback.lift u v h = pullback.lift u' v' (by rw [← hu, ← hv]; exact h) := by
  subst hu hv; rfl

/-- Well-formedness of labelled points. -/
macro "cp_wf" : tactic => `(tactic| (simp only [inA, inU, Category.assoc, inr_splitStr, eA, eU, lab_str, lab_str_assoc] <;> first | assumption | (apply Eq.symm; assumption)))

/-- Labelled-point formula, `A × U_c`. -/
lemma tau_AU (x : T ⟶ AffA B i) (c : r ⟶ ⦋1⦌) (y : T ⟶ AffU B j) (h : x ≫ pA B i = y ≫ pU B j) :
    pullback.lift (f := splitStr (σD B i r)) (g := splitStr (σD B j r))
        (x ≫ inA i r ≫ coprod.inr) (y ≫ lab j c) (by cp_wf) ≫
        smashQ (σD B i r) (σD B j r) ≫ coneProdApp r =
      pullback.lift x y h ≫ concatAU B i j ≫ lab (i + j) c := by
  by_cases h0 : IsConst0 c
  · rw [lift_smashQ_of_right_assoc _ _ _ (y ≫ pU B j) (by rw [lab_const0 j h0]; simp only [Category.assoc]),
      coneProdApp, coprod.inl_desc, lab_const0 _ h0, concatAU_pU', pullback.lift_fst_assoc]
    simp only [← Category.assoc, h]
  by_cases h1 : IsConst1 c
  · rw [liftEq rfl (show y ≫ lab j c = (y ≫ (puncturedOpens B j).ι) ≫ inA j r ≫ coprod.inr by
      rw [lab_const1 j h1]; simp only [Category.assoc]), tau_AA x (y ≫ (puncturedOpens B j).ι)
      (by rw [h, Category.assoc]), lab_const1 _ h1, lift_concatAU_hom_assoc]
  rw [liftEq rfl (show y ≫ lab j c = (y ≫ inU j (⟨c, h0, h1⟩ : Mixed r)) ≫ coprod.inr by
      rw [lab_mixed j h0 h1]; simp only [Category.assoc]),
    lift_smashQ_of_inr_assoc (x := x ≫ inA i r) (y := y ≫ inU j (⟨c, h0, h1⟩ : Mixed r))
      (ha := by rw [Category.assoc]) (hb := rfl), coneProdApp, coprod.inr_desc,
    coneProdC_AU x _ y h, lab_mixed _ h0 h1]

/-- Labelled-point formula, `U_b × A`. -/
lemma tau_UA (b : r ⟶ ⦋1⦌) (x : T ⟶ AffU B i) (y : T ⟶ AffA B j) (h : x ≫ pU B i = y ≫ pA B j) :
    pullback.lift (f := splitStr (σD B i r)) (g := splitStr (σD B j r))
        (x ≫ lab i b) (y ≫ inA j r ≫ coprod.inr) (by cp_wf) ≫
        smashQ (σD B i r) (σD B j r) ≫ coneProdApp r =
      pullback.lift x y h ≫ concatUA B i j ≫ lab (i + j) b := by
  by_cases h0 : IsConst0 b
  · rw [lift_smashQ_of_left_assoc _ _ _ (x ≫ pU B i) (by rw [lab_const0 i h0]; simp only [Category.assoc]),
      coneProdApp, coprod.inl_desc, lab_const0 _ h0, concatUA_pU', pullback.lift_fst_assoc]
    simp only [Category.assoc]
  by_cases h1 : IsConst1 b
  · rw [liftEq (show x ≫ lab i b = (x ≫ (puncturedOpens B i).ι) ≫ inA i r ≫ coprod.inr by
      rw [lab_const1 i h1]; simp only [Category.assoc]) rfl, tau_AA (x ≫ (puncturedOpens B i).ι) y
      (by rw [Category.assoc, h]), lab_const1 _ h1, lift_concatUA_hom_assoc]
  rw [liftEq (show x ≫ lab i b = (x ≫ inU i (⟨b, h0, h1⟩ : Mixed r)) ≫ coprod.inr by
      rw [lab_mixed i h0 h1]; simp only [Category.assoc]) rfl,
    lift_smashQ_of_inr_assoc (x := x ≫ inU i (⟨b, h0, h1⟩ : Mixed r)) (y := y ≫ inA j r)
      (ha := rfl) (hb := by rw [Category.assoc]), coneProdApp, coprod.inr_desc,
    coneProdC_UA _ x y h, lab_mixed _ h0 h1]

/-- Labelled-point formula, `U_b × U_c`: the label of the product is the minimum label. -/
lemma tau_UU (b c : r ⟶ ⦋1⦌) (x : T ⟶ AffU B i) (y : T ⟶ AffU B j)
    (h : x ≫ pU B i = y ≫ pU B j) :
    pullback.lift (f := splitStr (σD B i r)) (g := splitStr (σD B j r))
        (x ≫ lab i b) (y ≫ lab j c) (by cp_wf) ≫
        smashQ (σD B i r) (σD B j r) ≫ coneProdApp r =
      pullback.lift x y h ≫ concatUU B i j ≫ lab (i + j) (labelMin b c) := by
  by_cases hb0 : IsConst0 b
  · rw [lift_smashQ_of_left_assoc _ _ _ (x ≫ pU B i) (by rw [lab_const0 i hb0]; simp only [Category.assoc]),
      coneProdApp, coprod.inl_desc, lab_const0 _ (labelMin_zero_left hb0), concatUU_pU',
      pullback.lift_fst_assoc]
    simp only [Category.assoc]
  by_cases hc0 : IsConst0 c
  · rw [lift_smashQ_of_right_assoc _ _ _ (y ≫ pU B j) (by rw [lab_const0 j hc0]; simp only [Category.assoc]),
      coneProdApp, coprod.inl_desc, lab_const0 _ (labelMin_zero_right hc0), concatUU_pU',
      pullback.lift_fst_assoc]
    simp only [← Category.assoc, h]
  by_cases hb1 : IsConst1 b
  · rw [liftEq (show x ≫ lab i b = (x ≫ (puncturedOpens B i).ι) ≫ inA i r ≫ coprod.inr by
      rw [lab_const1 i hb1]; simp only [Category.assoc]) rfl, tau_AU (x ≫ (puncturedOpens B i).ι) c y
      (by rw [Category.assoc]; exact h), labelMin_one_left hb1, lift_concatAU_ι_assoc]
  by_cases hc1 : IsConst1 c
  · rw [liftEq rfl (show y ≫ lab j c = (y ≫ (puncturedOpens B j).ι) ≫ inA j r ≫ coprod.inr by
      rw [lab_const1 j hc1]; simp only [Category.assoc]), tau_UA b x (y ≫ (puncturedOpens B j).ι)
      (by rw [h, Category.assoc]), labelMin_one_right hc1, lift_concatUA_ι_assoc]
  rw [liftEq (show x ≫ lab i b = (x ≫ inU i (⟨b, hb0, hb1⟩ : Mixed r)) ≫ coprod.inr by
      rw [lab_mixed i hb0 hb1]; simp only [Category.assoc])
      (show y ≫ lab j c = (y ≫ inU j (⟨c, hc0, hc1⟩ : Mixed r)) ≫ coprod.inr by
      rw [lab_mixed j hc0 hc1]; simp only [Category.assoc]),
    lift_smashQ_of_inr_assoc (x := x ≫ inU i (⟨b, hb0, hb1⟩ : Mixed r))
      (y := y ≫ inU j (⟨c, hc0, hc1⟩ : Mixed r)) (ha := rfl) (hb := rfl), coneProdApp,
    coprod.inr_desc, coneProdC_UU _ _ x y h,
    lab_mixed _ (labelMin_mixed ⟨b, hb0, hb1⟩ ⟨c, hc0, hc1⟩).1
      (labelMin_mixed ⟨b, hb0, hb1⟩ ⟨c, hc0, hc1⟩).2]
  rfl

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} (i j : ℕ)

lemma Dmap_hom (n : ℕ) {r s : SimplexCategory} (α : r ⟶ s) :
    ((sphereSplitD B n).map α).hom = coneMap (pU B n) (puncturedOpens B n).ι α := rfl

/-- The simplicial operator of `D^n`, typed on the literal complement coproducts. -/
noncomputable abbrev Dm (n : ℕ) {r s : SimplexCategory} (α : r ⟶ s) :
    SplitHom (σD B n s) (σD B n r) := (sphereSplitD B n).map α

lemma Dm_hom (n : ℕ) {r s : SimplexCategory} (α : r ⟶ s) :
    (Dm (B := B) n α).hom = coneMap (pU B n) (puncturedOpens B n).ι α := rfl

variable {i j} in
@[reassoc] lemma inl_coneProdApp (r : SimplexCategory) :
    coprod.inl ≫ coneProdApp (B := B) (i := i) (j := j) r = coprod.inl :=
  coprod.inl_desc _ _

variable {i j} in
@[reassoc] lemma inr_coneProdApp (r : SimplexCategory) :
    coprod.inr ≫ coneProdApp (B := B) (i := i) (j := j) r = coneProdC B i j r :=
  coprod.inr_desc _ _

/-- The cone product on complements lies over the first projection. -/
lemma coneProdC_str (s : SimplexCategory) :
    coneProdC B i j s ≫ splitStr (σD B (i + j) s) = pullback.fst _ _ ≫ σD B i s := by
  apply coneProd_pb_ext i j
  · intro T x y h
    rw [coneProdC_AA_assoc x y h]
    simp only [Category.assoc, inr_splitStr, eA, concatHom_over_fst, pullback.lift_fst_assoc, inA]
  · intro T x b y h
    rw [coneProdC_AU_assoc x b y h]
    simp only [inU, Category.assoc, inr_splitStr, eU, eA, inA, pullback.lift_fst_assoc]
    rw [concatAU_pU, pullback.lift_fst_assoc]
  · intro T a x y h
    rw [coneProdC_UA_assoc a x y h]
    simp only [inU, Category.assoc, inr_splitStr, eU, pullback.lift_fst_assoc]
    rw [concatUA_pU, pullback.lift_fst_assoc]
  · intro T a b x y h
    rw [coneProdC_UU_assoc a b x y h]
    simp only [inU, Category.assoc, inr_splitStr, eU, pullback.lift_fst_assoc]
    rw [concatUU_pU, pullback.lift_fst_assoc]

/-- The cone product: the simplicial pointed
`B`-morphism `τ̃_{i,j} : D^i ∧_B D^j ⟶ D^{i+j}`, given on complement points by coordinate
concatenation `A_i ×_B A_j ≅ A_{i+j}` and the minimum `a ∧ b` of the interval labels. -/
noncomputable def coneProd :
    SplitSimplicial.Hom ((sphereSplitD B i).smash (sphereSplitD B j)) (sphereSplitD B (i + j)) where
  app s :=
    { hom := coneProdApp s
      base := coprod.inl_desc _ _
      comm := by
        change coneProdApp s ≫ splitStr (σD B (i + j) s) = splitStr (pullback.fst _ _ ≫ σD B i s)
        apply coprod.hom_ext
        · rw [coneProdApp, coprod.inl_desc_assoc, inl_splitStr, inl_splitStr]
        · rw [coneProdApp, coprod.inr_desc_assoc, inr_splitStr, coneProdC_str] }
  naturality {r s} α := by
    change smashMap (Dm i α) (Dm j α) ≫ coneProdApp r =
      coneProdApp s ≫ coneMap (pU B (i + j)) (puncturedOpens B (i + j)).ι α
    apply coprod.hom_ext
    · rw [← Category.assoc, smashMap_inl, inl_coneProdApp, inl_coneProdApp_assoc, inl_coneMap]
    rw [smashMap, coprod.inr_desc_assoc, inr_coneProdApp_assoc]
    simp only [Category.assoc]
    apply coneProd_pb_ext i j
    · intro T x y h
      rw [lift_smashSec_splitProdMap_assoc,
        liftEq (show (x ≫ inA i s) ≫ coprod.inr ≫ (Dm i α).hom =
          x ≫ inA i r ≫ coprod.inr by rw [Dm_hom, Category.assoc, inA, inr_inl_coneMap])
          (show (y ≫ inA j s) ≫ coprod.inr ≫ (Dm j α).hom =
          y ≫ inA j r ≫ coprod.inr by rw [Dm_hom, Category.assoc, inA, inr_inl_coneMap]),
        tau_AA (r := r) x y h, coneProdC_AA_assoc x y h, inr_inl_coneMap]
    · intro T x b y h
      rw [lift_smashSec_splitProdMap_assoc,
        liftEq (show (x ≫ inA i s) ≫ coprod.inr ≫ (Dm i α).hom =
          x ≫ inA i r ≫ coprod.inr by rw [Dm_hom, Category.assoc, inA, inr_inl_coneMap])
          (show (y ≫ inU j b) ≫ coprod.inr ≫ (Dm j α).hom =
          y ≫ lab j (α ≫ b.1) by simp only [Dm_hom, inU, Category.assoc, ι_inr_inr_coneMap]),
        tau_AU (r := r) x (α ≫ b.1) y h, coneProdC_AU_assoc x b y h]
      simp only [inU, Category.assoc, ι_inr_inr_coneMap]
    · intro T a x y h
      rw [lift_smashSec_splitProdMap_assoc,
        liftEq (show (x ≫ inU i a) ≫ coprod.inr ≫ (Dm i α).hom =
          x ≫ lab i (α ≫ a.1) by simp only [Dm_hom, inU, Category.assoc, ι_inr_inr_coneMap])
          (show (y ≫ inA j s) ≫ coprod.inr ≫ (Dm j α).hom =
          y ≫ inA j r ≫ coprod.inr by rw [Dm_hom, Category.assoc, inA, inr_inl_coneMap]),
        tau_UA (r := r) (α ≫ a.1) x y h, coneProdC_UA_assoc a x y h]
      simp only [inU, Category.assoc, ι_inr_inr_coneMap]
    · intro T a b x y h
      rw [lift_smashSec_splitProdMap_assoc,
        liftEq (show (x ≫ inU i a) ≫ coprod.inr ≫ (Dm i α).hom =
          x ≫ lab i (α ≫ a.1) by simp only [Dm_hom, inU, Category.assoc, ι_inr_inr_coneMap])
          (show (y ≫ inU j b) ≫ coprod.inr ≫ (Dm j α).hom =
          y ≫ lab j (α ≫ b.1) by simp only [Dm_hom, inU, Category.assoc, ι_inr_inr_coneMap]),
        tau_UU (r := r) (α ≫ a.1) (α ≫ b.1) x y h, coneProdC_UU_assoc a b x y h]
      simp only [inU, Category.assoc, ι_inr_inr_coneMap]
      rw [← comp_labelMin]
      rfl

end StableAdams.AlgebraicPermutativeCategories
