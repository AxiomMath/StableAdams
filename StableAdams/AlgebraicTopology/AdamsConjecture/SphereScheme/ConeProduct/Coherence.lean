module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate reindexing of `D^n` and the coherence of the cone product
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {m n : ℕ}

/-- Coordinate reindexing `A_m ⟶ A_n`, the `k`-th output coordinate being the `e k`-th input. -/
noncomputable abbrev reA (B : Scheme.{0}) (e : Fin n → Fin m) : AffA B m ⟶ AffA B n :=
  AffineSpace.reindex e B

lemma reA_over (e : Fin n → Fin m) : reA B e ≫ pA B n = pA B m := AffineSpace.reindex_over _ _

/-- A coordinate bijection preserves the punctured locus. -/
lemma reA_factors (e : Fin n ≃ Fin m) :
    ∃ g : AffU B m ⟶ AffU B n, g ≫ (puncturedOpens B n).ι = (puncturedOpens B m).ι ≫ reA B e := by
  rw [factors_through_punctured_iff]
  have h := (factors_through_punctured_iff B (puncturedOpens B m).ι).mp ⟨𝟙 _, Category.id_comp _⟩
  refine Eq.trans ?_ h
  rw [← e.iSup_comp]
  refine iSup_congr fun r => ?_
  congr 1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord]

/-- The induced map `U_m ⟶ U_n`. -/
noncomputable def reU (B : Scheme.{0}) (e : Fin n ≃ Fin m) : AffU B m ⟶ AffU B n :=
  IsOpenImmersion.lift (puncturedOpens B n).ι ((puncturedOpens B m).ι ≫ reA B e)
    (by obtain ⟨g, hg⟩ := reA_factors (B := B) e; exact range_subset_of_factor g hg)

@[reassoc (attr := simp)] lemma reU_ι (e : Fin n ≃ Fin m) :
    reU B e ≫ (puncturedOpens B n).ι = (puncturedOpens B m).ι ≫ reA B e :=
  IsOpenImmersion.lift_fac _ _ _

lemma reU_over (e : Fin n ≃ Fin m) : reU B e ≫ pU B n = pU B m := by
  change reU B e ≫ (puncturedOpens B n).ι ≫ pA B n = (puncturedOpens B m).ι ≫ pA B m
  rw [reU_ι_assoc, reA_over]

/-- The degreewise map of `D` induced by a coordinate bijection. -/
noncomputable abbrev permApp (e : Fin n ≃ Fin m) (s : SimplexCategory) :
    DTarget B m s ⟶ DTarget B n s :=
  coneHomApp (reU B e) (reA B e) s

variable {T : Scheme.{0}}

@[reassoc] lemma inA_inr_permApp (e : Fin n ≃ Fin m) (s : SimplexCategory) :
    inA (B := B) m s ≫ coprod.inr ≫ permApp e s = reA B e ≫ inA n s ≫ coprod.inr := by
  rw [permApp, coneHomApp, coprod.inr_desc, inA, coprod.inl_desc]

@[reassoc] lemma lab_permApp (e : Fin n ≃ Fin m) {s : SimplexCategory} (c : s ⟶ ⦋1⦌) :
    lab (B := B) m c ≫ permApp e s = reU B e ≫ lab n c :=
  coneLabelMap_coneHomApp (pU B m) (puncturedOpens B m).ι (pU B n) (puncturedOpens B n).ι
    (reU B e) (reA B e) (reU_ι e).symm (reU_over e) c

/-- The coordinates of a map to affine space. -/
noncomputable def cd (f : T ⟶ AffA B n) (k : Fin n) : Γ(T, ⊤) := f.appTop (AffineSpace.coord B k)

lemma aff_ext {f g : T ⟶ AffA B n} (h₁ : f ≫ pA B n = g ≫ pA B n) (h₂ : cd f = cd g) : f = g :=
  AffineSpace.hom_ext h₁ fun k => congrFun h₂ k

lemma cd_reA (f : T ⟶ AffA B m) (e : Fin n → Fin m) : cd (f ≫ reA B e) = cd f ∘ e := by
  funext k
  rw [cd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord]; rfl

lemma cd_concat {i j : ℕ} (a : T ⟶ AffA B i) (b : T ⟶ AffA B j) (h : a ≫ pA B i = b ≫ pA B j) :
    cd (pullback.lift a b h ≫ concatHom B i j) = Fin.append (cd a) (cd b) := by
  funext k
  rw [cd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, concatHom_appTop_coord]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k
  · rw [Fin.append_left, Fin.append_left, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      pullback.lift_fst]; rfl
  · rw [Fin.append_right, Fin.append_right, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      pullback.lift_snd]; rfl

@[reassoc] lemma lift_concat_over {i j : ℕ} (a : T ⟶ AffA B i) (b : T ⟶ AffA B j)
    (h : a ≫ pA B i = b ≫ pA B j) :
    pullback.lift a b h ≫ concatHom B i j ≫ pA B (i + j) = a ≫ pA B i := by
  rw [concatHom_over_fst, pullback.lift_fst_assoc]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {n : ℕ} {s : SimplexCategory}

/-- A pure complement point of `D^n_s`: in the `A_n` summand, or in one `U_n` summand. -/
def IsPure {T : Scheme.{0}} (q : T ⟶ AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n) : Prop :=
  (∃ x : T ⟶ AffA B n, q = x ≫ inA n s) ∨ ∃ (a : Mixed s) (x : T ⟶ AffU B n), q = x ≫ inU n a

lemma IsPure.comp {T T' : Scheme.{0}} {q : T ⟶ AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n}
    (h : IsPure q) (r : T' ⟶ T) : IsPure (r ≫ q) := by
  rcases h with ⟨x, rfl⟩ | ⟨a, x, rfl⟩
  · exact Or.inl ⟨r ≫ x, (Category.assoc _ _ _).symm⟩
  · exact Or.inr ⟨a, r ≫ x, (Category.assoc _ _ _).symm⟩

/-- Maps are determined on points whose given coordinate is pure. -/
lemma pure_ext {T W : Scheme.{0}} (c : T ⟶ AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n)
    {u w : T ⟶ W} (h : ∀ {P : Scheme.{0}} (q : P ⟶ T), IsPure (q ≫ c) → q ≫ u = q ≫ w) :
    u = w := by
  refine hom_ext_coprod c (fun q x hx => h q (Or.inl ⟨x, hx⟩)) (fun q x hx => ?_)
  refine hom_ext_sigma x (fun a P r y hy => ?_)
  rw [← Category.assoc, ← Category.assoc]
  refine h (r ≫ q) (Or.inr ⟨a, y, ?_⟩)
  rw [Category.assoc, hx, ← Category.assoc, hy, Category.assoc]

variable {i j k : ℕ}

/-- Maps are determined on points with three pure coordinates. -/
lemma pure_ext3 {T W : Scheme.{0}} (c₁ : T ⟶ AffA B i ⨿ ∐ fun _ : Mixed s => AffU B i)
    (c₂ : T ⟶ AffA B j ⨿ ∐ fun _ : Mixed s => AffU B j)
    (c₃ : T ⟶ AffA B k ⨿ ∐ fun _ : Mixed s => AffU B k) {u w : T ⟶ W}
    (h : ∀ {P : Scheme.{0}} (q : P ⟶ T), IsPure (q ≫ c₁) → IsPure (q ≫ c₂) → IsPure (q ≫ c₃) →
      q ≫ u = q ≫ w) : u = w :=
  pure_ext c₁ fun q₁ h₁ => pure_ext (q₁ ≫ c₂) fun q₂ h₂ => pure_ext (q₂ ≫ q₁ ≫ c₃) fun q₃ h₃ => by
    have := h (q₃ ≫ q₂ ≫ q₁) (by simpa only [Category.assoc] using (h₁.comp q₂).comp q₃)
      (by simpa only [Category.assoc] using h₂.comp q₃) (by simpa only [Category.assoc] using h₃)
    simpa only [Category.assoc] using this

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}}

/-- The degree-`s` cone product as a pointed map on the literal complement coproducts. -/
noncomputable def cpSH (i j : ℕ) (s : SimplexCategory) :
    SplitHom (pullback.fst (σD B i s) (σD B j s) ≫ σD B i s) (σD B (i + j) s) where
  hom := coneProdApp s
  base := coprod.inl_desc _ _
  comm := ((coneProd (B := B) i j).app s).comm

lemma cpSH_hom (i j : ℕ) (s : SimplexCategory) : (cpSH (B := B) i j s).hom = coneProdApp s := rfl

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {i j k : ℕ} {s : SimplexCategory} {T : Scheme.{0}}

variable (q : T ⟶ pullback (pullback.fst (σD B i s) (σD B j s) ≫ σD B i s) (σD B k s))

lemma cnd3 : q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ σD B i s = q ≫ pullback.snd _ _ ≫ σD B k s := by
  have := q ≫= pullback.condition (f := pullback.fst (σD B i s) (σD B j s) ≫ σD B i s)
    (g := σD B k s)
  simpa only [Category.assoc] using this

lemma cnd12 : q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ σD B i s =
    q ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ σD B j s := by
  have := (q ≫ pullback.fst _ _) ≫= pullback.condition (f := σD B i s) (g := σD B j s)
  simpa only [Category.assoc] using this

lemma cnd23 : q ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ σD B j s = q ≫ pullback.snd _ _ ≫ σD B k s :=
  (cnd12 q).symm.trans (cnd3 q)

/-- The inner `(j, k)`-pair of a triple point. -/
noncomputable abbrev pr23 : T ⟶ pullback (σD B j s) (σD B k s) :=
  pullback.lift (q ≫ pullback.fst _ _ ≫ pullback.snd _ _) (q ≫ pullback.snd _ _) (by
    simp only [Category.assoc]; exact cnd23 q)

/-- The left composite `τ̃ ∘ (τ̃ ∧ 1)` on an arbitrary complement point. -/
lemma assocL_pt :
    q ≫ smashSec (pullback.fst (σD B i s) (σD B j s) ≫ σD B i s) (σD B k s) ≫
        splitProdMap (cpSH i j s) (SplitHom.id (σD B k s)) ≫ smashQ (σD B (i + j) s) (σD B k s) ≫
          coneProdApp s =
      pullback.lift ((q ≫ pullback.fst _ _) ≫ coneProdC B i j s)
        ((q ≫ pullback.snd _ _) ≫ coprod.inr) (by
          simp only [Category.assoc, coneProdC_str, inr_splitStr]; exact cnd3 q) ≫
        smashQ (σD B (i + j) s) (σD B k s) ≫ coneProdApp s := by
  have e : q = pullback.lift (q ≫ pullback.fst _ _) (q ≫ pullback.snd _ _)
      (by simp only [Category.assoc]; exact cnd3 q) := by
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd]
  conv_lhs => rw [e]
  rw [lift_smashSec_splitProdMap_assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [pullback.lift_fst, cpSH_hom, Category.assoc, inr_coneProdApp]
  · simp only [pullback.lift_snd, SplitHom.id, Category.comp_id]

set_option maxHeartbeats 2000000 in
/-- The right composite `τ̃ ∘ (1 ∧ τ̃) ∘ α` on an arbitrary complement point. -/
@[reassoc] lemma assocR_pt :
    q ≫ assocC (σD B i s) (σD B j s) (σD B k s) ≫
        smashSec (σD B i s) (pullback.fst (σD B j s) (σD B k s) ≫ σD B j s) ≫
          splitProdMap (SplitHom.id (σD B i s)) (cpSH j k s) ≫
            smashQ (σD B i s) (σD B (j + k) s) ≫ coneProdApp s =
      pullback.lift ((q ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ coprod.inr)
        (pr23 q ≫ coneProdC B j k s) (by
          simp only [Category.assoc, coneProdC_str, inr_splitStr, pullback.lift_fst_assoc]
          exact cnd12 q) ≫
        smashQ (σD B i s) (σD B (j + k) s) ≫ coneProdApp s := by
  have e : q ≫ assocC (σD B i s) (σD B j s) (σD B k s) =
      pullback.lift (q ≫ pullback.fst _ _ ≫ pullback.fst _ _) (pr23 q)
        (by simp only [pullback.lift_fst_assoc, Category.assoc]; exact cnd12 q) := by
    apply pullback.hom_ext
    · rw [Category.assoc, assocC_fst, pullback.lift_fst]
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, assocC_snd_fst, pullback.lift_snd, pr23,
          pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, assocC_snd_snd, pullback.lift_snd, pr23,
          pullback.lift_snd]
  rw [reassoc_of% e, lift_smashSec_splitProdMap_assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [pullback.lift_fst, SplitHom.id, Category.comp_id]
  · simp only [pullback.lift_snd, cpSH_hom, Category.assoc, inr_coneProdApp]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {T : Scheme.{0}}

/-- A point of the `A_n` summand of `D^n_s`. -/
noncomputable def KA (n : ℕ) (s : SimplexCategory) (X : T ⟶ AffA B n) : T ⟶ DTarget B n s :=
  X ≫ inA n s ≫ coprod.inr

/-- A point of `U_n` placed by the label `c` (basepoint, `A_n`, or a `U_n` summand). -/
noncomputable def KU (n : ℕ) {s : SimplexCategory} (c : s ⟶ ⦋1⦌) (X : T ⟶ AffU B n) :
    T ⟶ DTarget B n s :=
  X ≫ lab n c

variable {i j : ℕ} {s : SimplexCategory}

lemma KA_str (n : ℕ) (X : T ⟶ AffA B n) : KA n s X ≫ splitStr (σD B n s) = X ≫ pA B n := by
  simp only [KA, Category.assoc, inA_inr_str]

lemma KU_str (n : ℕ) (c : s ⟶ ⦋1⦌) (X : T ⟶ AffU B n) :
    KU n c X ≫ splitStr (σD B n s) = X ≫ pU B n := by
  simp only [KU, Category.assoc, lab_str]

@[reassoc] lemma tauK_AA (x : T ⟶ AffA B i) (y : T ⟶ AffA B j) (h : x ≫ pA B i = y ≫ pA B j) :
    pullback.lift (KA i s x) (KA j s y) (by rw [KA_str, KA_str, h]) ≫
        smashQ (σD B i s) (σD B j s) ≫ coneProdApp s =
      KA (i + j) s (pullback.lift x y h ≫ concatHom B i j) := by
  simp only [KA, Category.assoc]; exact tau_AA x y h

@[reassoc] lemma tauK_AU (x : T ⟶ AffA B i) (c : s ⟶ ⦋1⦌) (y : T ⟶ AffU B j) (h : x ≫ pA B i = y ≫ pU B j) :
    pullback.lift (KA i s x) (KU j c y) (by rw [KA_str, KU_str, h]) ≫
        smashQ (σD B i s) (σD B j s) ≫ coneProdApp s =
      KU (i + j) c (pullback.lift x y h ≫ concatAU B i j) := by
  simp only [KA, KU, Category.assoc]; exact tau_AU x c y h

@[reassoc] lemma tauK_UA (b : s ⟶ ⦋1⦌) (x : T ⟶ AffU B i) (y : T ⟶ AffA B j) (h : x ≫ pU B i = y ≫ pA B j) :
    pullback.lift (KU i b x) (KA j s y) (by rw [KU_str, KA_str, h]) ≫
        smashQ (σD B i s) (σD B j s) ≫ coneProdApp s =
      KU (i + j) b (pullback.lift x y h ≫ concatUA B i j) := by
  simp only [KA, KU, Category.assoc]; exact tau_UA b x y h

@[reassoc] lemma tauK_UU (b c : s ⟶ ⦋1⦌) (x : T ⟶ AffU B i) (y : T ⟶ AffU B j)
    (h : x ≫ pU B i = y ≫ pU B j) :
    pullback.lift (KU i b x) (KU j c y) (by rw [KU_str, KU_str, h]) ≫
        smashQ (σD B i s) (σD B j s) ≫ coneProdApp s =
      KU (i + j) (labelMin b c) (pullback.lift x y h ≫ concatUU B i j) := by
  simp only [KU, Category.assoc]; exact tau_UU b c x y h

lemma inA_inr_KA (n : ℕ) (x : T ⟶ AffA B n) : (x ≫ inA n s) ≫ coprod.inr = KA n s x := by
  simp only [KA, Category.assoc]

lemma inU_inr_KU (n : ℕ) (a : Mixed s) (x : T ⟶ AffU B n) :
    (x ≫ inU n a) ≫ coprod.inr = KU n a.1 x := by
  simp only [KU, lab_mixed n a.2.1 a.2.2, inU, Category.assoc]

@[reassoc] lemma KA_permApp {m n : ℕ} (e : Fin n ≃ Fin m) (X : T ⟶ AffA B m) :
    KA m s X ≫ permApp e s = KA n s (X ≫ reA B e) := by
  simp only [KA, Category.assoc, inA_inr_permApp]

@[reassoc] lemma KU_permApp {m n : ℕ} (e : Fin n ≃ Fin m) (c : s ⟶ ⦋1⦌) (X : T ⟶ AffU B m) :
    KU m c X ≫ permApp e s = KU n c (X ≫ reU B e) := by
  simp only [KU, Category.assoc, lab_permApp]

lemma pt_cond {X Y Z W₁ W₂ : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} (r : T ⟶ pullback f g)
    {x : T ⟶ W₁} {y : T ⟶ W₂} {kx : W₁ ⟶ X} {ky : W₂ ⟶ Y} (hx : r ≫ pullback.fst _ _ = x ≫ kx)
    (hy : r ≫ pullback.snd _ _ = y ≫ ky) : x ≫ kx ≫ f = y ≫ ky ≫ g := by
  rw [← Category.assoc, ← hx, ← Category.assoc, ← hy, Category.assoc, Category.assoc,
    pullback.condition]

variable (r : T ⟶ pullback (σD B i s) (σD B j s))

lemma pairK_AA (x : T ⟶ AffA B i) (y : T ⟶ AffA B j) (hx : r ≫ pullback.fst _ _ = x ≫ inA i s)
    (hy : r ≫ pullback.snd _ _ = y ≫ inA j s) :
    r ≫ coneProdC B i j s = KA (i + j) s (pullback.lift x y (by
      have := pt_cond r hx hy; rwa [inA_σD, inA_σD] at this) ≫ concatHom B i j) := by
  have e : r = pullback.lift (x ≫ inA i s) (y ≫ inA j s)
      (by rw [← hx, ← hy, Category.assoc, Category.assoc, pullback.condition]) :=
    pullback.hom_ext (hx.trans (pullback.lift_fst _ _ _).symm) (hy.trans (pullback.lift_snd _ _ _).symm)
  refine (congrArg (· ≫ coneProdC B i j s) e).trans ?_
  have hc := pt_cond r hx hy
  rw [inA_σD, inA_σD] at hc
  rw [coneProdC_AA x y hc]
  simp only [KA, Category.assoc]

lemma pairK_AU (x : T ⟶ AffA B i) (b : Mixed s) (y : T ⟶ AffU B j)
    (hx : r ≫ pullback.fst _ _ = x ≫ inA i s) (hy : r ≫ pullback.snd _ _ = y ≫ inU j b) :
    r ≫ coneProdC B i j s = KU (i + j) b.1 (pullback.lift x y (by
      have := pt_cond r hx hy; rwa [inA_σD, inU_σD] at this) ≫ concatAU B i j) := by
  have e : r = pullback.lift (x ≫ inA i s) (y ≫ inU j b)
      (by rw [← hx, ← hy, Category.assoc, Category.assoc, pullback.condition]) :=
    pullback.hom_ext (hx.trans (pullback.lift_fst _ _ _).symm) (hy.trans (pullback.lift_snd _ _ _).symm)
  refine (congrArg (· ≫ coneProdC B i j s) e).trans ?_
  have hc := pt_cond r hx hy
  rw [inA_σD, inU_σD] at hc
  rw [coneProdC_AU x b y hc]
  simp only [KU, lab_mixed _ b.2.1 b.2.2, inU, Category.assoc]

lemma pairK_UA (a : Mixed s) (x : T ⟶ AffU B i) (y : T ⟶ AffA B j)
    (hx : r ≫ pullback.fst _ _ = x ≫ inU i a) (hy : r ≫ pullback.snd _ _ = y ≫ inA j s) :
    r ≫ coneProdC B i j s = KU (i + j) a.1 (pullback.lift x y (by
      have := pt_cond r hx hy; rwa [inU_σD, inA_σD] at this) ≫ concatUA B i j) := by
  have e : r = pullback.lift (x ≫ inU i a) (y ≫ inA j s)
      (by rw [← hx, ← hy, Category.assoc, Category.assoc, pullback.condition]) :=
    pullback.hom_ext (hx.trans (pullback.lift_fst _ _ _).symm) (hy.trans (pullback.lift_snd _ _ _).symm)
  refine (congrArg (· ≫ coneProdC B i j s) e).trans ?_
  have hc := pt_cond r hx hy
  rw [inU_σD, inA_σD] at hc
  rw [coneProdC_UA a x y hc]
  simp only [KU, lab_mixed _ a.2.1 a.2.2, inU, Category.assoc]

lemma pairK_UU (a b : Mixed s) (x : T ⟶ AffU B i) (y : T ⟶ AffU B j)
    (hx : r ≫ pullback.fst _ _ = x ≫ inU i a) (hy : r ≫ pullback.snd _ _ = y ≫ inU j b) :
    r ≫ coneProdC B i j s = KU (i + j) (labelMin a.1 b.1) (pullback.lift x y (by
      have := pt_cond r hx hy; rwa [inU_σD, inU_σD] at this) ≫ concatUU B i j) := by
  have e : r = pullback.lift (x ≫ inU i a) (y ≫ inU j b)
      (by rw [← hx, ← hy, Category.assoc, Category.assoc, pullback.condition]) :=
    pullback.hom_ext (hx.trans (pullback.lift_fst _ _ _).symm) (hy.trans (pullback.lift_snd _ _ _).symm)
  refine (congrArg (· ≫ coneProdC B i j s) e).trans ?_
  have hc := pt_cond r hx hy
  rw [inU_σD, inU_σD] at hc
  rw [coneProdC_UU a b x y hc]
  simp only [KU, lab_mixed _ (labelMin_mixed a b).1 (labelMin_mixed a b).2, inU, Category.assoc]
  rfl

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {T : Scheme.{0}} {i j : ℕ}

@[reassoc] lemma lift_concatUU_hom (x : T ⟶ AffU B i) (y : T ⟶ AffU B j)
    (h : x ≫ pU B i = y ≫ pU B j) :
    pullback.lift x y h ≫ concatUU B i j ≫ (puncturedOpens B (i + j)).ι =
      pullback.lift (x ≫ (puncturedOpens B i).ι) (y ≫ (puncturedOpens B j).ι)
        (by simp only [Category.assoc]; exact h) ≫ concatHom B i j := by
  rw [concatUU_ι, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> pb_simp

lemma U_ext {n : ℕ} {X Y : T ⟶ AffU B n}
    (h : X ≫ (puncturedOpens B n).ι = Y ≫ (puncturedOpens B n).ι) : X = Y :=
  (cancel_mono _).mp h

lemma labelMin_assoc {s : SimplexCategory} (a b c : s ⟶ ⦋1⦌) :
    labelMin (labelMin a b) c = labelMin a (labelMin b c) := by
  ext r : 3
  simp only [labelMin_apply, min_assoc]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {T : Scheme.{0}} {i j : ℕ}

lemma cd_concatAU (x : T ⟶ AffA B i) (y : T ⟶ AffU B j) (h : x ≫ pA B i = y ≫ pU B j) :
    cd (pullback.lift x y h ≫ concatAU B i j ≫ (puncturedOpens B (i + j)).ι) =
      Fin.append (cd x) (cd (y ≫ (puncturedOpens B j).ι)) := by
  rw [lift_concatAU_hom, cd_concat]

lemma cd_concatUA (x : T ⟶ AffU B i) (y : T ⟶ AffA B j) (h : x ≫ pU B i = y ≫ pA B j) :
    cd (pullback.lift x y h ≫ concatUA B i j ≫ (puncturedOpens B (i + j)).ι) =
      Fin.append (cd (x ≫ (puncturedOpens B i).ι)) (cd y) := by
  rw [lift_concatUA_hom, cd_concat]

lemma cd_concatUU (x : T ⟶ AffU B i) (y : T ⟶ AffU B j) (h : x ≫ pU B i = y ≫ pU B j) :
    cd (pullback.lift x y h ≫ concatUU B i j ≫ (puncturedOpens B (i + j)).ι) =
      Fin.append (cd (x ≫ (puncturedOpens B i).ι)) (cd (y ≫ (puncturedOpens B j).ι)) := by
  rw [lift_concatUU_hom, cd_concat]

lemma cd_reA' {m n : ℕ} {W : Scheme.{0}} (f : T ⟶ W) (g : W ⟶ AffA B m) (e : Fin n → Fin m) :
    cd (f ≫ g ≫ reA B e) = cd (f ≫ g) ∘ e := by
  rw [← Category.assoc, cd_reA]

@[reassoc] lemma lift_concatAU_over (x : T ⟶ AffA B i) (y : T ⟶ AffU B j)
    (h : x ≫ pA B i = y ≫ pU B j) :
    pullback.lift x y h ≫ concatAU B i j ≫ (puncturedOpens B (i + j)).ι ≫ pA B (i + j) =
      x ≫ pA B i := by
  rw [lift_concatAU_hom_assoc, lift_concat_over]

@[reassoc] lemma lift_concatUA_over (x : T ⟶ AffU B i) (y : T ⟶ AffA B j)
    (h : x ≫ pU B i = y ≫ pA B j) :
    pullback.lift x y h ≫ concatUA B i j ≫ (puncturedOpens B (i + j)).ι ≫ pA B (i + j) =
      x ≫ (puncturedOpens B i).ι ≫ pA B i := by
  rw [lift_concatUA_hom_assoc, lift_concat_over, Category.assoc]

@[reassoc] lemma lift_concatUU_over (x : T ⟶ AffU B i) (y : T ⟶ AffU B j)
    (h : x ≫ pU B i = y ≫ pU B j) :
    pullback.lift x y h ≫ concatUU B i j ≫ (puncturedOpens B (i + j)).ι ≫ pA B (i + j) =
      x ≫ (puncturedOpens B i).ι ≫ pA B i := by
  rw [lift_concatUU_hom_assoc, lift_concat_over, Category.assoc]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {T : Scheme.{0}} {m n : ℕ}

lemma cd_reU (X : T ⟶ AffU B m) (e : Fin n ≃ Fin m) :
    cd (X ≫ reU B e ≫ (puncturedOpens B n).ι) = cd (X ≫ (puncturedOpens B m).ι) ∘ e := by
  rw [reU_ι, ← Category.assoc, cd_reA]

lemma cd_reU' {W : Scheme.{0}} (f : T ⟶ W) (g : W ⟶ AffU B m) (e : Fin n ≃ Fin m) :
    cd (f ≫ g ≫ reU B e ≫ (puncturedOpens B n).ι) = cd (f ≫ g ≫ (puncturedOpens B m).ι) ∘ e := by
  rw [← Category.assoc f, cd_reU, Category.assoc]

@[reassoc] lemma reU_over' (e : Fin n ≃ Fin m) :
    reU B e ≫ (puncturedOpens B n).ι ≫ pA B n = (puncturedOpens B m).ι ≫ pA B m := by
  rw [reU_ι_assoc, reA_over]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}}

/-- Side conditions of the associativity computation. -/
macro "cnd_tac" : tactic => `(tactic| first
  | assumption
  | (rw [Category.assoc, lift_concat_over]; assumption)
  | (rw [Category.assoc, concatAU_pU, pullback.lift_fst_assoc]; assumption)
  | (rw [Category.assoc, concatUA_pU, pullback.lift_fst_assoc]; assumption)
  | (rw [Category.assoc, concatUU_pU, pullback.lift_fst_assoc]; assumption))

/-- Final coordinate comparison of the associativity computation. -/
macro "aff_tac" : tactic => `(tactic| (apply aff_ext <;> [(simp only [Category.assoc, reA_over,
    reU_over', reU_over'_assoc, lift_concat_over, lift_concat_over_assoc, lift_concatAU_over, lift_concatUA_over,
    lift_concatUU_over, lift_concatAU_over_assoc, lift_concatUA_over_assoc,
    lift_concatUU_over_assoc, pullback.lift_fst_assoc]); (simp only [Category.assoc, cd_reU, cd_reU',
    cd_reA, cd_reA', cd_concat, cd_concatAU, cd_concatUA, cd_concatUU, Fin.append_assoc]; rfl)]))

set_option maxHeartbeats 4000000 in
/-- Degreewise associativity of the cone product, under the coordinate identification
`A_{(i+j)+k} = A_{i+(j+k)}`. -/
theorem coneProd_assoc_app (i j k : ℕ) (s : SimplexCategory) :
    smashMap (cpSH (B := B) i j s) (SplitHom.id (σD B k s)) ≫ coneProdApp s =
      coprod.map (𝟙 B) (assocC (σD B i s) (σD B j s) (σD B k s)) ≫
        smashMap (SplitHom.id (σD B i s)) (cpSH j k s) ≫ coneProdApp s ≫
          permApp (finCongr (Nat.add_assoc i j k)) s := by
  apply coprod.hom_ext
  · rw [← Category.assoc, smashMap_inl, inl_coneProdApp, coprod.inl_map_assoc, Category.id_comp,
      ← Category.assoc, smashMap_inl, inl_coneProdApp_assoc, permApp, coneHomApp, coprod.inl_desc]
  rw [smashMap, coprod.inr_desc_assoc, coprod.inr_map_assoc, smashMap, coprod.inr_desc_assoc]
  simp only [Category.assoc]
  apply pure_ext3 (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.fst _ _ ≫ pullback.snd _ _)
    (pullback.snd _ _)
  intro P q h₁ h₂ h₃
  rw [assocL_pt, assocR_pt_assoc]
  have c12 := cnd12 q
  have c3 := cnd3 q
  rcases h₁ with ⟨x, hx⟩ | ⟨a, x, hx⟩ <;> rcases h₂ with ⟨y, hy⟩ | ⟨b, y, hy⟩ <;>
    rcases h₃ with ⟨z, hz⟩ | ⟨c, z, hz⟩ <;>
    rw [reassoc_of% hx] at c12 c3 <;> rw [reassoc_of% hy] at c12 <;> rw [reassoc_of% hz] at c3 <;>
    simp only [inA, inU, Category.assoc, eA, eU] at c12 c3
  · -- A A A
    rw [liftEq (pairK_AA (q ≫ pullback.fst _ _) x y ((Category.assoc _ _ _).trans hx)
        ((Category.assoc _ _ _).trans hy)) (by rw [hz, inA_inr_KA]),
      tauK_AA _ _ (by cnd_tac)]
    rw [liftEq (show q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr = KA i s x by
        rw [reassoc_of% hx]; rfl)
        (pairK_AA (pr23 q) y z
        (by rw [pullback.lift_fst]; exact hy) (by rw [pullback.lift_snd]; exact hz)),
      tauK_AA_assoc _ _ (by cnd_tac), KA_permApp]
    congr 1
    aff_tac
  · -- A A U
    rw [liftEq (pairK_AA (q ≫ pullback.fst _ _) x y ((Category.assoc _ _ _).trans hx)
        ((Category.assoc _ _ _).trans hy)) (by rw [hz, inU_inr_KU]),
      tauK_AU _ _ _ (by cnd_tac)]
    rw [liftEq (show q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr = KA i s x by
        rw [reassoc_of% hx]; rfl)
        (pairK_AU (pr23 q) y c z
        (by rw [pullback.lift_fst]; exact hy) (by rw [pullback.lift_snd]; exact hz)),
      tauK_AU_assoc _ _ _ (by cnd_tac), KU_permApp]
    congr 1
    apply U_ext
    aff_tac
  · -- A U A
    rw [liftEq (pairK_AU (q ≫ pullback.fst _ _) x b y ((Category.assoc _ _ _).trans hx)
        ((Category.assoc _ _ _).trans hy)) (by rw [hz, inA_inr_KA]),
      tauK_UA _ _ _ (by cnd_tac)]
    rw [liftEq (show q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr = KA i s x by
        rw [reassoc_of% hx]; rfl)
        (pairK_UA (pr23 q) b y z
        (by rw [pullback.lift_fst]; exact hy) (by rw [pullback.lift_snd]; exact hz)),
      tauK_AU_assoc _ _ _ (by cnd_tac), KU_permApp]
    congr 1
    apply U_ext
    aff_tac
  · -- A U U
    rw [liftEq (pairK_AU (q ≫ pullback.fst _ _) x b y ((Category.assoc _ _ _).trans hx)
        ((Category.assoc _ _ _).trans hy)) (by rw [hz, inU_inr_KU]),
      tauK_UU _ _ _ _ (by cnd_tac)]
    rw [liftEq (show q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr = KA i s x by
        rw [reassoc_of% hx]; rfl)
        (pairK_UU (pr23 q) b c y z
        (by rw [pullback.lift_fst]; exact hy) (by rw [pullback.lift_snd]; exact hz)),
      tauK_AU_assoc _ _ _ (by cnd_tac), KU_permApp]
    congr 1
    apply U_ext
    aff_tac
  · -- U A A
    rw [liftEq (pairK_UA (q ≫ pullback.fst _ _) a x y ((Category.assoc _ _ _).trans hx)
        ((Category.assoc _ _ _).trans hy)) (by rw [hz, inA_inr_KA]),
      tauK_UA _ _ _ (by cnd_tac)]
    rw [liftEq (show q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr = KU i a.1 x by
        rw [reassoc_of% hx]; simp only [KU, lab_mixed i a.2.1 a.2.2, inU, Category.assoc])
        (pairK_AA (pr23 q) y z
        (by rw [pullback.lift_fst]; exact hy) (by rw [pullback.lift_snd]; exact hz)),
      tauK_UA_assoc _ _ _ (by cnd_tac), KU_permApp]
    congr 1
    apply U_ext
    aff_tac
  · -- U A U
    rw [liftEq (pairK_UA (q ≫ pullback.fst _ _) a x y ((Category.assoc _ _ _).trans hx)
        ((Category.assoc _ _ _).trans hy)) (by rw [hz, inU_inr_KU]),
      tauK_UU _ _ _ _ (by cnd_tac)]
    rw [liftEq (show q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr = KU i a.1 x by
        rw [reassoc_of% hx]; simp only [KU, lab_mixed i a.2.1 a.2.2, inU, Category.assoc])
        (pairK_AU (pr23 q) y c z
        (by rw [pullback.lift_fst]; exact hy) (by rw [pullback.lift_snd]; exact hz)),
      tauK_UU_assoc _ _ _ _ (by cnd_tac), KU_permApp]
    congr 1
    apply U_ext
    aff_tac
  · -- U U A
    rw [liftEq (pairK_UU (q ≫ pullback.fst _ _) a b x y ((Category.assoc _ _ _).trans hx)
        ((Category.assoc _ _ _).trans hy)) (by rw [hz, inA_inr_KA]),
      tauK_UA _ _ _ (by cnd_tac)]
    rw [liftEq (show q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr = KU i a.1 x by
        rw [reassoc_of% hx]; simp only [KU, lab_mixed i a.2.1 a.2.2, inU, Category.assoc])
        (pairK_UA (pr23 q) b y z
        (by rw [pullback.lift_fst]; exact hy) (by rw [pullback.lift_snd]; exact hz)),
      tauK_UU_assoc _ _ _ _ (by cnd_tac), KU_permApp]
    congr 1
    apply U_ext
    aff_tac
  · -- U U U
    rw [liftEq (pairK_UU (q ≫ pullback.fst _ _) a b x y ((Category.assoc _ _ _).trans hx)
        ((Category.assoc _ _ _).trans hy)) (by rw [hz, inU_inr_KU]),
      tauK_UU _ _ _ _ (by cnd_tac)]
    rw [liftEq (show q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr = KU i a.1 x by
        rw [reassoc_of% hx]; simp only [KU, lab_mixed i a.2.1 a.2.2, inU, Category.assoc])
        (pairK_UU (pr23 q) b c y z
        (by rw [pullback.lift_fst]; exact hy) (by rw [pullback.lift_snd]; exact hz)),
      tauK_UU_assoc _ _ _ _ (by cnd_tac), KU_permApp]
    rw [labelMin_assoc]
    congr 1
    apply U_ext
    aff_tac

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {T : Scheme.{0}}

lemma append_comp_finAddFlip {α : Type*} {i j : ℕ} (u : Fin i → α) (v : Fin j → α) :
    Fin.append u v ∘ finAddFlip = Fin.append v u := by
  funext k
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k
  · rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
  · rw [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

lemma labelMin_comm {s : SimplexCategory} (a b : s ⟶ ⦋1⦌) : labelMin a b = labelMin b a := by
  ext r : 3
  simp only [labelMin_apply, min_comm]

lemma mixedMin_comm {s : SimplexCategory} (a b : Mixed s) : mixedMin a b = mixedMin b a :=
  Subtype.ext (labelMin_comm a.1 b.1)

@[reassoc] lemma ι_inr_inr_permApp {m n : ℕ} (e : Fin n ≃ Fin m) {s : SimplexCategory}
    (a : Mixed s) :
    Sigma.ι (fun _ : Mixed s => AffU B m) a ≫ coprod.inr ≫ coprod.inr ≫ permApp e s =
      reU B e ≫ Sigma.ι (fun _ : Mixed s => AffU B n) a ≫ coprod.inr ≫ coprod.inr := by
  simp only [permApp, coneHomApp, coprod.inr_desc, coprod.inr_desc_assoc, Sigma.ι_desc]

variable {i j : ℕ} {s : SimplexCategory}

@[reassoc] lemma lift_braidC {X Y : Scheme.{0}} {f : X ⟶ B} {g : Y ⟶ B} (u : T ⟶ X) (v : T ⟶ Y)
    (h : u ≫ f = v ≫ g) : pullback.lift u v h ≫ braidC f g = pullback.lift v u h.symm := by
  apply pullback.hom_ext <;> simp only [Category.assoc, braidC_fst, braidC_snd,
    pullback.lift_fst, pullback.lift_snd]

/-- Degreewise block symmetry of the cone product: swapping the factors corresponds to the
block permutation `A_{i+j} ≅ A_{j+i}`. -/
theorem coneProd_braid_app (s : SimplexCategory) :
    coprod.map (𝟙 B) (braidC (σD B i s) (σD B j s)) ≫ coneProdApp (i := j) (j := i) s =
      coneProdApp s ≫ permApp (finAddFlip : Fin (j + i) ≃ Fin (i + j)) s := by
  apply coprod.hom_ext
  · rw [coprod.inl_map_assoc, Category.id_comp, inl_coneProdApp, inl_coneProdApp_assoc, permApp,
      coneHomApp, coprod.inl_desc]
  rw [coprod.inr_map_assoc, inr_coneProdApp, inr_coneProdApp_assoc]
  apply coneProd_pb_ext i j
  · intro T x y h
    have key : pullback.lift y x h.symm ≫ concatHom B j i =
        pullback.lift x y h ≫ concatHom B i j ≫ reA B (finAddFlip : Fin (j + i) ≃ Fin (i + j)) := by
      apply aff_ext
      · simp only [Category.assoc, reA_over, lift_concat_over]
        exact h.symm
      · rw [cd_concat, cd_reA', cd_concat, append_comp_finAddFlip]
    rw [lift_braidC_assoc, coneProdC_AA y x h.symm, coneProdC_AA_assoc x y h, reassoc_of% key]
    rw [inA_inr_permApp (B := B) (finAddFlip : Fin (j + i) ≃ Fin (i + j)) s]
  · intro T x b y h
    have key : pullback.lift y x h.symm ≫ concatUA B j i =
        pullback.lift x y h ≫ concatAU B i j ≫ reU B (finAddFlip : Fin (j + i) ≃ Fin (i + j)) := by
      apply U_ext
      apply aff_ext
      · simp only [Category.assoc, reU_over', lift_concatUA_over, lift_concatAU_over]
        exact h.symm
      · simp only [Category.assoc]
        rw [cd_concatUA, cd_reU', cd_concatAU, append_comp_finAddFlip]
    rw [lift_braidC_assoc, coneProdC_UA b y x h.symm, coneProdC_AU_assoc x b y h]
    simp only [inU, Category.assoc, ι_inr_inr_permApp]
    rw [reassoc_of% key]
  · intro T a x y h
    have key : pullback.lift y x h.symm ≫ concatAU B j i =
        pullback.lift x y h ≫ concatUA B i j ≫ reU B (finAddFlip : Fin (j + i) ≃ Fin (i + j)) := by
      apply U_ext
      apply aff_ext
      · simp only [Category.assoc, reU_over', lift_concatUA_over, lift_concatAU_over]
        exact h.symm
      · simp only [Category.assoc]
        rw [cd_concatAU, cd_reU', cd_concatUA, append_comp_finAddFlip]
    rw [lift_braidC_assoc, coneProdC_AU y a x h.symm, coneProdC_UA_assoc a x y h]
    simp only [inU, Category.assoc, ι_inr_inr_permApp]
    rw [reassoc_of% key]
  · intro T a b x y h
    have key : pullback.lift y x h.symm ≫ concatUU B j i =
        pullback.lift x y h ≫ concatUU B i j ≫ reU B (finAddFlip : Fin (j + i) ≃ Fin (i + j)) := by
      apply U_ext
      apply aff_ext
      · simp only [Category.assoc, reU_over', lift_concatUU_over]
        exact h.symm
      · simp only [Category.assoc]
        rw [cd_concatUU, cd_reU', cd_concatUU, append_comp_finAddFlip]
    rw [lift_braidC_assoc, coneProdC_UU b a y x h.symm, coneProdC_UU_assoc a b x y h]
    simp only [inU, Category.assoc, ι_inr_inr_permApp]
    rw [reassoc_of% key, mixedMin_comm]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}}

/-- The cone product on the fiber product,
`τ̃_{i,j} : D^i ×_B D^j ⟶ D^{i+j}`, the represented smash quotient followed by `τ̃`. -/
noncomputable def coneProdFib (i j : ℕ) :
    SplitSimplicial.prodSimplicial (sphereSplitD B i) (sphereSplitD B j) ⟶
      (sphereSplitD B (i + j)).toSimplicial :=
  SplitSimplicial.smashQuot _ _ ≫ (coneProd i j).toSimplicial

end StableAdams.AlgebraicPermutativeCategories
