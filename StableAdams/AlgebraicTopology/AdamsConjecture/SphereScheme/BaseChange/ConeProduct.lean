module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.BaseChange.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComparisonMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.DPoints
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedEquivariance
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedMultiplicativity
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of the cone products, of `z` and of the iterated products
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {B B' T : Scheme.{0}} (b : B' ⟶ B) {s : SimplexCategory}

variable (s) in
/-- The base-change map of `D^n` in degree `s`, typed on the cone targets. -/
noncomputable abbrev bcDT (n : ℕ) : DTarget B' n s ⟶ DTarget B n s :=
  coneBcApp b (bcU b n) (bcA b n) s

lemma bcDT_eq (n : ℕ) : bcDT b s n = bcD b n s := rfl

lemma cd_bcA {n : ℕ} (V : T ⟶ AffA B' n) : cd (V ≫ bcA b n) = cd V := by
  funext k
  rw [cd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg _ (AffineSpace.map_appTop_coord b k)

/-- Concatenation of coordinates commutes with base change. -/
lemma concat_bcA {i j : ℕ} (V : T ⟶ AffA B' i) (W : T ⟶ AffA B' j)
    (h : V ≫ pA B' i = W ≫ pA B' j) :
    pullback.lift (V ≫ bcA b i) (W ≫ bcA b j) (by
        rw [Category.assoc, Category.assoc, bcA_over, bcA_over, ← Category.assoc, h,
          Category.assoc]) ≫ concatHom B i j =
      (pullback.lift V W h ≫ concatHom B' i j) ≫ bcA b (i + j) := by
  apply aff_ext
  · simp only [Category.assoc, lift_concat_over, bcA_over, lift_concat_over_assoc]
  · rw [cd_concat, cd_bcA, cd_bcA, cd_bcA b (pullback.lift V W h ≫ concatHom B' i j), cd_concat]

/-- Labelled points of `D^n` are carried to labelled points by base change. -/
lemma PtD.bc {n : ℕ} {c : s ⟶ SimplexCategory.mk 1} {V : T ⟶ AffA B' n} {y : T ⟶ DTarget B' n s}
    (h : PtD n s c V y) : PtD n s c (V ≫ bcA b n) (y ≫ bcDT b s n) := by
  rcases h with ⟨h1, rfl⟩ | ⟨X, rfl, rfl⟩
  · refine Or.inl ⟨h1, ?_⟩
    simp only [KA, inA, bcDT, coneBcApp, Category.assoc, coprod.inr_map, coprod.inl_map_assoc]
  · refine Or.inr ⟨X ≫ bcU b n, by rw [Category.assoc, bcU_ι, Category.assoc], ?_⟩
    simp only [KU, lab, bcDT, Category.assoc]
    rw [coneLabelMap_coneBcApp (bcU_over b n) (bcU_ι b n).symm]

/-- Maps out of `T` are determined on points where a given point of `D^n_s` is the basepoint or a
labelled point. -/
lemma dpt_ext {n : ℕ} {W : Scheme.{0}} (y : T ⟶ DTarget B n s) {u w : T ⟶ W}
    (h₀ : ∀ {P : Scheme.{0}} (q : P ⟶ T) (x₀ : P ⟶ B), q ≫ y = x₀ ≫ coprod.inl → q ≫ u = q ≫ w)
    (h₁ : ∀ {P : Scheme.{0}} (q : P ⟶ T) (c : s ⟶ SimplexCategory.mk 1) (V : P ⟶ AffA B n),
      PtD n s c V (q ≫ y) → q ≫ u = q ≫ w) : u = w := by
  apply cone_pure_ext y
  · exact fun q x₀ hq => h₀ q x₀ hq
  · intro P q x hx
    exact h₁ q (labelOne s) x (Or.inl ⟨labelOne_isConst1 s, by rw [hx]; rfl⟩)
  · intro P q a x hx
    exact h₁ q a.1 (x ≫ (puncturedOpens B n).ι) (Or.inr ⟨x, rfl, by
      rw [hx, ← inU_inr_KU]; simp only [inU, Category.assoc]⟩)

lemma bcDT_w (n : ℕ) : bcDT b s n ≫ splitStr (σD B n s) = splitStr (σD B' n s) ≫ b :=
  (bcD_isPullback b n s).w

lemma bcD_inl (n : ℕ) (x₀ : T ⟶ B') : (x₀ ≫ coprod.inl) ≫ bcDT b s n = (x₀ ≫ b) ≫ coprod.inl :=
  (Category.assoc _ _ _).trans ((congrArg (x₀ ≫ ·) (coprod.inl_map _ _)).trans
    (Category.assoc _ _ _).symm)

lemma lift_comp_pt {X Y Z W : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {P : Scheme.{0}} (q : P ⟶ T)
    (a : T ⟶ X) (c : T ⟶ Y) (h : a ≫ f = c ≫ g) (k : pullback f g ⟶ W) :
    q ≫ pullback.lift a c h ≫ k = pullback.lift (q ≫ a) (q ≫ c)
      (by rw [Category.assoc, h, Category.assoc]) ≫ k := by
  rw [← Category.assoc, comp_pullbackLift]

/-- Products of `D`: the cone product commutes with
base change, on every point. -/
theorem coneProd_bc_pt {i j : ℕ} (y : T ⟶ DTarget B' i s) (z : T ⟶ DTarget B' j s)
    (hyz : y ≫ splitStr (σD B' i s) = z ≫ splitStr (σD B' j s))
    (h : (y ≫ bcDT b s i) ≫ splitStr (σD B i s) = (z ≫ bcDT b s j) ≫ splitStr (σD B j s)) :
    pullback.lift (y ≫ bcDT b s i) (z ≫ bcDT b s j) h ≫ smashQ (σD B i s) (σD B j s) ≫
        coneProdApp s =
      (pullback.lift y z hyz ≫ smashQ (σD B' i s) (σD B' j s) ≫ coneProdApp s) ≫
        bcDT b s (i + j) := by
  apply dpt_ext y
  · intro P q x₀ hq
    have e1 : q ≫ y ≫ bcDT b s i = (x₀ ≫ b) ≫ coprod.inl := by
      rw [← Category.assoc, hq, bcD_inl]
    rw [lift_comp_pt, lift_smashQ_of_left_assoc _ _ _ (x₀ ≫ b) e1, coneProdApp_inl,
      ← Category.assoc, lift_comp_pt, lift_smashQ_of_left_assoc _ _ _ x₀ hq,
      coneProdApp_inl, bcD_inl]
  · intro P q c V hV
    apply dpt_ext (q ≫ z)
    · intro P' q' x₀ hq'
      have hq'' : q' ≫ q ≫ z = x₀ ≫ coprod.inl := by rw [← Category.assoc]; exact hq'
      have e1 : q' ≫ q ≫ z ≫ bcDT b s j = (x₀ ≫ b) ≫ coprod.inl := by
        rw [← Category.assoc, ← Category.assoc, Category.assoc q', hq'', bcD_inl]
      rw [lift_comp_pt, lift_comp_pt, lift_smashQ_of_right_assoc _ _ _ (x₀ ≫ b) e1,
        coneProdApp_inl, ← Category.assoc q, lift_comp_pt, ← Category.assoc, lift_comp_pt,
        lift_smashQ_of_right_assoc _ _ _ x₀ hq'', coneProdApp_inl, bcD_inl]
    · intro P' q' c' W hW
      have hV' := hV.comp q'
      have hyz' : (q' ≫ q ≫ y) ≫ splitStr (σD B' i s) = (q' ≫ q ≫ z) ≫ splitStr (σD B' j s) := by
        simp only [Category.assoc, hyz]
      have h1 : ((q' ≫ q ≫ y) ≫ bcDT b s i) ≫ splitStr (σD B i s) =
          ((q' ≫ q ≫ z) ≫ bcDT b s j) ≫ splitStr (σD B j s) := by
        rw [Category.assoc, bcDT_w, Category.assoc (q' ≫ q ≫ z), bcDT_w, ← Category.assoc,
          ← Category.assoc (q' ≫ q ≫ z), hyz']
      have hP1 := PtD.prod (hV'.bc b) (hW.bc b) h1
      have hP2 := (PtD.prod hV' hW hyz').bc b
      rw [concat_bcA b (q' ≫ V) W (hV'.str.symm.trans (hyz'.trans hW.str))] at hP1
      conv_lhs => rw [lift_comp_pt, lift_comp_pt]
      conv_rhs => rw [← Category.assoc q, lift_comp_pt, ← Category.assoc, lift_comp_pt]
      refine (hP1.of_eq ?_).unique (hP2.of_eq ?_)
      · exact congrArg (· ≫ smashQ (σD B i s) (σD B j s) ≫ coneProdApp s)
          (liftEq (Category.assoc _ _ _) (Category.assoc _ _ _) _)
      · rfl


variable (s) in
/-- The complement base-change map of `D^n` in degree `s`. -/
noncomputable abbrev bcDc (n : ℕ) :
    (AffA B' n ⨿ ∐ fun _ : Mixed s => AffU B' n) ⟶ (AffA B n ⨿ ∐ fun _ : Mixed s => AffU B n) :=
  coprod.map (bcA b n) (Limits.Sigma.map fun _ => bcU b n)

lemma bcDc_over (n : ℕ) : bcDc b s n ≫ σD B n s = σD B' n s ≫ b :=
  ((bcDsplit b n).pb s).w

lemma inr_bcDT {n : ℕ} (x : T ⟶ (AffA B' n ⨿ ∐ fun _ : Mixed s => AffU B' n)) :
    (x ≫ coprod.inr) ≫ bcDT b s n = (x ≫ bcDc b s n) ≫ coprod.inr :=
  (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (coprod.inr_map _ _)).trans
    (Category.assoc _ _ _).symm)

/-- Products of `D`: the cone product
`τ̃_{i,j}` on the represented smash commutes with base change. -/
theorem coneProdApp_bc (i j : ℕ) :
    coprod.map b (pullback.map (σD B' i s) (σD B' j s) (σD B i s) (σD B j s) (bcDc b s i)
        (bcDc b s j) b (bcDc_over b i).symm (bcDc_over b j).symm) ≫ coneProdApp s =
      coneProdApp s ≫ bcDT b s (i + j) := by
  apply coprod.hom_ext
  · rw [coprod.inl_map_assoc, coneProdApp_inl, ← Category.assoc, coneProdApp_inl]
    exact (coprod.inl_map _ _).symm
  · rw [coprod.inr_map_assoc]
    have hyz : (pullback.fst (σD B' i s) (σD B' j s) ≫ coprod.inr) ≫ splitStr (σD B' i s) =
        (pullback.snd (σD B' i s) (σD B' j s) ≫ coprod.inr) ≫ splitStr (σD B' j s) := by
      rw [Category.assoc, Category.assoc, inr_splitStr, inr_splitStr, pullback.condition]
    have h : ((pullback.fst (σD B' i s) (σD B' j s) ≫ coprod.inr) ≫ bcDT b s i) ≫
        splitStr (σD B i s) = ((pullback.snd (σD B' i s) (σD B' j s) ≫ coprod.inr) ≫
        bcDT b s j) ≫ splitStr (σD B j s) := by
      rw [Category.assoc, bcDT_w, Category.assoc _ (bcDT b s j), bcDT_w, ← Category.assoc,
        ← Category.assoc (_ ≫ coprod.inr), hyz]
    have key := coneProd_bc_pt b _ _ hyz h
    have eA : pullback.lift (pullback.fst (σD B' i s) (σD B' j s) ≫ coprod.inr)
        (pullback.snd (σD B' i s) (σD B' j s) ≫ coprod.inr) hyz ≫
        smashQ (σD B' i s) (σD B' j s) = coprod.inr :=
      (lift_inr_smashQ _ _ _ _ _).trans (by rw [pullback.lift_fst_snd, Category.id_comp])
    have eB : pullback.lift ((pullback.fst (σD B' i s) (σD B' j s) ≫ coprod.inr) ≫ bcDT b s i)
        ((pullback.snd (σD B' i s) (σD B' j s) ≫ coprod.inr) ≫ bcDT b s j) h ≫
        smashQ (σD B i s) (σD B j s) =
        pullback.map (σD B' i s) (σD B' j s) (σD B i s) (σD B j s) (bcDc b s i)
          (bcDc b s j) b (bcDc_over b i).symm (bcDc_over b j).symm ≫ coprod.inr := by
      rw [liftEq (inr_bcDT b _) (inr_bcDT b _), lift_inr_smashQ]
    have k1 : (pullback.lift ((pullback.fst (σD B' i s) (σD B' j s) ≫ coprod.inr) ≫ bcDT b s i)
        ((pullback.snd (σD B' i s) (σD B' j s) ≫ coprod.inr) ≫ bcDT b s j) h ≫
        smashQ (σD B i s) (σD B j s)) ≫ coneProdApp s =
        ((pullback.lift (pullback.fst (σD B' i s) (σD B' j s) ≫ coprod.inr)
        (pullback.snd (σD B' i s) (σD B' j s) ≫ coprod.inr) hyz ≫
        smashQ (σD B' i s) (σD B' j s)) ≫ coneProdApp s) ≫ bcDT b s (i + j) := by
      simp only [Category.assoc]; exact key
    rw [eB, eA] at k1
    simpa only [Category.assoc] using k1

/-- Comparison map: `z : D^1 ⟶ S` commutes with base
change. -/
theorem zHom_bc (s : SimplexCategory) :
    ((zHom B').app s).hom ≫ bcS b s = bcD b 1 s ≫ ((zHom B).app s).hom := by
  change coneHomApp (𝟙 (AffU B' 1)) (AffA B' 1 ↘ B') s ≫ coneBcApp b (bcU b 1) b s =
    coneBcApp b (bcU b 1) (bcA b 1) s ≫ coneHomApp (𝟙 (AffU B 1)) (AffA B 1 ↘ B) s
  apply coprod.hom_ext
  · simp only [coneHomApp, coneBcApp, coprod.inl_desc_assoc, coprod.inl_map,
      coprod.inl_map_assoc, coprod.inl_desc]
  apply coprod.hom_ext
  · simp only [coneHomApp, coneBcApp, coprod.inr_desc_assoc, coprod.inl_desc_assoc,
      coprod.inr_map_assoc, coprod.inl_map_assoc, Category.assoc, coprod.inr_map, coprod.inl_map,
      coprod.inr_desc, coprod.inl_desc]
    have := bcA_over b 1
    simp only [pA] at this
    rw [reassoc_of% this]
  · apply Sigma.hom_ext; intro a
    simp only [coneHomApp, coneBcApp, coprod.inr_desc_assoc, Sigma.ι_desc_assoc,
      coprod.inr_map_assoc, Sigma.ι_map_assoc, Category.assoc, coprod.inr_map, Sigma.ι_map,
      coprod.inr_desc, Sigma.ι_desc, Category.id_comp, Category.comp_id]

/-- Comparison map: the iterated products
`E^{m+1} ⟶ D^{m+1}` commute with base change. -/
theorem iterTau_bc : ∀ (m : ℕ) (s : SimplexCategory),
    ((iterTau B' m).app s).hom ≫ bcD b (m + 1) s =
      coprod.map b ((bcE b m).φ s) ≫ ((iterTau B m).app s).hom
  | 0, s => (Category.id_comp _).trans (Category.comp_id _).symm
  | m + 1, s => by
    have ih := iterTau_bc m s
    have e1 := smashMap_bc b ((bcE b m).φ s) ((bcDsplit b 1).φ s) ((bcE b m).over s)
      ((bcDsplit b 1).over s) ((bcDsplit b (m + 1)).φ s) ((bcDsplit b 1).φ s)
      ((bcDsplit b (m + 1)).over s) ((bcDsplit b 1).over s)
      (f' := (iterTau B' m).app s) (g' := SplitHom.id _) (f := (iterTau B m).app s)
      (g := SplitHom.id _) ih ((Category.id_comp _).trans (Category.comp_id _).symm)
    have e2 := coneProdApp_bc b (s := s) (m + 1) 1
    change (smashMap ((iterTau B' m).app s) (SplitHom.id _) ≫ coneProdApp s) ≫ bcDT b s (m + 1 + 1) =
      coprod.map b ((bcE b (m + 1)).φ s) ≫ smashMap ((iterTau B m).app s) (SplitHom.id _) ≫
        coneProdApp s
    exact (Category.assoc _ _ _).trans
      ((congrArg (smashMap ((iterTau B' m).app s) (SplitHom.id _) ≫ ·) e2.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coneProdApp s) e1).trans
          (Category.assoc _ _ _))))

end StableAdams.AlgebraicPermutativeCategories
