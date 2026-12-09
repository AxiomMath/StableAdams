module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMap
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMapFormula
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.MayLabel
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank-`r` arrow points: inverses and tensors

For a graded permutative category `P` over `B`, a test object `T` and rank-`r` arrow points `rkM r z`
(`z : T ⟶ Xʳ × Gʳ`) of the category of `T`-points:

* **`invM_rkM`**: the chosen inverse of `rkM r z` is the rank-`r` arrow point of `(x g, g⁻¹)`;
* **`tensMorW_rkM`**: the tensor of rank-`i` and rank-`j` arrow points is the rank-`(i + j)` arrow point of
  `((x ⊗ y), tG (g, h))` (`tensMs`).

These turn the conjugation formula `Φd_label` (labels in `P.PC s T`) into an equation of labels in `G`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.StrictPermCat

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {r : ℕ}

theorem tgt_src_inv_rkM (z : T ⟶ P.Ms s r) :
    tgtW (rkM r z) = srcW (rkM r (lift (z ≫ (P.act r s).act) (z ≫ snd _ _)⁻¹)) := by
  rw [tgt_rkM, src_rkM, lift_fst]

/-- **The inverse of a rank-`r` arrow point** is the arrow point of `(x g, g⁻¹)`. -/
theorem invM_rkM (z : T ⟶ P.Ms s r) :
    (P.PC s T).invM (rkM r z) = rkM r (lift (z ≫ (P.act r s).act) (z ≫ snd _ _)⁻¹) := by
  have h := tgt_src_inv_rkM z
  refine invM_unique (isIso_pointW (P := P) (rkM r z)) h ?_
  refine (cmp_eq (𝒜 := P.PC s T) h).trans ?_
  refine (comp_rkM (P := P) h).trans ?_
  calc rkM r (lift (z ≫ fst _ _) ((z ≫ snd _ _) * (lift (z ≫ (P.act r s).act) (z ≫ snd _ _)⁻¹ ≫ snd _ _)))
      = rkM r (lift (z ≫ fst _ _) 1) := by rw [lift_snd, mul_inv_cancel]
    _ = identW (rkO r (z ≫ fst _ _)) := (ident_rkO _).symm
    _ = identW (srcW (rkM r z)) := by rw [src_rkM]

/-- **The tensor of rank-`i` and rank-`j` arrow points.** -/
theorem tensMorW_rkM {i j : ℕ} (z : T ⟶ P.Ms s i) (z' : T ⟶ P.Ms s j) :
    tensMorW (rkM i z) (rkM j z') = rkM (i + j) (lift z z' ≫ P.tensMs s i j) := by
  apply Subtype.ext
  show pullback.lift (z.left ≫ P.ιM s i) (z'.left ≫ P.ιM s j) _ ≫ P.tensM s =
    (lift z z' ≫ P.tensMs s i j).left ≫ P.ιM s (i + j)
  have e : pullback.lift (z.left ≫ P.ιM s i) (z'.left ≫ P.ιM s j)
      ((rkM i z).2.trans (rkM j z').2.symm) = (lift z z').left ≫ P.ιMM s i j := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, ιMM_fst, Over.lift_left, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, ιMM_snd, Over.lift_left, pullback.lift_snd_assoc]
  rw [e, Category.assoc, ιMM_tensM, ← Category.assoc, tensMsL, ← Over.comp_left]

theorem compW_congr_left {f f' g : P.PtM s T.hom} (e : f = f') (h : tgtW f = srcW g) (h' : tgtW f' = srcW g) :
    compW f g h = compW f' g h' := by subst e; rfl

set_option maxHeartbeats 4000000 in
/-- **Conjugation of rank-`r` arrow points**: `c⁻¹ · f · c'` has label `c⁻¹ f c'`. -/
theorem cmp3_rkM (z1 zF z2 : T ⟶ P.Ms s r)
    (h1 : (P.PC s T).tgt ((P.PC s T).invM (rkM r z1)) = (P.PC s T).src (rkM r zF))
    (h2 : (P.PC s T).tgt (rkM r zF) = (P.PC s T).src (rkM r z2)) :
    (P.PC s T).cmp ((P.PC s T).cmp ((P.PC s T).invM (rkM r z1)) (rkM r zF)) (rkM r z2) =
      rkM r (lift (z1 ≫ (P.act r s).act) ((z1 ≫ snd _ _)⁻¹ * (zF ≫ snd _ _) * (z2 ≫ snd _ _))) := by
  rw [invM_rkM] at h1 ⊢
  have h3 : tgtW (compW (rkM r (lift (z1 ≫ (P.act r s).act) (z1 ≫ snd _ _)⁻¹)) (rkM r zF) h1) = srcW (rkM r z2) :=
    (tgt_compW _ _ h1).trans h2
  rw [cmp_eq (𝒜 := P.PC s T) h1]
  refine (cmp_eq (𝒜 := P.PC s T) h3).trans ?_
  change compW (compW _ _ h1) _ h3 = _
  have e1 := comp_rkM (P := P) h1
  have h4 : tgtW (rkM r (lift (lift (z1 ≫ (P.act r s).act) (z1 ≫ snd _ _)⁻¹ ≫ fst _ _)
      ((lift (z1 ≫ (P.act r s).act) (z1 ≫ snd _ _)⁻¹ ≫ snd _ _) * (zF ≫ snd _ _)))) = srcW (rkM r z2) := by
    rw [← e1]; exact h3
  refine (compW_congr_left e1 h3 h4).trans ?_
  rw [comp_rkM]
  simp only [lift_fst, lift_snd]

section List

variable {n : ℕ} {I : Fin n → ℕ}

/-- The ordered block product `T ⟶ G^{lr L}` of singleton labels along a list. -/
noncomputable def rkG (g : ∀ u, T ⟶ P.G (I u)) : (L : List (Fin n)) → (T ⟶ P.G (lr I L))
  | [] => 1
  | u :: L => lift (g u) (rkG g L) ≫ P.tG (I u) (lr I L)

/-- **The ordered tensor of rank-`i_u` arrow points** is the rank-`lr L` arrow point of the ordered products of their
points and labels. -/
theorem fT_rkM (y : ∀ u, T ⟶ P.Xs s (I u)) (g : ∀ u, T ⟶ P.G (I u)) :
    ∀ L : List (Fin n), fT (𝒜 := P.PC s T) (fun u => rkM (I u) (lift (y u) (g u))) L =
      rkM (lr I L) (lift (rkW y L) (rkG g L))
  | [] => by
    change identW (unitW P s T.hom) = _
    rw [unitW_rk, ident_rkO]
    rfl
  | u :: L => by
    change tensMorW (rkM (I u) (lift (y u) (g u))) (fT (𝒜 := P.PC s T) _ L) = _
    rw [fT_rkM y g L, tensMorW_rkM]
    congr 1
    rw [tensMs, comp_lift]
    refine congrArg₂ lift ?_ ?_
    · rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_fst]; rfl
    · rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_snd, lift_snd]; rfl

/-- The comparison coordinate `e_A` of the May object of `o : T ⟶ O_I` at a big subset is its comparison arrow. -/
theorem e_fixedOb (o : T ⟶ P.OI I s) (A : Finset (Fin n)) (hA : 2 ≤ A.card) :
    (MayCoord.ofOb ((fixedObEquiv P s T I).symm o).1).e A = (cArr o ⟨A, hA⟩).1 := by
  rw [fixedObEquiv_symm_val, MayCoord.ofOb_toOb, coordSplit_symm_e]
  simp only [extE, hA, ↓reduceDIte]

end List

section Gamma

variable {m n : ℕ} {I : Fin m → ℕ} (d : PtMap m n)

set_option maxHeartbeats 4000000 in
/-- **The arrow label of `Φ_d` at a fibre with at least two points**, as a rank-`lr` arrow point: the source
comparison label inverse, times the ordered block product of the fibre labels, times the target comparison label
(`Φd_label`). -/
theorem lab_Φd_big (p : T ⟶ P.OI I s ⊗ P.KI I) (v : Fin n) (hA : 2 ≤ (d.pre {v}).card) :
    ((fixedMorEquiv P s T _).symm (p ≫ Φd P s I d)).1.hom.α {v} =
      rkM (lr I (sl (d.pre {v}))) (lift (lift (rkW (yOf (p ≫ fst _ _)) (sl (d.pre {v})))
          (cOf (p ≫ fst _ _) ⟨d.pre {v}, hA⟩ ≫ eqToHom (congrArg P.G (lr_sl I (d.pre {v})).symm)) ≫
            (P.act _ s).act)
        ((cOf (p ≫ fst _ _) ⟨d.pre {v}, hA⟩ ≫ eqToHom (congrArg P.G (lr_sl I (d.pre {v})).symm))⁻¹ *
          rkG (fun u => ((p ≫ snd _ _) ≫ fst _ _) ≫ finπ _ u) (sl (d.pre {v})) *
          (cOf (p ≫ P.actMap I s Finset.univ) ⟨d.pre {v}, hA⟩ ≫
            eqToHom (congrArg P.G (lr_sl I (d.pre {v})).symm)))) := by
  set A := d.pre {v}
  set f := ((fixedMorEquiv P s T I).symm p).1
  have hsrc : f.src = ((fixedObEquiv P s T I).symm (p ≫ fst _ _)).1 := fixedMorEquiv_symm_src p
  have htgt : f.tgt = ((fixedObEquiv P s T I).symm (p ≫ P.actMap I s Finset.univ)).1 := fixedMorEquiv_symm_tgt p
  have hs : ∀ u, (P.PC s T).src ((MayHom.toLab f.hom).1 u) = f.src.sing u := fun u => f.hom.src_α {u}
  have ht : ∀ u, (P.PC s T).tgt ((MayHom.toLab f.hom).1 u) = f.tgt.sing u := fun u => f.hom.tgt_α {u}
  have h1 : (P.PC s T).tgt ((P.PC s T).invM ((MayCoord.ofOb f.src).e A)) =
      (P.PC s T).src (fT (MayHom.toLab f.hom).1 (sl A)) := by
    rw [tgt_invM ((MayCoord.ofOb f.src).iso_e A), (MayCoord.ofOb f.src).src_e, (src_tgt_fT hs ht _).1]; rfl
  have h2 : (P.PC s T).tgt (fT (MayHom.toLab f.hom).1 (sl A)) = (P.PC s T).src ((MayCoord.ofOb f.tgt).e A) := by
    rw [(src_tgt_fT hs ht _).2, (MayCoord.ofOb f.tgt).src_e]; rfl
  have hE1 : (MayCoord.ofOb f.src).e A = rkM (lr I (sl A)) (lift (rkW (yOf (p ≫ fst _ _)) (sl A))
      (cOf (p ≫ fst _ _) ⟨A, hA⟩ ≫ eqToHom (congrArg P.G (lr_sl I A).symm))) := by
    rw [hsrc, e_fixedOb _ A hA, cArr_val]
  have hE2 : (MayCoord.ofOb f.tgt).e A = rkM (lr I (sl A)) (lift (rkW (yOf (p ≫ P.actMap I s Finset.univ)) (sl A))
      (cOf (p ≫ P.actMap I s Finset.univ) ⟨A, hA⟩ ≫ eqToHom (congrArg P.G (lr_sl I A).symm))) := by
    rw [htgt, e_fixedOb _ A hA, cArr_val]
  have hF : fT (MayHom.toLab f.hom).1 (sl A) = rkM (lr I (sl A)) (lift (rkW (yOf (p ≫ fst _ _)) (sl A))
      (rkG (fun u => ((p ≫ snd _ _) ≫ fst _ _) ≫ finπ _ u) (sl A))) := by
    have e : (MayHom.toLab f.hom).1 = fun u => rkM (I u) (lift (yOf (p ≫ fst _ _) u)
        (((p ≫ snd _ _) ≫ fst _ _) ≫ finπ _ u)) := funext fun u => fixedMorEquiv_symm_lab p u
    rw [e, fT_rkM]
  refine (Φd_label d p v).trans ?_
  rw [hE1, hF, hE2]
  rw [hE1, hF] at h1
  rw [hF, hE2] at h2
  rw [cmp3_rkM _ _ _ h1 h2]
  simp only [lift_snd]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The singleton label of `H_d` at a fibre with at least two points** is the conjugate
`c_A⁻¹ (⊗_{u ∈ A} g_u) c'_A` of the ordered block product of the fibre labels by the source and target comparison
coordinates `c_A = cOf o A`, `c'_A = cOf (o · g) A`, `A = d⁻¹{v}` (ranks transported along `lr_sl`). -/
theorem gc_Hd_big (o : T ⟶ P.OI I s) (g : T ⟶ P.KI I) (v : Fin n) (hA : 2 ≤ (d.pre {v}).card) :
    (lift o g ≫ Hd P s I d) ≫ P.gc (imgGrading I d) v =
      ((cOf o ⟨d.pre {v}, hA⟩ ≫ eqToHom (congrArg P.G (lr_sl I (d.pre {v})).symm))⁻¹ *
          rkG (fun u => g ≫ P.gc I u) (sl (d.pre {v})) *
          (cOf (lift o g ≫ P.actMap I s Finset.univ) ⟨d.pre {v}, hA⟩ ≫
            eqToHom (congrArg P.G (lr_sl I (d.pre {v})).symm))) ≫
        eqToHom (congrArg P.G (lr_sl I (d.pre {v}))) := by
  have e : lr I (sl (d.pre {v})) = imgGrading I d v := lr_sl I (d.pre {v})
  have h := lab_Φd_big d (lift o g) v hA
  have h1 := fixedMorEquiv_symm_lab (lift o g ≫ Φd P s I d) v
  have h3 := (h1.symm.trans h).trans (StableAdams.ArithmeticFractureSquare.FdCoord.rkM_cast e _)
  have h4 := congrArg (· ≫ snd _ _) (rkM_injective h3)
  simp only [StableAdams.ArithmeticFractureSquare.FdCoord.lift_eqToHom_Ms e, lift_snd, lift_fst] at h4
  refine Eq.trans ?_ (h4.trans ?_)
  · simp only [Hd, gc, Category.assoc]
  · rfl

end Gamma

end StableAdams.SectionedFibrationClassification.FracQ
