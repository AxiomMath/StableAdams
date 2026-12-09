module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparisonReindex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Pointed-map block formulas for the inverse-pair May coordinates

For a pointed map `d : A → B`, blocks `A_s = d^*{0, s}` and pointed `S ⊆ B`, the iterated forward
comparison decomposes as `γ_{d^*S}(a) = γ_S(d^* a) ≫ (⊗_s γ_{A_s}(a)) ≫ σ` with `σ` the fixed sorting
shuffle (`gammaApp_pullback_val`). On labels, with `L = h⁻¹` the label of `γ`:
`L_{d^*S} = L'_S · (⊗_s L_{A_s}) · σ`, i.e. the higher coordinate of the pointed inverse image is
`H_S = b⁻¹ σ h_{d^*S}`, `b = ⊗_s h_{A_s}`: the inverse of the tensor of the block units, followed by the
fixed sorting shuffle and `h` for the union. The shuffle label depends only on the grades.
-/

open CategoryTheory MonoidalCategory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

namespace InversePair

open RigidSubset Shuffle PermCat FixedSmashData _root_.StableAdams.SectionedFibrationClassification.MayObj

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  {I : NatGrade A a₀} {B : Type} [DecidableEq B] [LinearOrder B] [Fintype B] (d : A → B) {b₀ : B} {J : NatGrade B b₀}

/-- **Decomposition of comparison labels along a pointed map.** -/
theorem labelAt_gamma_pullback (h : NatGrade.push d b₀ I = J) (b : FwdOb P I) (S : RigidSubset B b₀) {k : ℕ}
    (e₀ : P.morGrade ((gammaApp b.1 (pullback d b₀ S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = k)
    (e₁ : P.morGrade ((gammaApp (reindexOb' d b₀ h b).1 S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = k)
    (e₂ : P.morGrade (mapVal (fun s => gammaApp b.1 (blk d b₀ s)) (ordList S)) = k)
    (e₃ : P.morGrade (wordVal (singles b.1) (sortWord (a₀ := a₀) d b₀ S) (flat d b₀ (ordList S))) = k) :
    P.labelAt _ e₀ = P.labelAt _ e₁ * (P.labelAt _ e₂ * P.labelAt _ e₃) := by
  have e₁₂ := (P.morGrade_comp ((gammaApp (reindexOb' d b₀ h b).1 S : _ ⟶ _) : ArrowCat.Hom _ _ _).val
    (mapVal (fun s => gammaApp b.1 (blk d b₀ s)) (ordList S))
    ((ArrowCat.Hom.tgt_eq _).trans (src_mapVal _ _).symm)).trans e₁
  refine (P.labelAt_congr (gammaApp_pullback_val (P := P.toPermCat) (d := d) (b₀ := b₀) b.1 S) e₀
    ((P.morGrade_comp _ _ _).trans e₁₂)).trans ?_
  refine (P.labelAt_comp _ _ _ _ e₁₂ e₃).trans ?_
  rw [P.labelAt_comp _ _ _ e₁₂ e₁ e₂, mul_assoc]

/-! ### The block tensor of labels -/

/-- The ordered tensor of the block labels `L_{A_s}`. -/
noncomputable def blockLab (b : FwdOb P I) :
    ∀ l : List {s : B // s ≠ b₀}, P.M ((l.map fun s => mu I (blk (a₀ := a₀) d b₀ s)).sum)
  | [] => 1
  | s :: l => P.tM _ _ (LabT b (blk d b₀ s)) (blockLab b l)

lemma grade_gamma (b : FwdOb P I) (T : RigidSubset A a₀) :
    P.morGrade ((gammaApp b.1 T : _ ⟶ _) : ArrowCat.Hom _ _ _).val = mu I T :=
  (P.grade_src _).symm.trans ((congrArg P.grade (ArrowCat.Hom.src_eq _)).trans (b.2 _))

lemma mapVal_blk_grade (b : FwdOb P I) : ∀ l : List {s : B // s ≠ b₀},
    P.morGrade (mapVal (fun s => gammaApp b.1 (blk (a₀ := a₀) d b₀ s)) l) =
      (l.map fun s => mu I (blk (a₀ := a₀) d b₀ s)).sum
  | [] => (P.morGrade_ident _).trans P.grade_unit
  | s :: l => by
    rw [mapVal_cons, P.morGrade_tensorMor, mapVal_blk_grade b l]
    exact congrArg (· + _) (grade_gamma b _)

/-- **The label of the block tensor is the ordered tensor of the block labels.** -/
lemma labelAt_mapVal_blk (b : FwdOb P I) : ∀ (l : List {s : B // s ≠ b₀})
    (e : P.morGrade (mapVal (fun s => gammaApp b.1 (blk (a₀ := a₀) d b₀ s)) l) =
      (l.map fun s => mu I (blk (a₀ := a₀) d b₀ s)).sum),
    P.labelAt _ e = blockLab d b l
  | [], e => by
    rw [P.labelAt_congr (mapVal_nil _) e ((P.morGrade_ident _).trans P.grade_unit), P.labelAt_ident]; rfl
  | s :: l, e => by
    have e' := (P.morGrade_tensorMor _ _).trans (congrArg₂ (· + ·) (grade_gamma b (blk d b₀ s))
      (mapVal_blk_grade d b l))
    refine (P.labelAt_congr (mapVal_cons _ s l) e e').trans
      ((P.labelAt_tensorMor _ _ e' (grade_gamma b _) (mapVal_blk_grade d b l)).trans ?_)
    rw [labelAt_mapVal_blk b l, ← LabT_eq_gamma b _ (grade_gamma b _)]
    rfl

/-! ### The fixed sorting shuffle -/

lemma grade_wordVal {ι : Type*} (x : ι → P.Obj) (w : List ℕ) (l : List ι) :
    P.morGrade (wordVal (P := P.toPermCat) x w l) = P.grade (tensorFam x l) :=
  (P.grade_src _).symm.trans (congrArg P.grade (src_wordVal _ _ _))

/-- **The sorting-shuffle label** at the basepoint family: it depends only on the grades. -/
noncomputable def sortLab (S : RigidSubset B b₀) :
    P.M (P.grade (tensorFam (ptFam (P := P) I) (flat (a₀ := a₀) d b₀ (ordList S)))) :=
  P.labelAt _ (grade_wordVal _ (sortWord (a₀ := a₀) d b₀ S) _)

lemma grade_singles_tensor (b : FwdOb P I) (l : List {t : A // t ≠ a₀}) :
    P.grade (tensorFam (singles b.1) l) = P.grade (tensorFam (ptFam (P := P) I) l) :=
  grade_tensorFam_eq (fun t => ((b.2 (single t)).trans (mu_single' t)).trans (grade_ptFam t).symm) l

/-- The sorting-shuffle label of a record is the fixed one. -/
lemma labelAt_sortWord (b : FwdOb P I) (S : RigidSubset B b₀) {k : ℕ}
    (e : P.morGrade (wordVal (singles b.1) (sortWord (a₀ := a₀) d b₀ S) (flat d b₀ (ordList S))) = k)
    (e' : P.grade (tensorFam (ptFam (P := P) I) (flat (a₀ := a₀) d b₀ (ordList S))) = k) :
    P.labelAt _ e = mcast e' (sortLab d S) := by
  rw [sortLab, ← labelAt_mcast _ (grade_wordVal _ _ _) e' ((grade_wordVal _ _ _).trans e')]
  exact (sameLabel_wordVal (fun t => ((b.2 (single t)).trans (mu_single' t)).trans (grade_ptFam t).symm) _ _).2 _ _ _

/-- **The pointed-map block formula on comparison labels**:
`L_{d^*S} = L'_S · (⊗_{s ∈ S} L_{A_s}) · σ` with `L = h⁻¹` and `σ` the fixed sorting shuffle; equivalently
`H_S = b⁻¹ σ h_{d^*S}`. -/
theorem LabT_pullback (h : NatGrade.push d b₀ I = J) (b : FwdOb P I) (S : RigidSubset B b₀)
    (e₁ : mu J S = mu I (pullback (a₀ := a₀) d b₀ S))
    (e₂ : (((ordList S).map fun s => mu I (blk (a₀ := a₀) d b₀ s)).sum) = mu I (pullback (a₀ := a₀) d b₀ S))
    (e₃ : P.grade (tensorFam (ptFam (P := P) I) (flat (a₀ := a₀) d b₀ (ordList S))) =
      mu I (pullback (a₀ := a₀) d b₀ S)) :
    LabT b (pullback d b₀ S) =
      mcast e₁ (LabT (reindexOb' d b₀ h b) S) * (mcast e₂ (blockLab d b (ordList S)) * mcast e₃ (sortLab d S)) := by
  have g₀ := grade_gamma b (pullback d b₀ S)
  have g₁ := (grade_gamma (reindexOb' d b₀ h b) S).trans e₁
  have g₂ := (mapVal_blk_grade d b (ordList S)).trans e₂
  have g₃ := (grade_wordVal (singles b.1) (sortWord (a₀ := a₀) d b₀ S) (flat d b₀ (ordList S))).trans
    ((grade_singles_tensor b _).trans e₃)
  rw [LabT_eq_gamma b _ g₀, labelAt_gamma_pullback d h b S g₀ g₁ g₂ g₃,
    labelAt_sortWord d b S g₃ e₃,
    labelAt_mcast _ (mapVal_blk_grade d b (ordList S)) e₂ g₂, labelAt_mapVal_blk,
    labelAt_mcast _ (grade_gamma (reindexOb' d b₀ h b) S) e₁ g₁, ← LabT_eq_gamma]

end InversePair

end StableAdams.SectionedFibrationClassification
