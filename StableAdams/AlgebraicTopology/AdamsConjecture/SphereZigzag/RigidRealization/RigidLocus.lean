module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.RigidInternalFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.InsertionRetraction
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic rigid coend and the realized rigid locus

For a block presentation over `Spec ℂ` with group conditions, and `R ⊆ Fin n`:

* scheme level: `insSimp`, `retrSimp` are the simplicial insertion and retraction `O_{I,R} ⇄ O_I`,
  natural by `ins_simp`, `retr_simp`. `retr_ins_xc_mem` and `retr_ins_cc` say that
  `ins ∘ retr` keeps the singleton coordinates inside `R` and every comparison coordinate.
* `insQ`, `retrQ`: their coend realizations `Qk(anSO(O_{I,R})) ⇄ |O_I|`.
* **`insQ_rigid`**: the image is `up R`-rigid. On a generator, the singleton coordinates outside
  `up R` are the realized basepoints (`oIFiber_mk`, `ins_xc_not_mem`, `ptR_eq`).
* `retrQ_insQ` (`ins_retr`), `oIFiber_insQ_retrQ` (`ins ∘ retr` keeps the comparison coordinates
  and the singleton coordinates in `up R`), `insQ_retrQ` (on the rigid locus), and
  **`rigidCoendHomeo`**: `Qk(anSO(O_{I,R})) ≃ₜ |O_I|_{up R}`, with the generator formula
  `rigidCoendHomeo_mk`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Topology CartesianMonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay

section Coord

universe v u
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {P : GradedPermCat C} {n : ℕ} {I : Fin n → ℕ} {s : SimplexCategoryᵒᵖ}

/-- `ins ∘ retr` keeps every singleton coordinate inside `R`. -/
@[reassoc] theorem retr_ins_xc_mem {R S : Finset (Fin n)} (h : R ⊆ S) (k : Fin S.card) (hk : sEnum S k ∈ R) :
    P.retr I s h ≫ P.ins I s R S ≫ P.xc I s S k = P.xc I s S k := by
  rw [ins_xc_mem _ _ _ _ _ _ hk, ← Category.assoc, retr_xc, Category.assoc]
  have e : idx (h (Finset.orderEmbOfFin_mem R rfl (idx hk))) = k := by
    apply (S.orderEmbOfFin rfl).injective
    rw [show (S.orderEmbOfFin rfl) (idx (h (Finset.orderEmbOfFin_mem R rfl (idx hk)))) =
      sEnum S (idx (h (Finset.orderEmbOfFin_mem R rfl (idx hk)))) from rfl, sEnum_idx]
    exact (sEnum_idx hk).trans rfl
  conv_rhs => rw [← xc_cast (P := P) (I := I) (s := s) e]
  simp only [castX, eqToHom_trans]

/-- `ins ∘ retr` keeps every comparison coordinate. -/
@[reassoc] theorem retr_ins_cc {R S : Finset (Fin n)} (h : R ⊆ S) :
    P.retr I s h ≫ P.ins I s R S ≫ P.cc I s S = P.cc I s S := by
  rw [ins_cc', retr_cc']

theorem comp_retr_ins_cc {R S : Finset (Fin n)} (h : R ⊆ S) {X Z : C} (a : X ⟶ P.OIS I s S)
    (q : _ ⟶ Z) : (a ≫ P.retr I s h ≫ P.ins I s R S) ≫ P.cc I s S ≫ q = a ≫ P.cc I s S ≫ q := by
  simp only [Category.assoc, retr_ins_cc_assoc]

theorem comp_retr_ins_xc {R S : Finset (Fin n)} (h : R ⊆ S) {X : C} (a : X ⟶ P.OIS I s S) (k : Fin S.card)
    (hk : sEnum S k ∈ R) : (a ≫ P.retr I s h ≫ P.ins I s R S) ≫ P.xc I s S k = a ≫ P.xc I s S k := by
  simp only [Category.assoc, retr_ins_xc_mem _ _ hk]

end Coord

end StableAdams.ConnectiveComplexKTheory.AlgebraMay

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

variable (P) in
/-- The simplicial insertion `O_{I,S} ⟶ O_I`. -/
def insSimp (R S : Finset (Fin n)) : OIsimp P I R ⟶ OIsimp P I S where
  app s := P.ins I s R S
  naturality _ _ α := (ins_simp I α R S).symm

variable (P) in
def retrSimp {R S : Finset (Fin n)} (h : R ⊆ S) : OIsimp P I S ⟶ OIsimp P I R where
  app s := P.retr I s h
  naturality _ _ α := (retr_simp I α h).symm

/-- The realized insertion `|O_{I,R}| → |O_I|`. -/
def insQ (R : Finset (Fin n)) : C(StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I R)), OIQ P I) :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (insSimp P I R Finset.univ) ptFunctor)

theorem castHomeo_ptR {a b : ℕ} (h : a = b) : castHomeo B.Xr h (B.ptR a) = B.ptR b := by subst h; rfl

theorem insQ_rigid (R : Finset (Fin n)) (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I R))) :
    RigidY (B.RR hG) n (gradeOf I) (up R) (B.oIFiber hG I (insQ I R x)) := by
  obtain ⟨s, o, t, hx⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv x)
  have hx' : x = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t) := by
    rw [hx]; rfl
  subst hx'
  intro t' ht'
  change (B.oIFiber hG I (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s
    ((Functor.whiskerRight (insSimp P I R Finset.univ) ptFunctor).app (op s) o) t))).1 t' = B.ptR _
  have hk := oIFiber_mk B hG (I := I) s (ptFunctor.map ((insSimp P I R Finset.univ).app (op s)) o) t
  erw [hk]
  change castHomeo B.Xr (rI_slot I t') (B.mkR s ((oiPtHomeo I (op s) (ptFunctor.map ((insSimp P I R Finset.univ).app (op s)) o)).2
    ((blockSlot n).symm t')) t) = _
  have hR : sEnum Finset.univ ((blockSlot n).symm t') ∉ R := by
    rw [sEnum_blockSlot]
    intro h
    apply ht'
    have e : t'.1 = ((slotEquiv n).symm t').succ := (Fin.succ_pred _ t'.2).symm
    rw [e]
    exact succ_mem_up.2 h
  erw [oiPtHomeo_snd]
  have e : (ptE ((P.OIsimp I R).obj (op s)) o ≫ P.ins I (op s) R Finset.univ) ≫
      P.xc I (op s) Finset.univ ((blockSlot n).symm t') = P.pt _ (op s) := by
    refine (Category.assoc _ _ _).trans ?_
    erw [ins_xc_not_mem _ _ _ _ _ _ hR]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ P.pt _ (op s)) (CartesianMonoidalCategory.toUnit_unique _ (𝟙 _))).trans (Category.id_comp _)
  erw [e]
  change castHomeo B.Xr (rI_slot I t') (B.mkR s (P.ptAn _ (op s)) t) = _
  rw [← ptR_eq, castHomeo_ptR]

/-- The realized retraction `|O_I| → |O_{I,R}|`. -/
def retrQ (R : Finset (Fin n)) : C(OIQ P I, StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I R))) :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (retrSimp P I (Finset.subset_univ R)) ptFunctor)

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem retrQ_insQ (R : Finset (Fin n)) (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I R))) :
    retrQ I R (insQ I R x) = x := by
  obtain ⟨s, o, t, hx⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv x)
  have hx' : x = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t) := by
    rw [hx]; rfl
  subst hx'
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I R)) s (ptFunctor.map ((retrSimp P I (Finset.subset_univ R)).app (op s))
    (ptFunctor.map ((insSimp P I R Finset.univ).app (op s)) o)) t) = _
  congr 2
  apply (ptE _).injective
  change (ptE _ o ≫ P.ins I (op s) R Finset.univ) ≫ P.retr I (op s) (Finset.subset_univ R) = ptE _ o
  exact (Category.assoc _ _ _).trans ((congrArg _ (ins_retr _ _ _ _)).trans (Category.comp_id _))

/-- The coordinates of `ins ∘ retr` on the full realized object space: comparison coordinates and the
singleton coordinates inside `R` are unchanged. -/
theorem oIFiber_insQ_retrQ (R : Finset (Fin n)) (y : OIQ P I) :
    yh (B.RR hG) n (gradeOf I) (B.oIFiber hG I (insQ I R (retrQ I R y))) = yh (B.RR hG) n (gradeOf I) (B.oIFiber hG I y) ∧
    ∀ t' : JJ n, t'.1 ∈ (up R).carrier →
      yx (B.RR hG) n (gradeOf I) (B.oIFiber hG I (insQ I R (retrQ I R y))) t' = yx (B.RR hG) n (gradeOf I) (B.oIFiber hG I y) t' := by
  obtain ⟨s, o, t, hx⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv y)
  have hx' : y = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t) := by
    rw [hx]; rfl
  subst hx'
  set o' : Pt (P.OIS I (op s) Finset.univ).hom := ptFunctor.map ((insSimp P I R Finset.univ).app (op s))
    (ptFunctor.map ((retrSimp P I (Finset.subset_univ R)).app (op s)) o) with ho'
  have e0 : insQ I R (retrQ I R (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t))) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o' t) := rfl
  have h1 := oIFiber_mk B hG (I := I) s o' t
  have h2 := oIFiber_mk B hG (I := I) s o t
  have hpe : ptE _ o' = ptE _ o ≫ P.retr I (op s) (Finset.subset_univ R) ≫ P.ins I (op s) R Finset.univ :=
    by
      change (ptE _ o ≫ P.retr I (op s) (Finset.subset_univ R)) ≫ P.ins I (op s) R Finset.univ = _
      exact Category.assoc _ _ _
  rw [e0]
  refine ⟨?_, fun t' ht' => ?_⟩
  · change (B.oIFiber hG I _).2 = (B.oIFiber hG I _).2
    erw [h1, h2]
    change compHomeo hG I (oiPtHomeo I (op s) o').1 = compHomeo hG I (oiPtHomeo I (op s) o).1
    congr 1
    funext k
    erw [oiPtHomeo_fst, oiPtHomeo_fst, hpe]
    congr 1
    exact comp_retr_ins_cc _ _ _
  · change (B.oIFiber hG I _).1 t' = (B.oIFiber hG I _).1 t'
    erw [h1, h2]
    change castHomeo B.Xr (rI_slot I t') (B.mkR s ((oiPtHomeo I (op s) o').2 ((blockSlot n).symm t')) t) =
      castHomeo B.Xr (rI_slot I t') (B.mkR s ((oiPtHomeo I (op s) o).2 ((blockSlot n).symm t')) t)
    have hR : sEnum Finset.univ ((blockSlot n).symm t') ∈ R := by
      rw [sEnum_blockSlot]
      have e : t'.1 = ((slotEquiv n).symm t').succ := (Fin.succ_pred _ t'.2).symm
      rw [e] at ht'
      exact succ_mem_up.1 ht'
    erw [oiPtHomeo_snd, oiPtHomeo_snd, hpe]
    congr 3
    exact comp_retr_ins_xc _ _ _ hR

theorem oIFiber_ext {y z : YP (B.RR hG) n (gradeOf I)} (h1 : ∀ t, yx (B.RR hG) n (gradeOf I) y t = yx (B.RR hG) n (gradeOf I) z t)
    (h2 : yh (B.RR hG) n (gradeOf I) y = yh (B.RR hG) n (gradeOf I) z) : y = z := by
  change (show _ × _ from y) = (show _ × _ from z)
  exact Prod.ext (funext h1) h2

/-- On the rigid locus, `ins ∘ retr` is the identity. -/
theorem insQ_retrQ (R : Finset (Fin n)) (y : OIQ P I) (hy : RigidY (B.RR hG) n (gradeOf I) (up R) (B.oIFiber hG I y)) :
    insQ I R (retrQ I R y) = y := by
  apply (B.oIFiber hG I).injective
  refine oIFiber_ext B hG I (fun t' => ?_) (oIFiber_insQ_retrQ B hG I R y).1
  by_cases ht : t'.1 ∈ (up R).carrier
  · exact (oIFiber_insQ_retrQ B hG I R y).2 t' ht
  · rw [insQ_rigid B hG I R _ t' ht, hy t' ht]

/-- **The realized rigid coordinate homeomorphism** `Qk(anSO(O_{I,R})) ≃ₜ |O_I|_{up R}`. Insertion goes
forward and retraction goes back; both are realizations of the simplicial maps. -/
def rigidCoendHomeo (R : Finset (Fin n)) : StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I R)) ≃ₜ OIQS B hG I (up R) where
  toFun x := show OIS0 B hG I (up R) from ⟨insQ I R x, insQ_rigid B hG I R x⟩
  invFun y := retrQ I R (show OIS0 B hG I (up R) from y).1
  left_inv x := retrQ_insQ I R x
  right_inv y := Subtype.ext (insQ_retrQ B hG I R _ (show OIS0 B hG I (up R) from y).2)
  continuous_toFun := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, 0, 0} _ (OIS0 B hG I (up R)) _).1
    ((insQ I R).continuous.subtype_mk _)
  continuous_invFun := (retrQ I R).continuous.comp (continuous_subtype_val.comp continuous_kspace_val)

/-- The generator formula: `[s, o, t] ↦ [s, o ≫ ins, t]`. -/
theorem rigidCoendHomeo_mk (R : Finset (Fin n)) (s : SimplexCategory) (o : Pt (P.OIS I (op s) R).hom)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    (show OIS0 B hG I (up R) from rigidCoendHomeo B hG I R
      (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I R)) s o t))).1 =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s
        ((ptE _).symm (ptE _ o ≫ P.ins I (op s) R Finset.univ)) t) := rfl

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
