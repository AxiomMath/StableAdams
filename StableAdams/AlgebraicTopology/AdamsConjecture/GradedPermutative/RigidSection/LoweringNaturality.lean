module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.MayMapFactorization
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingFunctoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ConstantSymmetry
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.InsertionRetraction
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lowering naturality of the rigid May maps under constant symmetry labels
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P Q : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {m n : ℕ}
  {I : Fin m → ℕ} (d : PtMap m n)

/-! ### Naturality of the May maps for functors -/

section hom

variable (F : GradedPermCat.Hom P Q)

lemma gammaFixedOb_hom {T : Over B} (a : FixedOb P s T I) :
    gammaFixedOb Q s T I d (FixedOb.hom F a) = FixedOb.hom F (gammaFixedOb P s T I d a) :=
  Subtype.ext (MayOb.map_reindex _ _ _).symm

lemma gammaFixedMor_hom {T : Over B} (f : FixedMor P s T I) :
    gammaFixedMor Q s T I d (FixedMor.hom F f) = FixedMor.hom F (gammaFixedMor P s T I d f) :=
  Subtype.ext (MayMor.map_reindex _ _ _).symm

/-- The May object maps are natural for functors
of graded permutative categories. -/
theorem Fd_hom :
    OIShom F I s Finset.univ ≫ Fd Q s I d = Fd P s I d ≫ OIShom F (imgGrading I d) s Finset.univ := by
  apply (fixedObEquiv Q s _ _).symm.injective
  rw [← gammaFixedOb_symm, fixedObEquiv_symm_hom, ← Category.id_comp (OIShom F I s Finset.univ),
    fixedObEquiv_symm_hom]
  conv_rhs => rw [← Category.id_comp (Fd P s I d)]
  rw [← gammaFixedOb_symm (o := 𝟙 _), gammaFixedOb_hom]

/-- The May arrow maps are natural for functors of graded permutative categories. -/
theorem Φd_hom : OIKhom (s := s) (I := I) F ≫ Φd Q s I d = Φd P s I d ≫ OIKhom (s := s) (I := imgGrading I d) F := by
  apply (fixedMorEquiv Q s _ _).symm.injective
  rw [← gammaFixedMor_symm, fixedMorEquiv_symm_hom, ← Category.id_comp (OIKhom F),
    fixedMorEquiv_symm_hom]
  conv_rhs => rw [← Category.id_comp (Φd P s I d)]
  rw [← gammaFixedMor_symm (p := 𝟙 _), gammaFixedMor_hom]

end hom

/-! ### Comparison labels depend only on comparison coordinates -/

section label

lemma retr_univ_xc {X : Over B} {J : Fin n → ℕ} {R : Finset (Fin n)} (q : X ⟶ P.OI J s) (j : Fin R.card) :
    (q ≫ P.retr J s (Finset.subset_univ R)) ≫ P.xc J s R j =
      (q ≫ P.xc J s Finset.univ (idx (Finset.mem_univ (sEnum R j)))) ≫ P.castX J s (sEnum_idx (Finset.mem_univ _)) := by
  rw [Category.assoc, retr_xc, ← Category.assoc]

variable (h : ConstSymm P)


lemma HIhom_toLab (J : Fin m → ℕ) : HIhom (P.toLab h) J = 𝟙 _ :=
  finProd_ext _ fun k => by simp only [HIhom, finLift_π]; erw [Category.comp_id]

lemma GIhom_toLab (J : Fin m → ℕ) : GIhom (P.toLab h) J = 𝟙 _ :=
  finProd_ext _ fun k => by simp only [GIhom, finLift_π]; erw [Category.comp_id]

lemma KIhom_toLab (J : Fin m → ℕ) : KIhom (P.toLab h) J = 𝟙 _ := by
  rw [KIhom, GIhom_toLab, HIhom_toLab]
  erw [Category.comp_id, Category.comp_id]
  exact lift_fst_snd

/-- The singleton factors of the label category are terminal. -/
noncomputable def isTerminal_XIS_Lab (J : Fin m → ℕ) (S : Finset (Fin m)) : IsTerminal ((P.Lab h).XIS J s S) :=
  isTerminal_finProd _ fun _ => isTerminalTensorUnit

/-- Maps into the label-category object schemes are determined by their comparison coordinates. -/
lemma Lab_OIS_ext {J : Fin m → ℕ} {S : Finset (Fin m)} {X : Over B} {a b : X ⟶ (P.Lab h).OIS J s S}
    (hab : a ≫ (P.Lab h).cc J s S = b ≫ (P.Lab h).cc J s S) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ ((isTerminal_XIS_Lab h J S).hom_ext _ _) hab

/-- The comparison coordinates as a point of the label-category object scheme. -/
noncomputable def ccLab (J : Fin m → ℕ) : P.HI J ⟶ (P.Lab h).OI J s :=
  lift ((isTerminal_XIS_Lab h J Finset.univ).from _) (𝟙 _)

lemma OIShom_toLab (J : Fin m → ℕ) : OIShom (P.toLab h) J s Finset.univ = P.cc J s Finset.univ ≫ ccLab h J := by
  apply Lab_OIS_ext h
  rw [OIShom_cc, HIhom_toLab]
  erw [Category.comp_id, Category.assoc, lift_snd, Category.comp_id]

/-- The comparison-coordinate map `ψ_d : H_I ⟶ H_J` of `F_d`. -/
noncomputable def ψd : P.HI I ⟶ P.HI (imgGrading I d) :=
  ccLab (s := s) h I ≫ Fd (P.Lab h) s I d ≫ (P.Lab h).cc (imgGrading I d) s Finset.univ

/-- With constant symmetry labels, the comparison coordinates
of `F_d(o)` depend only on the comparison coordinates of `o`. -/
theorem Fd_cc : Fd P s I d ≫ P.cc (imgGrading I d) s Finset.univ = P.cc I s Finset.univ ≫ ψd (s := s) d h := by
  have e1 : P.cc (imgGrading I d) s Finset.univ =
      OIShom (P.toLab h) (imgGrading I d) s Finset.univ ≫ (P.Lab h).cc (imgGrading I d) s Finset.univ := by
    rw [OIShom_cc, HIhom_toLab]; erw [Category.comp_id]
  calc Fd P s I d ≫ P.cc (imgGrading I d) s Finset.univ
      = (Fd P s I d ≫ OIShom (P.toLab h) (imgGrading I d) s Finset.univ) ≫
          (P.Lab h).cc (imgGrading I d) s Finset.univ := by
        rw [Category.assoc]; exact congrArg (Fd P s I d ≫ ·) e1
    _ = (OIShom (P.toLab h) I s Finset.univ ≫ Fd (P.Lab h) s I d) ≫ (P.Lab h).cc (imgGrading I d) s Finset.univ := by
        rw [Fd_hom]
    _ = P.cc I s Finset.univ ≫ ψd (s := s) d h := by
        rw [OIShom_toLab, ψd]; simp only [Category.assoc]

/-- The arrow-label map of the label category, read on comparison coordinates and labels. -/
noncomputable def Hlab : P.HI I ⊗ P.KI I ⟶ P.KI (imgGrading I d) :=
  lift (fst _ _ ≫ ccLab (s := s) h I) (snd _ _) ≫ Hd (P.Lab h) s I d

/-- With constant symmetry labels, the arrow labels
`H_d(o, k)` depend only on the comparison coordinates of `o` and on `k`. -/
theorem Hd_cc : Hd P s I d = lift (fst _ _ ≫ P.cc I s Finset.univ) (snd _ _) ≫ Hlab (s := s) d h := by
  have e := Φd_hom (s := s) (I := I) d (P.toLab h)
  have e2 := congrArg (· ≫ snd _ _) e
  simp only [Category.assoc] at e2
  have hK : OIKhom (s := s) (I := imgGrading I d) (P.toLab h) ≫ snd _ _ = snd _ _ := by
    rw [OIKhom, lift_snd, KIhom_toLab, Category.comp_id]
  rw [hK] at e2
  rw [Hd, ← e2, Hlab, OIKhom, KIhom_toLab, Category.comp_id, OIShom_toLab, Hd]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

end label

/-! ### Lowering naturality -/


/-! ### Lowering naturality -/

section lower

variable {T : Over B}

lemma dI_mono {R U : Finset (Fin m)} (hRU : R ⊆ U) : dI I d R ⊆ dI I d U := by
  intro t ht
  simp only [dI, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  obtain ⟨⟨u, hu, hdu⟩, h⟩ := ht
  exact ⟨⟨u, hRU hu, hdu⟩, fun v hv => (h v hv).imp_left fun hvR => hRU hvR⟩

lemma rkW_congr {y y' : ∀ u, T ⟶ P.Xs s (I u)} : ∀ (L : List (Fin m)), (∀ u ∈ L, y u = y' u) →
    rkW y L = rkW y' L
  | [], _ => rfl
  | u :: L, h => by
    show lift (y u) (rkW y L) ≫ _ = lift (y' u) (rkW y' L) ≫ _
    rw [h u List.mem_cons_self, rkW_congr L fun v hv => h v (List.mem_cons_of_mem _ hv)]

lemma cFull_congr {o o' : T ⟶ P.OI I s} (hc : o ≫ P.cc I s Finset.univ = o' ≫ P.cc I s Finset.univ)
    (A : Finset (Fin m)) : cFull o A = cFull o' A := by
  unfold cFull
  split_ifs with h
  · congr 1
    show o ≫ P.cc I s Finset.univ ≫ _ = o' ≫ P.cc I s Finset.univ ≫ _
    rw [← Category.assoc, hc, Category.assoc]
  · rfl

lemma objPt_congr {o o' : T ⟶ P.OI I s} (A : Finset (Fin m)) (hy : ∀ u ∈ A, yOf o u = yOf o' u)
    (hc : o ≫ P.cc I s Finset.univ = o' ≫ P.cc I s Finset.univ) : objPt o A = objPt o' A := by
  unfold objPt
  rw [rkW_congr (sl A) fun u hu => hy u (mem_sl.1 hu), cFull_congr hc]

lemma yOf_ins_mem {U : Finset (Fin m)} (o : T ⟶ P.OIS I s U) {u : Fin m} (hu : u ∈ U) :
    yOf (o ≫ P.ins I s U Finset.univ) u = o ≫ P.xc I s U (idx hu) ≫ P.castX I s (sEnum_idx hu) := by
  show (o ≫ P.ins I s U Finset.univ) ≫ P.xc I s Finset.univ (idx (Finset.mem_univ u)) ≫ P.castX I s _ = _
  have h : sEnum Finset.univ (idx (Finset.mem_univ u)) ∈ U := by rw [sEnum_idx]; exact hu
  rw [Category.assoc, ← Category.assoc (P.ins I s U Finset.univ), P.ins_xc_mem I s U Finset.univ _ h,
    Category.assoc, castX_castX]
  congr 1
  exact xc_castX_eq P I s (idx_congr h hu (sEnum_idx _)) _ _

lemma yOf_retr_ins_mem {R U : Finset (Fin m)} (hRU : R ⊆ U) (o : T ⟶ P.OIS I s U) {u : Fin m} (hu : u ∈ R) :
    yOf (o ≫ P.retr I s hRU ≫ P.ins I s R Finset.univ) u =
      o ≫ P.xc I s U (idx (hRU hu)) ≫ P.castX I s (sEnum_idx (hRU hu)) := by
  rw [← Category.assoc, yOf_ins_mem _ hu, Category.assoc, ← Category.assoc (P.retr I s hRU), retr_xc,
    Category.assoc, castX_castX]
  congr 1
  exact xc_castX_eq P I s (idx_congr _ _ (sEnum_idx _)) _ _

lemma xc_eq_of_yOf {X : Over B} {J : Fin n → ℕ} {a b : X ⟶ P.OI J s} {t : Fin n} (h : yOf a t = yOf b t) :
    a ≫ P.xc J s Finset.univ (idx (Finset.mem_univ t)) = b ≫ P.xc J s Finset.univ (idx (Finset.mem_univ t)) := by
  have h' : a ≫ P.xc J s Finset.univ (idx (Finset.mem_univ t)) ≫ P.castX J s (sEnum_idx (Finset.mem_univ t)) =
      b ≫ P.xc J s Finset.univ (idx (Finset.mem_univ t)) ≫ P.castX J s (sEnum_idx (Finset.mem_univ t)) := h
  have := congrArg (· ≫ P.castX J s (sEnum_idx (Finset.mem_univ t)).symm) h'
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this

/-- Lowering naturality, objects: with constant symmetry
labels, for `R ⊆ U` the retained-support factorizations of `F_d` commute with the retractions:
`F_{d,U} ≫ ρ_{d_I(R) ⊆ d_I(U)} = ρ_{R ⊆ U} ≫ F_{d,R}`. -/
theorem Fd_lower (h : ConstSymm P) {R U : Finset (Fin m)} (hRU : R ⊆ U) :
    (P.ins I s U Finset.univ ≫ Fd P s I d ≫ P.retr (imgGrading I d) s (Finset.subset_univ (dI I d U))) ≫
        P.retr (imgGrading I d) s (dI_mono d hRU) =
      P.retr I s hRU ≫ P.ins I s R Finset.univ ≫ Fd P s I d ≫
        P.retr (imgGrading I d) s (Finset.subset_univ (dI I d R)) := by
  rw [Category.assoc, Category.assoc, retr_comp]
  refine P.OIS_ext (imgGrading I d) (fun j => ?_) ?_
  · set t := sEnum (dI I d R) j
    have htR : t ∈ dI I d R := Finset.orderEmbOfFin_mem _ rfl j
    have key : yOf (P.ins I s U Finset.univ ≫ Fd P s I d) t =
        yOf ((P.retr I s hRU ≫ P.ins I s R Finset.univ) ≫ Fd P s I d) t := by
      rw [Fd_sing, Fd_sing]
      refine objPt_congr _ (fun u hu => ?_) ?_
      · have hdu : d u = some t := by simpa using (PtMap.mem_pre d).1 hu
        simp only [dI, Finset.mem_filter, Finset.mem_univ, true_and] at htR
        rcases htR.2 u hdu with huR | hI
        · rw [show P.ins I s U Finset.univ = 𝟙 _ ≫ P.ins I s U Finset.univ from (Category.id_comp _).symm,
            yOf_ins_mem _ (hRU huR), show P.retr I s hRU ≫ P.ins I s R Finset.univ =
              𝟙 _ ≫ P.retr I s hRU ≫ P.ins I s R Finset.univ from (Category.id_comp _).symm,
            yOf_retr_ins_mem hRU _ huR]
        · exact (IsTerminal.ofIso (P.X_zero s) (eqToIso (congrArg (fun r => P.Xs s r) hI.symm))).hom_ext _ _
      · rw [ins_cc' P I s, Category.assoc, ins_cc' P I s, retr_cc' P I s]
    have hx := xc_eq_of_yOf key
    rw [show P.ins I s U Finset.univ ≫ Fd P s I d ≫ P.retr (imgGrading I d) s (Finset.subset_univ (dI I d R)) =
        (P.ins I s U Finset.univ ≫ Fd P s I d) ≫ P.retr (imgGrading I d) s (Finset.subset_univ (dI I d R)) from
          (Category.assoc _ _ _).symm, retr_univ_xc, hx,
      show P.retr I s hRU ≫ P.ins I s R Finset.univ ≫ Fd P s I d ≫
          P.retr (imgGrading I d) s (Finset.subset_univ (dI I d R)) =
        ((P.retr I s hRU ≫ P.ins I s R Finset.univ) ≫ Fd P s I d) ≫
          P.retr (imgGrading I d) s (Finset.subset_univ (dI I d R)) by simp only [Category.assoc],
      retr_univ_xc]
  · simp only [Category.assoc]
    rw [retr_cc' P (imgGrading I d) s, Fd_cc d h, ← Category.assoc (P.ins I s U _), ins_cc' P I s,
      ← Category.assoc (P.ins I s R _), ins_cc' P I s, ← Category.assoc, retr_cc' P I s]

/-- Lowering naturality, arrows: with constant symmetry
labels the arrow-label map of the rigid factorizations commutes with the retractions. -/
theorem Hd_lower (h : ConstSymm P) {R U : Finset (Fin m)} (hRU : R ⊆ U) :
    lift (fst _ _ ≫ P.ins I s U Finset.univ) (snd _ _) ≫ Hd P s I d =
      lift (fst _ _ ≫ P.retr I s hRU ≫ P.ins I s R Finset.univ) (snd (P.OIS I s U) (P.KI I)) ≫ Hd P s I d := by
  rw [Hd_cc d h, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, comp_lift, Category.assoc, ins_cc' P I s, retr_cc' P I s, lift_fst_assoc]
  · simp only [lift_snd, comp_lift]

end lower

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
