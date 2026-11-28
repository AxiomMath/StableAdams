module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMapActionNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.Naturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functors of graded permutative categories on fixed-index models
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P Q : GradedPermCat (Over B)} (F : GradedPermCat.Hom P Q) {s : SimplexCategoryᵒᵖ}
  {T : Over B} {n : ℕ} {I : Fin n → ℕ}

/-! ### The maps of models -/

/-- The singleton map `∏ₜ X^{i_t}_P ⟶ ∏ₜ X^{i_t}_Q`. -/
noncomputable def XIShom (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) : P.XIS I s S ⟶ Q.XIS I s S :=
  finLift _ fun k => finπ _ k ≫ (F.fX _).app s

/-- The comparison label map `H_I^P ⟶ H_I^Q`. -/
noncomputable def HIhom (I : Fin n → ℕ) : P.HI I ⟶ Q.HI I := finLift _ fun k => finπ _ k ≫ F.fG _

/-- The singleton label map `G^I_P ⟶ G^I_Q`. -/
noncomputable def GIhom (I : Fin n → ℕ) : P.GI I ⟶ Q.GI I := finLift _ fun k => finπ _ k ≫ F.fG _

/-- The object map `O_{I,S}^P ⟶ O_{I,S}^Q`. -/
noncomputable def OIShom (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) : P.OIS I s S ⟶ Q.OIS I s S :=
  lift (fst _ _ ≫ XIShom F I s S) (snd _ _ ≫ HIhom F I)

/-- The label map `K_I^P ⟶ K_I^Q`. -/
noncomputable def KIhom (I : Fin n → ℕ) : P.KI I ⟶ Q.KI I := lift (fst _ _ ≫ GIhom F I) (snd _ _ ≫ HIhom F I)

lemma OIShom_xc {S : Finset (Fin n)} (k : Fin S.card) :
    OIShom F I s S ≫ Q.xc I s S k = P.xc I s S k ≫ (F.fX _).app s := by
  simp [OIShom, XIShom, xc, finLift_π]

lemma OIShom_cc {S : Finset (Fin n)} : OIShom F I s S ≫ Q.cc I s S = P.cc I s S ≫ HIhom F I := by
  simp [OIShom, cc]

lemma KIhom_gc (u : Fin n) : KIhom F I ≫ Q.gc I u = P.gc I u ≫ F.fG _ := by
  simp [KIhom, GIhom, gc, finLift_π]

lemma KIhom_hc : KIhom F I ≫ Q.hc I = P.hc I ≫ HIhom F I := by simp [KIhom, hc]

lemma HIhom_finπ (k) : HIhom F I ≫ finπ _ k = finπ _ k ≫ F.fG _ := finLift_π _ _ _

lemma mul_HIhom {X : Over B} (a b : X ⟶ P.HI I) : (a * b) ≫ HIhom F I = (a ≫ HIhom F I) * (b ≫ HIhom F I) :=
  finProd_ext _ fun k => by
    rw [Category.assoc, HIhom_finπ, ← Category.assoc, mul_finπ, F.fG_mul, mul_finπ]
    simp only [Category.assoc, HIhom_finπ]

lemma mul_GIhom {X : Over B} (a b : X ⟶ P.GI I) : (a * b) ≫ GIhom F I = (a ≫ GIhom F I) * (b ≫ GIhom F I) :=
  finProd_ext _ fun k => by
    rw [Category.assoc, GIhom, finLift_π, ← Category.assoc, mul_finπ, F.fG_mul, mul_finπ]
    simp only [Category.assoc, finLift_π]

lemma one_HIhom {X : Over B} : (1 : X ⟶ P.HI I) ≫ HIhom F I = 1 :=
  finProd_ext _ fun k => by rw [Category.assoc, HIhom_finπ, ← Category.assoc, one_finπ, F.fG_one, one_finπ]

lemma one_GIhom {X : Over B} : (1 : X ⟶ P.GI I) ≫ GIhom F I = 1 :=
  finProd_ext _ fun k => by
    rw [Category.assoc, GIhom, finLift_π, ← Category.assoc, one_finπ, F.fG_one, one_finπ]

lemma mul_KIhom {X : Over B} (a b : X ⟶ P.KI I) : (a * b) ≫ KIhom F I = (a ≫ KIhom F I) * (b ≫ KIhom F I) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, KIhom, lift_fst]
    rw [← Category.assoc, MonObj.mul_comp a b (fst _ _), mul_GIhom, MonObj.mul_comp _ _ (fst _ _)]
    simp only [Category.assoc, lift_fst]
  · simp only [Category.assoc, KIhom, lift_snd]
    rw [← Category.assoc, MonObj.mul_comp a b (snd _ _), mul_HIhom, MonObj.mul_comp _ _ (snd _ _)]
    simp only [Category.assoc, lift_snd]

lemma one_KIhom {X : Over B} : (1 : X ⟶ P.KI I) ≫ KIhom F I = 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, KIhom, lift_fst, ← Category.assoc, MonObj.one_comp, one_GIhom, MonObj.one_comp]
  · rw [Category.assoc, KIhom, lift_snd, ← Category.assoc, MonObj.one_comp, one_HIhom, MonObj.one_comp]

/-- The model maps are equivariant. -/
theorem OIShom_act (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) {X : Over B} (o : X ⟶ P.OIS I s S) (k : X ⟶ P.KI I) :
    (lift o k ≫ P.actMap I s S) ≫ OIShom F I s S = lift (o ≫ OIShom F I s S) (k ≫ KIhom F I) ≫ Q.actMap I s S := by
  refine Q.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc (lift o k ≫ P.actMap I s S) (OIShom F I s S) (Q.xc I s S j), OIShom_xc,
      Category.assoc (lift o k) (P.actMap I s S) (P.xc I s S j ≫ (F.fX _).app s), actMap_xc',
      ← Category.assoc _ ((P.act _ s).act) ((F.fX _).app s), F.act,
      Category.assoc (lift (o ≫ OIShom F I s S) (k ≫ KIhom F I)) (Q.actMap I s S) (Q.xc I s S j),
      Q.actMap_xc, Category.assoc o (OIShom F I s S) (Q.xc I s S j), OIShom_xc,
      Category.assoc k (KIhom F I) (Q.gc I _), KIhom_gc]
    simp only [Category.assoc]
  · rw [Category.assoc (lift o k ≫ P.actMap I s S) (OIShom F I s S) (Q.cc I s S), OIShom_cc,
      ← Category.assoc (lift o k ≫ P.actMap I s S) (P.cc I s S) (HIhom F I),
      Category.assoc (lift o k) (P.actMap I s S) (P.cc I s S), P.actMap_cc, mul_HIhom,
      Category.assoc (lift (o ≫ OIShom F I s S) (k ≫ KIhom F I)) (Q.actMap I s S) (Q.cc I s S),
      Q.actMap_cc, Category.assoc o (OIShom F I s S) (Q.cc I s S), OIShom_cc,
      Category.assoc k (KIhom F I) (Q.hc I), KIhom_hc]
    simp only [Category.assoc]

/-- The model maps are simplicial. -/
theorem OIShom_simp (I : Fin n → ℕ) {s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (S : Finset (Fin n)) :
    OIShom F I s S ≫ Q.OISmap I S α = P.OISmap I S α ≫ OIShom F I s' S := by
  refine Q.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc (OIShom F I s S) (Q.OISmap I S α) (Q.xc I s' S j), Q.OISmap_xc,
      ← Category.assoc (OIShom F I s S) (Q.xc I s S j), OIShom_xc,
      Category.assoc (P.OISmap I S α) (OIShom F I s' S) (Q.xc I s' S j), OIShom_xc,
      ← Category.assoc (P.OISmap I S α) (P.xc I s' S j), P.OISmap_xc,
      Category.assoc (P.xc I s S j) ((P.X _).map α) ((F.fX _).app s'), (F.fX _).naturality]
    rfl
  · rw [Category.assoc (OIShom F I s S) (Q.OISmap I S α) (Q.cc I s' S), Q.OISmap_cc, OIShom_cc,
      Category.assoc (P.OISmap I S α) (OIShom F I s' S) (Q.cc I s' S), OIShom_cc,
      ← Category.assoc (P.OISmap I S α) (P.cc I s' S), P.OISmap_cc]

/-- The model maps as an internal coordinate functor. -/
noncomputable def homCoord (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) :
    InternalCoordFunctor (P.actIS I s S) (Q.actIS I s S) where
  F := OIShom F I s S
  L := snd _ _ ≫ KIhom F I
  tgt x g := by rw [lift_snd_assoc]; exact OIShom_act F I s S x g
  one x := by rw [lift_snd_assoc, one_KIhom]
  mul x g h := by rw [lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, mul_KIhom]

/-- The model maps as a simplicial coordinate functor, acting on bisimplicial nerves and diagonals. -/
noncomputable def homSimpCoord (S : Finset (Fin n)) :
    SimplicialCoordFunctor (actSimp P I S) (actSimp Q I S) where
  Φ s := homCoord F s S
  F_natural α := OIShom_simp F I α S
  L_natural α := by
    show (P.OISmap I S α ▷ P.KI I) ≫ snd _ _ ≫ KIhom F I = snd _ _ ≫ KIhom F I
    rw [← Category.assoc, whiskerRight_snd]

/-! ### The model maps represent the functor on fixed-grading May data -/

lemma hom_rkO {r : ℕ} (y : T ⟶ P.Xs s r) : (homW s F T.hom).obj (rkO r y) = rkO r (y ≫ (F.fX r).app s) :=
  Subtype.ext (by
    show (y.left ≫ P.ιO s r) ≫ TOF F s = (y ≫ (F.fX r).app s).left ≫ Q.ιO s r
    rw [Category.assoc, ι_TOF, Over.comp_left, Category.assoc])

lemma hom_rkM {r : ℕ} (z : T ⟶ P.Ms s r) : (homW s F T.hom).map (rkM r z) = rkM r (z ≫ msMapF F s r) :=
  Subtype.ext (by
    show (z.left ≫ P.ιM s r) ≫ TMF F s = (z ≫ msMapF F s r).left ≫ Q.ιM s r
    rw [Category.assoc, ι_TMF, Over.comp_left, Category.assoc])

lemma lift_msMapF {r : ℕ} (y : T ⟶ P.Xs s r) (g : T ⟶ P.G r) :
    lift y g ≫ msMapF F s r = lift (y ≫ (F.fX r).app s) (g ≫ F.fG r) := by
  simp [msMapF]

lemma rkW_hom (y : ∀ u, T ⟶ P.Xs s (I u)) :
    ∀ L : List (Fin n), rkW (fun u => y u ≫ (F.fX (I u)).app s) L = rkW y L ≫ (F.fX (lr I L)).app s
  | [] => by
    show toUnit T ≫ Q.pt 0 s = (toUnit T ≫ P.pt 0 s) ≫ (F.fX 0).app s
    rw [Category.assoc, F.pt]
  | u :: L => by
    show lift (y u ≫ (F.fX (I u)).app s) (rkW (fun u => y u ≫ (F.fX (I u)).app s) L) ≫ Q.tX (I u) (lr I L) s =
      (lift (y u) (rkW y L) ≫ P.tX (I u) (lr I L) s) ≫ (F.fX (I u + lr I L)).app s
    rw [rkW_hom y L]
    exact (F.tX _ _ s _ _).symm

lemma xc_cast_hom (o : T ⟶ P.OI I s) (j : Fin Finset.univ.card) {u : Fin n} (e : sEnum Finset.univ j = u) :
    (o ≫ OIShom F I s Finset.univ) ≫ Q.xc I s Finset.univ j ≫ Q.castX I s e =
      (o ≫ P.xc I s Finset.univ j ≫ P.castX I s e) ≫ (F.fX (I u)).app s := by
  subst e
  simp only [castX, eqToHom_refl, Category.comp_id]
  rw [Category.assoc o, OIShom_xc, Category.assoc o]

lemma yOf_hom (o : T ⟶ P.OI I s) (u : Fin n) :
    yOf (o ≫ OIShom F I s Finset.univ) u = yOf o u ≫ (F.fX (I u)).app s :=
  xc_cast_hom F o _ _

lemma fG_eqToHom_CompSub {A A' : CompSub n} (e : A = A') :
    F.fG (muI I A.1) ≫ eqToHom (congrArg (fun A : CompSub n => Q.G (muI I A.1)) e) =
      eqToHom (congrArg (fun A : CompSub n => P.G (muI I A.1)) e) ≫ F.fG (muI I A'.1) := by
  subst e; simp

lemma fG_eqToHom {a b : ℕ} (e : a = b) :
    F.fG a ≫ eqToHom (congrArg Q.G e) = eqToHom (congrArg P.G e) ≫ F.fG b := by
  subst e; simp

lemma cOf_hom (o : T ⟶ P.OI I s) (A : CompSub n) :
    cOf (o ≫ OIShom F I s Finset.univ) A = cOf o A ≫ F.fG (muI I A.1) := by
  show (o ≫ OIShom F I s Finset.univ) ≫ Q.cc I s Finset.univ ≫ finπ _ _ ≫ eqToHom _ =
    (o ≫ P.cc I s Finset.univ ≫ finπ _ _ ≫ eqToHom _) ≫ _
  rw [Category.assoc o, ← Category.assoc (OIShom F I s Finset.univ), OIShom_cc, Category.assoc,
    ← Category.assoc (HIhom F I), HIhom_finπ, Category.assoc,
    fG_eqToHom_CompSub F ((compEnum n).apply_symm_apply A)]
  simp only [Category.assoc]

/-- A functor of graded permutative categories on fixed-grading May objects. -/
noncomputable def FixedOb.hom (a : FixedOb P s T I) : FixedOb Q s T I :=
  ⟨a.1.map n (homW s F T.hom), fun u => by
    obtain ⟨y, hy⟩ := a.2 u
    exact ⟨y ≫ (F.fX (I u)).app s, by rw [← hom_rkO, ← hy]; rfl⟩⟩

/-- The object map of models represents the
functor on fixed-grading May objects. -/
theorem fixedObEquiv_symm_hom (o : T ⟶ P.OI I s) :
    (fixedObEquiv Q s T I).symm (o ≫ OIShom F I s Finset.univ) = FixedOb.hom F ((fixedObEquiv P s T I).symm o) := by
  apply Subtype.ext
  show _ = MayOb.map n (homW s F T.hom) ((fixedObEquiv P s T I).symm o).1
  rw [fixedObEquiv_symm_val, fixedObEquiv_symm_val, MayCoord.toOb_map]
  congr 1
  have hy : yOf (o ≫ OIShom F I s Finset.univ) = fun u => yOf o u ≫ (F.fX (I u)).app s :=
    funext fun u => yOf_hom F o u
  refine MayCoord.ext' (funext fun u => ?_) (funext fun A => ?_)
  · show rkO (I u) (yOf (o ≫ OIShom F I s Finset.univ) u) = (homW s F T.hom).obj (rkO (I u) (yOf o u))
    rw [hom_rkO, hy]
  · show extE (rkX (yOf (o ≫ OIShom F I s Finset.univ))) (cArr (o ≫ OIShom F I s Finset.univ)) A =
      (homW s F T.hom).map (extE (rkX (yOf o)) (cArr o) A)
    unfold extE
    split_ifs with h
    · rw [cArr_val, cArr_val, hom_rkM, lift_msMapF, cOf_hom, hy, rkW_hom, Category.assoc, Category.assoc,
        fG_eqToHom F (lr_sl I A).symm]
    · rw [(homW s F T.hom).map_ident, (homW s F T.hom).obj_wT, hy]
      congr 2
      funext u
      exact (hom_rkO F _).symm

/-- A functor of graded permutative categories on fixed-grading arrows. -/
noncomputable def FixedMor.hom (f : FixedMor P s T I) : FixedMor Q s T I :=
  ⟨MayMor.map n (homW s F T.hom) f.1, fun u => by
    obtain ⟨y, hy⟩ := f.2 u
    exact ⟨y ≫ (F.fX (I u)).app s, by rw [← hom_rkO, ← hy]; rfl⟩⟩

/-- The arrow map of models `O_I × K_I ⟶ O_I × K_I`. -/
noncomputable abbrev OIKhom : P.OI I s ⊗ P.KI I ⟶ Q.OI I s ⊗ Q.KI I :=
  lift (fst _ _ ≫ OIShom F I s Finset.univ) (snd _ _ ≫ KIhom F I)

/-- The arrow map of models represents the
functor on fixed-grading arrows. -/
theorem fixedMorEquiv_symm_hom (p : T ⟶ P.OI I s ⊗ P.KI I) :
    (fixedMorEquiv Q s T I).symm (p ≫ OIKhom F) = FixedMor.hom F ((fixedMorEquiv P s T I).symm p) := by
  apply Subtype.ext
  have e1 : (p ≫ OIKhom F) ≫ fst _ _ = (p ≫ fst _ _) ≫ OIShom F I s Finset.univ := by
    rw [Category.assoc, lift_fst, Category.assoc]
  have e2 : (p ≫ OIKhom F) ≫ snd _ _ = (p ≫ snd _ _) ≫ KIhom F I := by
    rw [Category.assoc, lift_snd, Category.assoc]
  have hsrc : ((fixedMorEquiv Q s T I).symm (p ≫ OIKhom F)).1.src =
      (((fixedMorEquiv P s T I).symm p).1.src).map n (homW s F T.hom) := by
    rw [fixedMorEquiv_symm_src, fixedMorEquiv_symm_src, e1, fixedObEquiv_symm_hom]; rfl
  have htgt : ((fixedMorEquiv Q s T I).symm (p ≫ OIKhom F)).1.tgt =
      (((fixedMorEquiv P s T I).symm p).1.tgt).map n (homW s F T.hom) := by
    have ea : (p ≫ OIKhom F) ≫ Q.actMap I s Finset.univ = (p ≫ P.actMap I s Finset.univ) ≫ OIShom F I s Finset.univ :=
      calc (p ≫ OIKhom F) ≫ Q.actMap I s Finset.univ
          = lift ((p ≫ fst _ _) ≫ OIShom F I s Finset.univ) ((p ≫ snd _ _) ≫ KIhom F I) ≫ Q.actMap I s Finset.univ := by
            rw [← e1, ← e2, lift_fst_snd_comp]
        _ = (lift (p ≫ fst _ _) (p ≫ snd _ _) ≫ P.actMap I s Finset.univ) ≫ OIShom F I s Finset.univ :=
            (OIShom_act F I s Finset.univ (p ≫ fst _ _) (p ≫ snd _ _)).symm
        _ = (p ≫ P.actMap I s Finset.univ) ≫ OIShom F I s Finset.univ := by rw [lift_fst_snd_comp]
    rw [fixedMorEquiv_symm_tgt, fixedMorEquiv_symm_tgt, ea, fixedObEquiv_symm_hom]
    rfl
  refine MayMor.ext' n hsrc htgt (MayHom.α_eq_of_single _ _ hsrc htgt fun u => ?_)
  show _ = (homW s F T.hom).map (((fixedMorEquiv P s T I).symm p).1.hom.α {u})
  rw [fixedMorEquiv_symm_lab, fixedMorEquiv_symm_lab, hom_rkM, lift_msMapF, e1, e2, yOf_hom]
  congr 2
  have := KIhom_gc F (I := I) u
  simp only [gc] at this
  simp only [Category.assoc, this]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
