module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.PointCategory
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingArrow
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingActionCategory
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps over a change of base on fixed-index models
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B B' : Scheme.{0}} {b : B' ⟶ B} {P' : GradedPermCat (Over B')} {P : GradedPermCat (Over B)}
  (β : BCHom b P' P) {s : SimplexCategoryᵒᵖ} {T' : Over B'} {n : ℕ} {I : Fin n → ℕ}

/-! ### The maps of models -/

/-- The singleton map `(Over.map b) ∏ₜ X'^{i_t} ⟶ ∏ₜ X^{i_t}`. -/
noncomputable def XISbc (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) :
    (Over.map b).obj (P'.XIS I s S) ⟶ P.XIS I s S :=
  finLift _ fun k => (Over.map b).map (finπ _ k) ≫ β.φX _ s

/-- The comparison label map `(Over.map b) H_I' ⟶ H_I`. -/
noncomputable def HIbc (I : Fin n → ℕ) : (Over.map b).obj (P'.HI I) ⟶ P.HI I :=
  finLift _ fun k => (Over.map b).map (finπ _ k) ≫ β.φG _

/-- The singleton label map `(Over.map b) G'^I ⟶ G^I`. -/
noncomputable def GIbc (I : Fin n → ℕ) : (Over.map b).obj (P'.GI I) ⟶ P.GI I :=
  finLift _ fun k => (Over.map b).map (finπ _ k) ≫ β.φG _

/-- The object map `(Over.map b) O_{I,S}' ⟶ O_{I,S}`. -/
noncomputable def OISbc (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) :
    (Over.map b).obj (P'.OIS I s S) ⟶ P.OIS I s S :=
  lift ((Over.map b).map (fst _ _) ≫ XISbc β I s S) ((Over.map b).map (snd _ _) ≫ HIbc β I)

/-- The label map `(Over.map b) K_I' ⟶ K_I`. -/
noncomputable def KIbc (I : Fin n → ℕ) : (Over.map b).obj (P'.KI I) ⟶ P.KI I :=
  lift ((Over.map b).map (fst _ _) ≫ GIbc β I) ((Over.map b).map (snd _ _) ≫ HIbc β I)

@[reassoc] lemma OISbc_xc {S : Finset (Fin n)} (k : Fin S.card) :
    OISbc β I s S ≫ P.xc I s S k = (Over.map b).map (P'.xc I s S k) ≫ β.φX _ s := by
  simp [OISbc, XISbc, xc, finLift_π]

@[reassoc] lemma OISbc_cc {S : Finset (Fin n)} :
    OISbc β I s S ≫ P.cc I s S = (Over.map b).map (P'.cc I s S) ≫ HIbc β I := by
  simp [OISbc, cc]

@[reassoc] lemma KIbc_gc (u : Fin n) : KIbc β I ≫ P.gc I u = (Over.map b).map (P'.gc I u) ≫ β.φG _ := by
  simp [KIbc, GIbc, gc, finLift_π]

@[reassoc] lemma KIbc_hc : KIbc β I ≫ P.hc I = (Over.map b).map (P'.hc I) ≫ HIbc β I := by
  simp [KIbc, hc]

@[reassoc] lemma HIbc_finπ (k) : HIbc β I ≫ finπ _ k = (Over.map b).map (finπ _ k) ≫ β.φG _ :=
  finLift_π _ _ _

@[reassoc] lemma GIbc_finπ (k) : GIbc β I ≫ finπ _ k = (Over.map b).map (finπ _ k) ≫ β.φG _ :=
  finLift_π _ _ _

lemma mul_HIbc {X : Over B'} (a c : X ⟶ P'.HI I) :
    (Over.map b).map (a * c) ≫ HIbc β I = ((Over.map b).map a ≫ HIbc β I) * ((Over.map b).map c ≫ HIbc β I) :=
  finProd_ext _ fun k => by
    rw [Category.assoc, HIbc_finπ, ← Functor.map_comp_assoc, mul_finπ, β.mul, mul_finπ]
    simp only [Category.assoc, HIbc_finπ, Functor.map_comp]

lemma mul_GIbc {X : Over B'} (a c : X ⟶ P'.GI I) :
    (Over.map b).map (a * c) ≫ GIbc β I = ((Over.map b).map a ≫ GIbc β I) * ((Over.map b).map c ≫ GIbc β I) :=
  finProd_ext _ fun k => by
    rw [Category.assoc, GIbc_finπ, ← Functor.map_comp_assoc, mul_finπ, β.mul, mul_finπ]
    simp only [Category.assoc, GIbc_finπ, Functor.map_comp]

lemma one_HIbc {X : Over B'} : (Over.map b).map (1 : X ⟶ P'.HI I) ≫ HIbc β I = 1 :=
  finProd_ext _ fun k => by
    rw [Category.assoc, HIbc_finπ, ← Functor.map_comp_assoc, one_finπ, β.one, one_finπ]

lemma one_GIbc {X : Over B'} : (Over.map b).map (1 : X ⟶ P'.GI I) ≫ GIbc β I = 1 :=
  finProd_ext _ fun k => by
    rw [Category.assoc, GIbc_finπ, ← Functor.map_comp_assoc, one_finπ, β.one, one_finπ]

lemma mul_KIbc {X : Over B'} (a c : X ⟶ P'.KI I) :
    (Over.map b).map (a * c) ≫ KIbc β I = ((Over.map b).map a ≫ KIbc β I) * ((Over.map b).map c ≫ KIbc β I) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, KIbc, lift_fst]
    rw [← Functor.map_comp_assoc, MonObj.mul_comp a c (fst _ _), mul_GIbc, MonObj.mul_comp _ _ (fst _ _)]
    simp only [Category.assoc, lift_fst, Functor.map_comp]
  · simp only [Category.assoc, KIbc, lift_snd]
    rw [← Functor.map_comp_assoc, MonObj.mul_comp a c (snd _ _), mul_HIbc, MonObj.mul_comp _ _ (snd _ _)]
    simp only [Category.assoc, lift_snd, Functor.map_comp]

lemma one_KIbc {X : Over B'} : (Over.map b).map (1 : X ⟶ P'.KI I) ≫ KIbc β I = 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, KIbc, lift_fst, ← Functor.map_comp_assoc, MonObj.one_comp, one_GIbc,
      MonObj.one_comp]
  · rw [Category.assoc, KIbc, lift_snd, ← Functor.map_comp_assoc, MonObj.one_comp, one_HIbc,
      MonObj.one_comp]

/-- The model maps over `b` are equivariant. -/
theorem OISbc_act (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) {X : Over B'}
    (o : X ⟶ P'.OIS I s S) (k : X ⟶ P'.KI I) :
    (Over.map b).map (lift o k ≫ P'.actMap I s S) ≫ OISbc β I s S =
      lift ((Over.map b).map o ≫ OISbc β I s S) ((Over.map b).map k ≫ KIbc β I) ≫ P.actMap I s S := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc, OISbc_xc, ← Functor.map_comp_assoc, Category.assoc, P'.actMap_xc, β.act,
      Category.assoc (lift _ _) (P.actMap I s S), P.actMap_xc, Category.assoc ((Over.map b).map o),
      OISbc_xc, Category.assoc ((Over.map b).map k), KIbc_gc]
    simp only [Functor.map_comp, Category.assoc]
  · rw [Category.assoc, OISbc_cc, ← Functor.map_comp_assoc, Category.assoc, P'.actMap_cc, mul_HIbc,
      Category.assoc (lift _ _) (P.actMap I s S), P.actMap_cc, Category.assoc ((Over.map b).map o),
      OISbc_cc, Category.assoc ((Over.map b).map k), KIbc_hc]
    simp only [Functor.map_comp, Category.assoc]

/-- The model maps over `b` are simplicial. -/
theorem OISbc_simp (I : Fin n → ℕ) {s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (S : Finset (Fin n)) :
    (Over.map b).map (P'.OISmap I S α) ≫ OISbc β I s' S = OISbc β I s S ≫ P.OISmap I S α := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc, OISbc_xc, ← Functor.map_comp_assoc, P'.OISmap_xc, Functor.map_comp_assoc,
      β.φX_nat, Category.assoc, P.OISmap_xc, ← Category.assoc (OISbc β I s S), OISbc_xc, Category.assoc]
  · rw [Category.assoc, OISbc_cc, ← Functor.map_comp_assoc, P'.OISmap_cc, Category.assoc,
      P.OISmap_cc, OISbc_cc]

/-! ### The model maps represent `β` on fixed-grading May data -/

lemma bcW_rkO {r : ℕ} (y : T' ⟶ P'.Xs s r) :
    (bcW β s T'.hom).obj (rkO r y) = rkO (T := (Over.map b).obj T') r ((Over.map b).map y ≫ β.φX r s) :=
  Subtype.ext (by
    show (y.left ≫ P'.ιO s r) ≫ TOb β s = ((Over.map b).map y ≫ β.φX r s).left ≫ P.ιO s r
    rw [Category.assoc, ι_TOb]; rfl)

lemma bcW_rkM {r : ℕ} (z : T' ⟶ P'.Ms s r) :
    (bcW β s T'.hom).map (rkM r z) = rkM (T := (Over.map b).obj T') r ((Over.map b).map z ≫ msb β s r) :=
  Subtype.ext (by
    show (z.left ≫ P'.ιM s r) ≫ TMb β s = ((Over.map b).map z ≫ msb β s r).left ≫ P.ιM s r
    rw [Category.assoc, ι_TMb]; rfl)

lemma lift_msb {r : ℕ} (y : T' ⟶ P'.Xs s r) (g : T' ⟶ P'.G r) :
    (Over.map b).map (lift y g) ≫ msb β s r = lift ((Over.map b).map y ≫ β.φX r s) ((Over.map b).map g ≫ β.φG r) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, msb_fst, ← Functor.map_comp_assoc, lift_fst, lift_fst]
  · rw [Category.assoc, msb_snd, ← Functor.map_comp_assoc, lift_snd, lift_snd]

lemma rkW_bc (y : ∀ u, T' ⟶ P'.Xs s (I u)) :
    ∀ L : List (Fin n), rkW (T := (Over.map b).obj T') (fun u => (Over.map b).map (y u) ≫ β.φX (I u) s) L =
      (Over.map b).map (rkW y L) ≫ β.φX (lr I L) s
  | [] => by
    show toUnit ((Over.map b).obj T') ≫ P.pt 0 s = (Over.map b).map (toUnit T' ≫ P'.pt 0 s) ≫ β.φX 0 s
    rw [β.pt]
  | u :: L => by
    show lift ((Over.map b).map (y u) ≫ β.φX (I u) s)
        (rkW (T := (Over.map b).obj T') (fun u => (Over.map b).map (y u) ≫ β.φX (I u) s) L) ≫
          P.tX (I u) (lr I L) s =
      (Over.map b).map (lift (y u) (rkW y L) ≫ P'.tX (I u) (lr I L) s) ≫ β.φX (I u + lr I L) s
    rw [rkW_bc y L]
    exact (β.tX _ _ s _ _).symm

lemma xc_cast_bc (o : T' ⟶ P'.OI I s) (j : Fin Finset.univ.card) {u : Fin n} (e : sEnum Finset.univ j = u) :
    ((Over.map b).map o ≫ OISbc β I s Finset.univ) ≫ P.xc I s Finset.univ j ≫ P.castX I s e =
      (Over.map b).map (o ≫ P'.xc I s Finset.univ j ≫ P'.castX I s e) ≫ β.φX (I u) s := by
  subst e
  simp only [castX, eqToHom_refl, Category.comp_id]
  rw [Category.assoc, OISbc_xc]
  simp only [Functor.map_comp, Category.assoc]

lemma yOf_bc (o : T' ⟶ P'.OI I s) (u : Fin n) :
    yOf ((Over.map b).map o ≫ OISbc β I s Finset.univ) u = (Over.map b).map (yOf o u) ≫ β.φX (I u) s :=
  xc_cast_bc β o _ _

lemma φG_eqToHom_CompSub {A A' : CompSub n} (e : A = A') :
    β.φG (muI I A.1) ≫ eqToHom (congrArg (fun A : CompSub n => P.G (muI I A.1)) e) =
      (Over.map b).map (eqToHom (congrArg (fun A : CompSub n => P'.G (muI I A.1)) e)) ≫ β.φG (muI I A'.1) := by
  subst e; simp

lemma φG_eqToHom {a c : ℕ} (e : a = c) :
    β.φG a ≫ eqToHom (congrArg P.G e) = (Over.map b).map (eqToHom (congrArg P'.G e)) ≫ β.φG c := by
  subst e; simp

lemma cOf_bc (o : T' ⟶ P'.OI I s) (A : CompSub n) :
    cOf ((Over.map b).map o ≫ OISbc β I s Finset.univ) A = (Over.map b).map (cOf o A) ≫ β.φG (muI I A.1) := by
  show ((Over.map b).map o ≫ OISbc β I s Finset.univ) ≫ P.cc I s Finset.univ ≫ finπ _ _ ≫ eqToHom _ =
    (Over.map b).map (o ≫ P'.cc I s Finset.univ ≫ finπ _ _ ≫ eqToHom _) ≫ _
  rw [Category.assoc, OISbc_cc_assoc, HIbc_finπ_assoc,
    φG_eqToHom_CompSub β ((compEnum n).apply_symm_apply A)]
  simp only [Functor.map_comp, Category.assoc]

/-- A map over `b` on fixed-grading May objects. -/
noncomputable def FixedOb.bc (a : FixedOb P' s T' I) : FixedOb P s ((Over.map b).obj T') I :=
  ⟨a.1.map n (bcW β s T'.hom), fun u => by
    obtain ⟨y, hy⟩ := a.2 u
    exact ⟨(Over.map b).map y ≫ β.φX (I u) s, by rw [← bcW_rkO, ← hy]; rfl⟩⟩

/-- The object map of models over `b` represents
`β` on fixed-grading May objects. -/
theorem fixedObEquiv_symm_bc (o : T' ⟶ P'.OI I s) :
    (fixedObEquiv P s ((Over.map b).obj T') I).symm ((Over.map b).map o ≫ OISbc β I s Finset.univ) =
      FixedOb.bc β ((fixedObEquiv P' s T' I).symm o) := by
  apply Subtype.ext
  show _ = MayOb.map n (bcW β s T'.hom) ((fixedObEquiv P' s T' I).symm o).1
  rw [fixedObEquiv_symm_val, fixedObEquiv_symm_val, MayCoord.toOb_map]
  congr 1
  have hy : yOf ((Over.map b).map o ≫ OISbc β I s Finset.univ) =
      fun u => (Over.map b).map (yOf o u) ≫ β.φX (I u) s :=
    funext fun u => yOf_bc β o u
  refine MayCoord.ext' (funext fun u => ?_) (funext fun A => ?_)
  · show rkO (I u) (yOf ((Over.map b).map o ≫ OISbc β I s Finset.univ) u) =
      (bcW β s T'.hom).obj (rkO (I u) (yOf o u))
    rw [bcW_rkO, hy]
  · show extE (rkX (yOf ((Over.map b).map o ≫ OISbc β I s Finset.univ)))
        (cArr ((Over.map b).map o ≫ OISbc β I s Finset.univ)) A =
      (bcW β s T'.hom).map (extE (rkX (yOf o)) (cArr o) A)
    unfold extE
    split_ifs with h
    · rw [cArr_val, cArr_val, bcW_rkM, lift_msb, cOf_bc, hy, rkW_bc, Category.assoc,
        φG_eqToHom β (lr_sl I A).symm, Functor.map_comp_assoc]
    · rw [(bcW β s T'.hom).map_ident, (bcW β s T'.hom).obj_wT, hy]
      congr 2
      funext u
      exact (bcW_rkO β _).symm

/-- A map over `b` on fixed-grading arrows. -/
noncomputable def FixedMor.bc (f : FixedMor P' s T' I) : FixedMor P s ((Over.map b).obj T') I :=
  ⟨MayMor.map n (bcW β s T'.hom) f.1, fun u => by
    obtain ⟨y, hy⟩ := f.2 u
    exact ⟨(Over.map b).map y ≫ β.φX (I u) s, by rw [← bcW_rkO, ← hy]; rfl⟩⟩

/-- The arrow map of models `(Over.map b) (O_I' × K_I') ⟶ O_I × K_I`. -/
noncomputable abbrev OIKbc : (Over.map b).obj (P'.OI I s ⊗ P'.KI I) ⟶ P.OI I s ⊗ P.KI I :=
  lift ((Over.map b).map (fst _ _) ≫ OISbc β I s Finset.univ) ((Over.map b).map (snd _ _) ≫ KIbc β I)

lemma OIKbc_fst {X : Over B'} (p : X ⟶ P'.OI I s ⊗ P'.KI I) :
    ((Over.map b).map p ≫ OIKbc β) ≫ fst _ _ = (Over.map b).map (p ≫ fst _ _) ≫ OISbc β I s Finset.univ := by
  rw [Category.assoc, lift_fst, Functor.map_comp_assoc]

lemma OIKbc_snd {X : Over B'} (p : X ⟶ P'.OI I s ⊗ P'.KI I) :
    ((Over.map b).map p ≫ OIKbc β) ≫ snd _ _ = (Over.map b).map (p ≫ snd _ _) ≫ KIbc β I := by
  rw [Category.assoc, lift_snd, Functor.map_comp_assoc]

lemma OIKbc_act {X : Over B'} (p : X ⟶ P'.OI I s ⊗ P'.KI I) :
    ((Over.map b).map p ≫ OIKbc β) ≫ P.actMap I s Finset.univ =
      (Over.map b).map (p ≫ P'.actMap I s Finset.univ) ≫ OISbc β I s Finset.univ := by
  calc ((Over.map b).map p ≫ OIKbc β) ≫ P.actMap I s Finset.univ
      = lift ((Over.map b).map (p ≫ fst _ _) ≫ OISbc β I s Finset.univ)
          ((Over.map b).map (p ≫ snd _ _) ≫ KIbc β I) ≫ P.actMap I s Finset.univ := by
        rw [← OIKbc_fst, ← OIKbc_snd, lift_fst_snd_comp]
    _ = (Over.map b).map (lift (p ≫ fst _ _) (p ≫ snd _ _) ≫ P'.actMap I s Finset.univ) ≫
          OISbc β I s Finset.univ := (OISbc_act β I s Finset.univ (p ≫ fst _ _) (p ≫ snd _ _)).symm
    _ = _ := by rw [lift_fst_snd_comp]

/-- The arrow map of models over `b` represents
`β` on fixed-grading arrows. -/
theorem fixedMorEquiv_symm_bc (p : T' ⟶ P'.OI I s ⊗ P'.KI I) :
    (fixedMorEquiv P s ((Over.map b).obj T') I).symm ((Over.map b).map p ≫ OIKbc β) =
      FixedMor.bc β ((fixedMorEquiv P' s T' I).symm p) := by
  apply Subtype.ext
  have hsrc : ((fixedMorEquiv P s ((Over.map b).obj T') I).symm ((Over.map b).map p ≫ OIKbc β)).1.src =
      (((fixedMorEquiv P' s T' I).symm p).1.src).map n (bcW β s T'.hom) := by
    rw [fixedMorEquiv_symm_src, fixedMorEquiv_symm_src, OIKbc_fst, fixedObEquiv_symm_bc]; rfl
  have htgt : ((fixedMorEquiv P s ((Over.map b).obj T') I).symm ((Over.map b).map p ≫ OIKbc β)).1.tgt =
      (((fixedMorEquiv P' s T' I).symm p).1.tgt).map n (bcW β s T'.hom) := by
    rw [fixedMorEquiv_symm_tgt, fixedMorEquiv_symm_tgt, OIKbc_act, fixedObEquiv_symm_bc]
    rfl
  refine MayMor.ext' n hsrc htgt (MayHom.α_eq_of_single _ _ hsrc htgt fun u => ?_)
  show _ = (bcW β s T'.hom).map (((fixedMorEquiv P' s T' I).symm p).1.hom.α {u})
  rw [fixedMorEquiv_symm_lab, fixedMorEquiv_symm_lab, bcW_rkM, lift_msb, OIKbc_fst, OIKbc_snd, yOf_bc]
  congr 2
  have := KIbc_gc β (I := I) u
  simp only [gc] at this
  simp only [Category.assoc, this, Functor.map_comp]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
