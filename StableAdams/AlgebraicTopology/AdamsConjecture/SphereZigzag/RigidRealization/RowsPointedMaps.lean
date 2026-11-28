module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Presentable.IsDiscrete
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.ActionNerveLevels
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed May maps on the realized rows

For a block presentation over `ℂ`, a grading `I` and a pointed map `d`:

* `fdSO`, `fdQ`: the realized May object map `|F_d| : |O_I| → |O_{d_*I}|` (`Fd_simp`);
* `hdRow`, `hdRow_natural`, `hdNat`, **`hdQ`**: the realized label map `|H_d| : |O_I| × K_I(ℂ) → K_{d_*I}(ℂ)`.
  It realizes the degree-one row map to the constant simplicial space (`Hd_simp`,
  `StableAdams.SimplicialSpaceRealization.constHomeo`). `hdQ_mk` is its generator formula `([s, o, t], g) ↦ H_d(o, g)`;
* `levelPtHomeo_coord`: any internal coordinate functor on nerve points (generic);
* `rowFd`, `rowFdQ`, **`rowReal_rowFdQ`**: under `rowReal`, the pointed May map on degree-`r` rows is
  `(y, g) ↦ (|F_d| y, (|H_d|(y · P_k, g_k))_k)`, each label evaluated at its own successive realized source.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

theorem whisker_lift_pi {C : Type*} [Category C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
    {X Y : C} (a : X ⟶ Y) (G : C) :
    (a ▷ (∏ᶜ fun _ : Fin 1 => G)) ≫ lift (fst Y _) (snd Y _ ≫ Pi.π (fun _ : Fin 1 => G) 0) =
      lift (fst X _) (snd X _ ≫ Pi.π (fun _ : Fin 1 => G) 0) ≫ (a ▷ G) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc]
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerRight_snd_assoc]

theorem constHomeo_mk' (X : TopCat.{0}) (k : SimplexCategory) (z : X) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} k) :
    StableAdams.SimplicialSpaceRealization.constHomeo X (StableAdams.SimplicialSpaceRealization.mk (Z := (Functor.const SimplexCategoryᵒᵖ).obj X) k z t) = z := rfl

theorem ptFunctor_map_pt {Y Y' : Over SpecC} (f : Y ⟶ Y') (y : Pt Y.hom) :
    ptFunctor.map f y = (ptE Y').symm (ptE Y y ≫ f) := rfl

open MonObj in
/-- **Coordinate functors on nerve points** (generic): `(x, g) ↦ (x F, (L(x P_k, g_k))_k)`. -/
theorem levelPtHomeo_coord {X X' G G' : Over SpecC} [CategoryTheory.GrpObj G] [CategoryTheory.GrpObj G']
    {A : InternalRightAct X G} {A' : InternalRightAct X' G'} (Φ : InternalCoordFunctor A A') {r : ℕ}
    (x : Pt (nerveObj X G r).hom) :
    levelPtHomeo X' G' r (ptFunctor.map (Φ.nerveFun r) x) =
      ((ptE X').symm (ptE X (levelPtHomeo X G r x).1 ≫ Φ.F), fun k => (ptE G').symm
        (lift (lift (ptE X (levelPtHomeo X G r x).1) (prefixProd (fun j => ptE G ((levelPtHomeo X G r x).2 j))
          k.castSucc) ≫ A.act) (ptE G ((levelPtHomeo X G r x).2 k)) ≫ Φ.L)) := by
  have hm : ptE _ (ptFunctor.map (Φ.nerveFun r) x) = ptE _ x ≫ Φ.nerveFun r := rfl
  have hx := levelPtHomeo_apply X G r x
  have hy := levelPtHomeo_apply X' G' r (ptFunctor.map (Φ.nerveFun r) x)
  rw [hm, InternalCoordFunctor.nervePts_nerveFun] at hy
  rw [hy, hx]
  have h1 : ptE X ((ptE X).symm (nervePts _ (ptE _ x)).1) = (nervePts _ (ptE _ x)).1 := Equiv.apply_symm_apply _ _
  have h2 : (fun j => ptE G ((ptE G).symm ((nervePts _ (ptE _ x)).2 j))) = (nervePts _ (ptE _ x)).2 :=
    funext fun j => Equiv.apply_symm_apply _ _
  rw [h1]
  refine Prod.ext rfl (funext fun k => ?_)
  dsimp only
  rw [h2]
  rfl

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) {n m : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

variable (P) in
/-- The May object map `F_d` as a map of simplicial objects (`Fd_simp`). -/
def fdSO : OIsimp P I Finset.univ ⟶ OIsimp P (imgGrading I d) Finset.univ where
  app s := Fd P s I d
  naturality _ _ α := (Fd_simp d α).symm

/-- The realized May object map `|F_d| : |O_I| → |O_{d_* I}|`. -/
def fdQ : C(OIQ P I, OIQ P (imgGrading I d)) :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (fdSO P I d) ptFunctor)

variable (P) in
/-- The label map `H_d` read on degree-one rows. -/
abbrev hdRow (s : SimplexCategoryᵒᵖ) : (rowSimp P I 1).obj s ⟶ P.KI (imgGrading I d) :=
  lift (fst _ _) (snd _ _ ≫ Pi.π _ 0) ≫ Hd P s I d

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem hdRow_natural {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    (P.OISmap I Finset.univ α ▷ (∏ᶜ fun _ : Fin 1 => P.KI I)) ≫ hdRow P I d s' = hdRow P I d s := by
  have e := whisker_lift_pi (P.OISmap I Finset.univ α) (P.KI I)
  change _ ≫ lift _ _ ≫ Hd P s' I d = lift _ _ ≫ Hd P s I d
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hd P s' I d) e).trans
    ((Category.assoc _ _ _).trans (congrArg _ (Hd_simp d α))))

variable (P) in
/-- `H_d` as a map from the degree-one row to the constant simplicial space `K_{d_*I}(ℂ)`. -/
def hdNat : anSO (rowSimp P I 1) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ptFunctor.obj (P.KI (imgGrading I d))) where
  app s := ptFunctor.map (hdRow P I d s)
  naturality _ _ α := by
    change ptFunctor.map ((rowSimp P I 1).map α) ≫ ptFunctor.map (hdRow P I d _) = ptFunctor.map (hdRow P I d _) ≫ 𝟙 _
    rw [← ptFunctor.map_comp, Category.comp_id]
    congr 1
    exact hdRow_natural I d α

/-- **The realized label map** `|H_d| : |O_I| × K_I(ℂ) → K_{d_*I}(ℂ)`. -/
def hdQ (y : OIQ P I) (g : Pt (P.KI I).hom) : Pt (P.KI (imgGrading I d)).hom :=
  StableAdams.SimplicialSpaceRealization.constHomeo _ (StableAdams.SimplicialSpaceRealization.map (hdNat P I d)
    (WithGeneratedByTopology.equiv ((rowReal B I 1).symm (y, fun _ => g))))

theorem hdQ_mk (s : SimplexCategory) (o : Pt (P.OIS I (Opposite.op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s)
    (g : Pt (P.KI I).hom) :
    hdQ B I d (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) g =
      (ptE _).symm (lift (ptE _ o) (ptE _ g) ≫ Hd P (Opposite.op s) I d) := by
  set p := (levelPtHomeo ((P.OIsimp I Finset.univ).obj (Opposite.op s)) (P.KI I) 1).symm (o, fun _ => g) with hp
  have e1 : (rowReal B I 1).symm (WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t), fun _ => g) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I 1)) s p t) := by
    rw [Homeomorph.symm_apply_eq]
    refine ((rowReal_mk B I 1 s p t).trans ?_).symm
    rw [hp, Homeomorph.apply_symm_apply]
  have hpx := levelPtHomeo_apply _ _ 1 p
  rw [hp, Homeomorph.apply_symm_apply] at hpx
  have ho : ptE _ o = ptE _ p ≫ fst _ _ := by
    have := congrArg (fun z => ptE _ z.1) hpx
    dsimp only at this
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hg : ptE _ g = ptE _ p ≫ snd _ _ ≫ Pi.π _ 0 := by
    have := congrArg (fun z => ptE _ (z.2 0)) hpx
    dsimp only at this
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hdQ, e1, Equiv.apply_symm_apply]
  refine (congrArg (StableAdams.SimplicialSpaceRealization.constHomeo _) (StableAdams.SimplicialSpaceRealization.map_mk (hdNat P I d) s p t)).trans ?_
  refine (constHomeo_mk' _ s _ t).trans ?_
  refine (ptFunctor_map_pt (hdRow P I d (Opposite.op s)) p).trans ?_
  rw [ho, hg]
  congr 1
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hd P (Opposite.op s) I d)
    ((comp_lift _ _ _).trans (congrArg (lift _) (Category.assoc _ _ _).symm)))

variable (P) in
/-- The pointed May map `(F_d, H_d)` on degree-`r` rows (`fdSimpCoord`). -/
def rowFd (r : ℕ) : rowSimp P I r ⟶ rowSimp P (imgGrading I d) r where
  app s := (fdCoord P I d s).nerveFun r
  naturality _ _ α := by
    change (P.OISmap I Finset.univ α ▷ _) ≫ (fdCoord P I d _).nerveFun r =
      (fdCoord P I d _).nerveFun r ≫ (P.OISmap (imgGrading I d) Finset.univ α ▷ _)
    exact ((fdSimpCoord P I d).nerveFun_natural α r).symm

/-- Realized pointed May map on degree-`r` rows. -/
def rowFdQ (r : ℕ) : C(StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r)), StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P (imgGrading I d) r))) :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rowFd P I d r) ptFunctor)

variable (hG : GroupConds P) (hV : ∀ (f : {t : Fin (m + 1) // t ≠ 0} → ℕ) (T : HigherSubsets m),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

open MonObj in
include hV in
/-- **Pointed May maps on the realized rows**: under `rowReal`, the realized `(F_d, H_d)` row map is `|F_d|` on
the base point. Its `k`-th label is `|H_d|(y · P_k, g_k)`, evaluated at the successive realized source state
`y · P_k` (`fdCoord`; `actQ_mk`). -/
theorem rowReal_rowFdQ (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r))) :
    rowReal B (imgGrading I d) r (rowFdQ I d r z) =
      (fdQ I d (rowReal B I r z).1, fun k => hdQ B I d (actQ B hG (rowReal B I r z).1
        (kiPt I (prefixProd (rowReal B I r z).2 k.castSucc))) ((rowReal B I r z).2 k)) := by
  obtain ⟨s, p, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv z)
  have hz' : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t) := by rw [hz]; rfl
  subst hz'
  have e0 : rowFdQ I d r (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I r)) s p t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P (imgGrading I d) r)) s
        (ptFunctor.map ((rowFd P I d r).app (Opposite.op s)) p) t) := rfl
  have h := levelPtHomeo_coord (fdCoord P I d (Opposite.op s)) (r := r) p
  have h1 : (levelPtHomeo _ _ r (ptFunctor.map ((rowFd P I d r).app (Opposite.op s)) p)).1 =
      (ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ Fd P (Opposite.op s) I d) := congrArg Prod.fst h
  have h2 : (levelPtHomeo _ _ r (ptFunctor.map ((rowFd P I d r).app (Opposite.op s)) p)).2 = fun k => (ptE _).symm
      (lift (lift (ptE _ (levelPtHomeo _ _ r p).1) (prefixProd (fun j => ptE _ ((levelPtHomeo _ _ r p).2 j)) k.castSucc) ≫
        P.actMap I (Opposite.op s) Finset.univ) (ptE _ ((levelPtHomeo _ _ r p).2 k)) ≫ Hd P (Opposite.op s) I d) :=
    congrArg Prod.snd h
  rw [e0, rowReal_mk, rowReal_mk]
  refine Prod.ext ?_ (h2.trans (funext fun k => ?_))
  · exact congrArg (fun z => WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s z t)) h1
  · dsimp only
    set o := (levelPtHomeo _ _ r p).1 with ho
    set g := (levelPtHomeo _ _ r p).2 with hg
    have e1 := actQ_mk B hG hV s o (prefixProd g k.castSucc) t
    have e2 := hdQ_mk B I d s (actOI (Opposite.op s) o (prefixProd g k.castSucc)) t (g k)
    refine Eq.trans ?_ ((congrArg (fun y => hdQ B I d y (g k)) e1).trans e2).symm
    have e3 : ptE _ (actOI (Opposite.op s) o (prefixProd g k.castSucc)) =
        lift (ptE _ o) (prefixProd (fun j => ptE _ (g j)) k.castSucc) ≫ P.actMap I (Opposite.op s) Finset.univ :=
      (ptE_actOI (P := P) (I := I) o (prefixProd g k.castSucc)).trans
        (congrArg (fun a => lift (ptE _ o) a ≫ P.actMap I (Opposite.op s) Finset.univ) (ptE_prefixProd g k.castSucc))
    exact congrArg (fun z => (ptE _).symm (lift z (ptE _ (g k)) ≫ Hd P (Opposite.op s) I d)) e3.symm

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
