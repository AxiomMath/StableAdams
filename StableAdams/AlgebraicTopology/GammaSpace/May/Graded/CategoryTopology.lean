module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Category
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.ContinuousPermutative
public import StableAdams.Topology.Category.CGWH.MapsIntoCoproduct
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Topology of the graded May description

With the coordinate space `∐_I X^I ×_k G_I^+` (k-products, `U_v` units), the canonical object
coordinates of the forward May category of a graded topological permutative category are
continuous provided the value-unit inversion condition holds in the degrees `μ_I(T)` in question:
the higher coordinate `h_T = γ_T⁻¹` is the inverse of a continuously varying unit.
-/

open CategoryTheory TopologicalSpace Topology

namespace StableAdams.SectionedFibrationClassification

universe u

/-! ### Continuity of transported ordered tensors -/

section Generic

variable {P : ContPermCat.{u}} {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A}

/-- A family of coordinate data whose singletons, coordinate arrows and their inverses vary
continuously gives a continuous family of May objects. -/
theorem continuous_toObj_of_coords {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (c : T → MayCoord P.toPermCat A a₀) (hx : ∀ s, Continuous fun t => ((c t).1.1 s : P.Ob))
    (hm : ∀ S, Continuous fun t => (c t).mor S)
    (hi : ∀ S, Continuous fun t => ((inv ((c t).hom S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :
    Continuous fun t => (show MayTop P A a₀ from (c t).toObj) := by
  refine continuous_toMayTop _ (fun S => P.continuous_src.comp (hm S)) fun S T' h => ?_
  change Continuous fun t => P.comp ((c t).mor (S ⊔ T'))
    (P.comp ((Shuffle.wordFam (fun s => ((c t).1.1 s : P.Obj)) (cmpWord S T' h) (ordList (S ⊔ T')) :
        _ ⟶ _) : ArrowCat.Hom _ _ _).val
      (P.tensorMor ((inv ((c t).hom S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val
        ((inv ((c t).hom T') : _ ⟶ _) : ArrowCat.Hom _ _ _).val) _) _
  exact ContPermCat.continuous_comp_fam (hm _) (ContPermCat.continuous_comp_fam
    (ContPermCat.continuous_wordFam (fun t => (c t).1.1) hx _ _)
    (ContPermCat.continuous_tensorMor_fam (hi S) (hi T')) _) _

end Generic

namespace GradedTPC

variable (P : GradedTPC.{u}) (n : ℕ)

/-- The coordinate space `∐_I X^I ×_k G_I^+`. -/
abbrev GradedObTop : Type u :=
  Σ f : ({t : Fin (n + 1) // t ≠ 0} → ℕ), KProd (KPi fun t => P.X (f t)) (GPlus P.G (extGrade f))

/-- The canonical object coordinates as a map of spaces. -/
noncomputable def gradedObMap (a : MayTop P.toContPermCat (Fin (n + 1)) 0) : P.GradedObTop n :=
  P.gradedMayObjEquiv n a

variable {P n}

lemma continuous_toKProd {X Y T : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    [UCompactlyGeneratedSpace.{u} T] (g : T → KProd X Y)
    (h₁ : Continuous fun t => (show X × Y from g t).1) (h₂ : Continuous fun t => (show X × Y from g t).2) :
    Continuous g :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (X × Y) g).1 (h₁.prodMk h₂)

lemma continuous_sigma_fst' {ι : Type*} [TopologicalSpace ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] : Continuous (Sigma.fst : (Σ i, Y i) → ι) :=
  continuous_sigma_iff.2 fun _ => continuous_const

lemma sigma_fib_point (p : P.GradedObTop n) {I : {t : Fin (n + 1) // t ≠ 0} → ℕ} (h : p.1 = I)
    (t : {t : Fin (n + 1) // t ≠ 0}) :
    (⟨I t, (show ∀ t, P.X (I t) from (show _ × _ from Sigma.fib p h).1) t⟩ : Σ i, P.X i) =
      ⟨p.1 t, (show ∀ t, P.X (p.1 t) from (show _ × _ from p.2).1) t⟩ := by
  obtain ⟨f, x⟩ := p
  subst h
  rfl

lemma sigma_fib_higher (p : P.GradedObTop n) {I : {t : Fin (n + 1) // t ≠ 0} → ℕ} (h : p.1 = I)
    (T : HigherSubsets n) :
    (⟨gradeSum (extGrade I) T.1, ((show ∀ T : HigherSubsets n,
        UnitsV (P.G (gradeSum (extGrade I) T.1)) from (show _ × _ from Sigma.fib p h).2) T)⁻¹.val⟩ :
        Σ i, P.G i) =
      ⟨gradeSum (extGrade p.1) T.1, ((show ∀ T : HigherSubsets n,
        UnitsV (P.G (gradeSum (extGrade p.1) T.1)) from (show _ × _ from p.2).2) T)⁻¹.val⟩ := by
  obtain ⟨f, x⟩ := p
  subst h
  rfl

lemma sigma_cast_units {i j : ℕ} (e : i = j) (v : (P.G i)ˣ) :
    (⟨j, Units.val (Equiv.cast (congrArg (fun i => (P.G i)ˣ) e) v)⁻¹⟩ : Σ i, P.G i) =
      ⟨i, Units.val v⁻¹⟩ := by
  subst e; rfl

lemma sigma_labelAt (m : P.Mor) {k : ℕ} (e : P.morGrade m = k) :
    (⟨k, P.labelAt m e⟩ : Σ i, P.G i) = ⟨P.morGrade m, P.label m⟩ := by
  subst e; rfl

lemma sigma_invArrowsToEquiv (w : P.Ob)
    (m : {m : P.Mor // P.tgt m = w ∧ IsInvVal (P := P.toPermCat) m}) :
    (⟨P.grade w, Units.val (P.invArrowsToEquiv w m)⁻¹⟩ : Σ i, P.G i) = ⟨P.morGrade m.1, P.label m.1⟩ := by
  simp only [invArrowsToEquiv, invArrowsEquiv]
  exact sigma_labelAt _ _

lemma sigma_hcoord (a : MayObj P.toPermCat (Fin (n + 1)) 0) (T : HigherSubsets n) :
    (⟨gradeSum (extGrade (P.gradedMayObjEquiv n a).1) T.1,
        Units.val ((P.gradedMayObjEquiv n a).2.2 T)⁻¹⟩ : Σ i, P.G i) =
      ⟨P.morGrade ((gammaApp a T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
        P.label ((gammaApp a T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val⟩ := by
  refine (sigma_cast_units (P.grade_sectionObj ((restriction P.toPermCat (Fin (n + 1)) 0).obj a) T.1)
    _).trans (sigma_invArrowsToEquiv _ _)

/-- The label of an arrow as a point of `∐_i G_i` is continuous. -/
lemma continuous_sigmaLabel :
    Continuous fun m : P.Mor => (⟨P.morGrade m, P.label m⟩ : Σ i, P.G i) :=
  (Continuous.sigma_map (f₁ := id) fun _ => continuous_snd.comp continuous_kspace_val).comp
    P.morEquiv.continuous

/-- **Continuity of the canonical object coordinates under value-unit inversion.** -/
theorem continuous_gradedObMap
    (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
      ValueUnitInversion (P.G (gradeSum (extGrade f) T.1))) :
    Continuous (P.gradedObMap n) := by
  refine continuous_sigma_of_compHaus _ ?_ fun I K _ _ _ g hg h => ?_
  · exact continuous_pi fun t => continuous_sigma_fst'.comp
      (P.obEquiv.continuous.comp (continuous_ob (P := P.toContPermCat) (single t)))
  · refine continuous_toKProd _ ?_ ?_
    · refine continuous_toKPi _ fun t => ?_
      rw [Topology.IsEmbedding.sigmaMk.continuous_iff]
      refine (continuous_congr fun k => (sigma_fib_point _ (h k) t).symm).1 ?_
      exact (P.obEquiv.continuous.comp (continuous_ob (P := P.toContPermCat) (single t))).comp hg
    · refine continuous_toKPi _ fun T => ?_
      have hinv : Continuous fun k => ((show ∀ T : HigherSubsets n,
          UnitsV (P.G (gradeSum (extGrade I) T.1)) from
          (show _ × _ from Sigma.fib (P.gradedObMap n (g k)) (h k)).2) T)⁻¹ := by
        rw [continuous_unitsV_iff, Topology.IsEmbedding.sigmaMk.continuous_iff]
        refine (continuous_congr fun k => ((sigma_fib_higher _ (h k) T).trans
          (sigma_hcoord (g k) T)).symm).1 ?_
        exact continuous_sigmaLabel.comp
          ((continuous_gammaApp (P := P.toContPermCat) T.1).comp hg)
      exact ((hV I T).comp hinv).congr fun k => inv_inv _

/-! ### The inverse coordinate map -/

variable (P) {I : {t : Fin (n + 1) // t ≠ 0} → ℕ}

/-- The singleton objects with given coordinates. -/
def psiX (x : ∀ t, P.X (I t)) (t : {t : Fin (n + 1) // t ≠ 0}) : P.Ob := P.obEquiv.symm ⟨I t, x t⟩

variable {P}

lemma obEquiv_psiX (x : ∀ t, P.X (I t)) (t : {t : Fin (n + 1) // t ≠ 0}) :
    P.obEquiv (P.psiX x t) = ⟨I t, x t⟩ := P.obEquiv.apply_symm_apply _

lemma grade_psiJ (x : ∀ t, P.X (I t)) (T : RigidSubset (Fin (n + 1)) 0) :
    P.grade ((sectionObj (P := P.toPermCat) (P.psiX x)).ob T) = gradeSum (extGrade I) T :=
  (P.grade_sectionObj _ T).trans (congrArg (fun J => gradeSum (extGrade J) T)
    (funext fun t => congrArg Sigma.fst (obEquiv_psiX x t)))

variable (P)

/-- The ordered tensor `w_T(x)` read in the summand `X^{μ_I(T)}`. -/
noncomputable def psiW (x : ∀ t, P.X (I t)) (T : RigidSubset (Fin (n + 1)) 0) : P.X (gradeSum (extGrade I) T) :=
  Sigma.fib (P.obEquiv ((sectionObj (P := P.toPermCat) (P.psiX x)).ob T)) (grade_psiJ x T)

/-- The coordinate arrow `(w_T h_T, h_T⁻¹) : w_T h_T → w_T`. -/
noncomputable def psiMor (x : ∀ t, P.X (I t)) (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ)
    (T : HigherSubsets n) : P.Mor :=
  P.mkMor _ (P.act _ (P.psiW x T.1) (h T)) (↑(h T)⁻¹ : P.G _)

/-- Its inverse `(w_T, h_T) : w_T → w_T h_T`. -/
noncomputable def psiInv (x : ∀ t, P.X (I t)) (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ)
    (T : HigherSubsets n) : P.Mor :=
  P.mkMor _ (P.psiW x T.1) (h T : P.G _)

variable {P}

lemma obEquiv_psiJ (x : ∀ t, P.X (I t)) (T : RigidSubset (Fin (n + 1)) 0) :
    P.obEquiv ((sectionObj (P := P.toPermCat) (P.psiX x)).ob T) = ⟨_, P.psiW x T⟩ :=
  Sigma.eq_mk_fib _ _

lemma tgt_psiMor (x : ∀ t, P.X (I t)) (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ)
    (T : HigherSubsets n) :
    P.tgt (P.psiMor x h T) = (sectionObj (P := P.toPermCat) (P.psiX x)).ob T.1 := by
  refine P.obEquiv.injective ((P.obEquiv_tgt' _ (P.morEquiv_mkMor _ _ _)).trans ?_)
  rw [obEquiv_psiJ, ← P.act_mul, Units.mul_inv, P.act_one]

lemma isInvVal_psiMor (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (T : HigherSubsets n) :
    IsInvVal (P := P.toPermCat) (P.psiMor x h T) :=
  (P.isInvVal_iff_isUnit _ (P.morEquiv_mkMor _ _ _)).2 (Units.isUnit _)

variable (P)

/-- The coordinate data with singleton points `x` and higher coordinates `h`. -/
noncomputable def psiCoord (x : ∀ t, P.X (I t)) (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) :
    MayCoord P.toPermCat (Fin (n + 1)) 0 :=
  ⟨(P.psiX x, P.psiMor x h), fun T => ⟨tgt_psiMor x h T, isInvVal_psiMor x h T⟩⟩

/-- The May object with coordinates `(I, x, h)`. -/
noncomputable def psiObj (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) : MayObj P.toPermCat (Fin (n + 1)) 0 :=
  mayObjCoordEquiv.symm (P.psiCoord x h)

variable {P}

lemma gradedObCoord_ext {p q : P.GradedObCoord n}
    (h₁ : ∀ t, (⟨p.1 t, p.2.1 t⟩ : Σ i, P.X i) = ⟨q.1 t, q.2.1 t⟩)
    (h₂ : ∀ T : HigherSubsets n, (⟨gradeSum (extGrade p.1) T.1, p.2.2 T⟩ : Σ i, (P.G i)ˣ) =
      ⟨gradeSum (extGrade q.1) T.1, q.2.2 T⟩) : p = q := by
  obtain ⟨f, x, h⟩ := p
  obtain ⟨f', x', h'⟩ := q
  obtain rfl : f = f' := funext fun t => congrArg Sigma.fst (h₁ t)
  obtain rfl : x = x' := funext fun t => eq_of_heq (Sigma.mk.inj_iff.1 (h₁ t)).2
  obtain rfl : h = h' := funext fun T => eq_of_heq (Sigma.mk.inj_iff.1 (h₂ T)).2
  rfl

lemma sigma_units_of_inv {i j : ℕ} {v : (P.G i)ˣ} {w : (P.G j)ˣ}
    (h : (⟨i, Units.val v⁻¹⟩ : Σ i, P.G i) = ⟨j, Units.val w⁻¹⟩) :
    (⟨i, v⟩ : Σ i, (P.G i)ˣ) = ⟨j, w⟩ := by
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.1 h
  rw [inv_inj.1 (Units.ext (eq_of_heq hv))]

lemma sigma_cast_units' {i j : ℕ} (e : i = j) (v : (P.G i)ˣ) :
    (⟨j, Equiv.cast (congrArg (fun i => (P.G i)ˣ) e) v⟩ : Σ i, (P.G i)ˣ) = ⟨i, v⟩ := by
  subst e; rfl

lemma sigma_label_of_morEquiv (m : P.Mor) {i : ℕ} {z : P.X i} {g : P.G i}
    (hm : P.morEquiv m = ⟨i, show KSpace (P.X i × P.G i) from (z, g)⟩) :
    (⟨P.morGrade m, P.label m⟩ : Σ i, P.G i) = ⟨i, g⟩ := by
  unfold morGrade label; rw [hm]

/-- **`psiObj` inverts the canonical coordinates.** -/
theorem gradedMayObjEquiv_psiObj (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) :
    P.gradedMayObjEquiv n (P.psiObj x h) = ⟨I, (x, h)⟩ := by
  have hc : mayObjCoordEquiv (P.psiObj x h) = P.psiCoord x h := Equiv.apply_symm_apply _ _
  refine gradedObCoord_ext (fun t => ?_) (fun T => ?_)
  · change P.obEquiv ((P.psiObj x h).ob (single t)) = _
    rw [show (P.psiObj x h).ob (single t) = P.psiX x t from
      congrFun (congrArg (fun c => c.1.1) hc) t, obEquiv_psiX]
  · refine (sigma_cast_units' (P.grade_sectionObj _ T.1) _).trans (sigma_units_of_inv ?_)
    refine (sigma_invArrowsToEquiv _ _).trans ?_
    change (⟨P.morGrade ((gammaApp (P.psiObj x h) T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
      P.label ((gammaApp (P.psiObj x h) T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val⟩ : Σ i, P.G i) = _
    rw [show ((gammaApp (P.psiObj x h) T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val = P.psiMor x h T from
      congrFun (congrArg (fun c => c.1.2) hc) T]
    exact sigma_label_of_morEquiv _ (P.morEquiv_mkMor _ _ _)

/-! ### Continuity of the inverse coordinate map -/

lemma inv_hom_psiCoord_val (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (S : RigidSubset (Fin (n + 1)) 0)
    (hS : 2 ≤ S.deg) :
    ((inv ((P.psiCoord x h).hom S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = P.psiInv x h ⟨S, hS⟩ := by
  have hm : (P.psiCoord x h).mor S = P.psiMor x h ⟨S, hS⟩ := (P.psiCoord x h).mor_of_le hS
  have hsrc : P.src (P.psiMor x h ⟨S, hS⟩) = P.src ((P.psiCoord x h).mor S) := by rw [hm]
  let g : (sectionObj (P := P.toPermCat) (P.psiX x)).ob S ⟶ (P.src ((P.psiCoord x h).mor S) : P.Obj) :=
    ⟨P.psiInv x h ⟨S, hS⟩, by
      refine P.obEquiv.injective ((P.obEquiv_src' _ (P.morEquiv_mkMor _ _ _)).trans ?_)
      exact (obEquiv_psiJ x S).symm, by
      rw [← hsrc]
      exact P.obEquiv.injective ((P.obEquiv_tgt' _ (P.morEquiv_mkMor _ _ _)).trans
        (P.obEquiv_src' _ (P.morEquiv_mkMor _ _ _)).symm)⟩
  have : inv ((P.psiCoord x h).hom S) = g := by
    refine IsIso.inv_eq_of_hom_inv_id (ArrowCat.hom_ext ?_)
    change P.comp ((P.psiCoord x h).mor S) (P.psiInv x h ⟨S, hS⟩) _ = P.ident _
    refine P.morEquiv.injective ((congrArg P.morEquiv (ArrowCat.comp_congr P.toArrowCat hm rfl _)).trans ?_)
    rw [P.morEquiv_comp' (P.psiMor x h ⟨S, hS⟩) (P.psiInv x h ⟨S, hS⟩) _ (P.morEquiv_mkMor _ _ _)
      (P.morEquiv_mkMor _ _ _), Units.inv_mul, ← hsrc,
      P.morEquiv_ident' _ (P.obEquiv_src' (P.psiMor x h ⟨S, hS⟩) (P.morEquiv_mkMor _ _ _))]
  rw [this]

lemma inv_hom_psiCoord_val_of_lt (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (S : RigidSubset (Fin (n + 1)) 0)
    (hS : ¬ 2 ≤ S.deg) :
    ((inv ((P.psiCoord x h).hom S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.ident ((sectionObj (P := P.toPermCat) (P.psiX x)).ob S) := by
  have hm := (P.psiCoord x h).mor_of_lt hS
  have hsrc : P.src ((P.psiCoord x h).mor S) = (sectionObj (P := P.toPermCat) (P.psiX x)).ob S := by
    rw [hm, P.src_ident]; rfl
  have : inv ((P.psiCoord x h).hom S) = eqToHom hsrc.symm := by
    refine IsIso.inv_eq_of_hom_inv_id (ArrowCat.hom_ext ?_)
    change P.comp ((P.psiCoord x h).mor S) _ _ = P.ident _
    refine (ArrowCat.comp_congr P.toArrowCat hm (ArrowCat.eqToHom_val _) _).trans ?_
    refine (ArrowCat.comp_ident' P.toArrowCat _ _ _).trans ?_
    rw [hm, P.src_ident]
  rw [this, ArrowCat.eqToHom_val]

variable (I) in
lemma continuous_psiX (t : {t : Fin (n + 1) // t ≠ 0}) :
    Continuous fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
      P.psiX (show ∀ t, P.X (I t) from (show _ × _ from y).1) t :=
  P.obEquiv.symm.continuous.comp (continuous_sigmaMk.comp
    ((continuous_kpi_apply t).comp continuous_kprod_fst))

variable (I) in
lemma continuous_psiW (T : RigidSubset (Fin (n + 1)) 0) :
    Continuous fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
      P.psiW (show ∀ t, P.X (I t) from (show _ × _ from y).1) T := by
  refine (continuous_fib_iff (fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
    P.obEquiv ((sectionObj (P := P.toPermCat) (P.psiX (show ∀ t, P.X (I t) from
      (show _ × _ from y).1))).ob T)) fun y => grade_psiJ _ T).2 ?_
  exact P.obEquiv.continuous.comp (ContPermCat.continuous_tensorFam (P := P.toContPermCat) _
    (continuous_psiX I) _)

variable (I) in
lemma continuous_hU (T : HigherSubsets n) :
    Continuous fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
      (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) from
        (show _ × _ from y).2) T :=
  (continuous_kpi_apply (M := fun T : HigherSubsets n => UnitsV (P.G (gradeSum (extGrade I) T.1))) T).comp
    continuous_kprod_snd

variable (I) in
lemma continuous_h (T : HigherSubsets n) :
    Continuous fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
      ((show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) from
        (show _ × _ from y).2) T).val :=
  continuous_val_unitsV.comp (continuous_hU I T)

lemma continuous_mkMor_fam {Y : Type u} [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y] (j : ℕ)
    {z : Y → P.X j} {g : Y → P.G j} (hz : Continuous z) (hg : Continuous g) :
    Continuous fun y => P.mkMor j (z y) (g y) :=
  P.morEquiv.symm.continuous.comp (continuous_sigmaMk.comp
    ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Y (P.X j × P.G j) _).1 (hz.prodMk hg)))

lemma continuous_act_fam {Y : Type u} [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y] (j : ℕ)
    {z : Y → P.X j} {g : Y → P.G j} (hz : Continuous z) (hg : Continuous g) :
    Continuous fun y => P.act j (z y) (g y) :=
  (P.continuous_act j).comp ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Y (P.X j × P.G j) _).1
    (hz.prodMk hg))

lemma continuous_coordMor (hV : ∀ T : HigherSubsets n, ValueUnitInversion (P.G (gradeSum (extGrade I) T.1)))
    (S : RigidSubset (Fin (n + 1)) 0) :
    Continuous fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
      (P.psiCoord (show ∀ t, P.X (I t) from (show _ × _ from y).1)
        (show ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ from (show _ × _ from y).2)).mor S := by
  by_cases hS : 2 ≤ S.deg
  · refine (continuous_congr fun y => ((P.psiCoord _ _).mor_of_le hS).symm).1 ?_
    have hinv : Continuous fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
        ((show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) from
          (show _ × _ from y).2) ⟨S, hS⟩)⁻¹.val :=
      continuous_val_unitsV.comp ((hV ⟨S, hS⟩).comp (continuous_hU I ⟨S, hS⟩))
    exact continuous_mkMor_fam _ (continuous_act_fam _ (continuous_psiW I S) (continuous_h I _)) hinv
  · refine (continuous_congr fun y => ((P.psiCoord _ _).mor_of_lt hS).symm).1 ?_
    exact ContPermCat.continuous_ident_fam (P := P.toContPermCat)
      (ContPermCat.continuous_tensorFam (P := P.toContPermCat) _ (continuous_psiX I) _)

lemma continuous_coordInv (S : RigidSubset (Fin (n + 1)) 0) :
    Continuous fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
      ((inv ((P.psiCoord (show ∀ t, P.X (I t) from (show _ × _ from y).1)
        (show ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ from
          (show _ × _ from y).2)).hom S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  by_cases hS : 2 ≤ S.deg
  · refine (continuous_congr fun y => (inv_hom_psiCoord_val _ _ S hS).symm).1 ?_
    exact continuous_mkMor_fam _ (continuous_psiW I S) (continuous_h I _)
  · refine (continuous_congr fun y => (inv_hom_psiCoord_val_of_lt _ _ S hS).symm).1 ?_
    exact ContPermCat.continuous_ident_fam (P := P.toContPermCat)
      (ContPermCat.continuous_tensorFam (P := P.toContPermCat) _ (continuous_psiX I) _)

/-- **The inverse coordinate map is continuous on each rank piece** under value-unit inversion in
the degrees `μ_I(T)`. -/
theorem continuous_psiObj (hV : ∀ T : HigherSubsets n, ValueUnitInversion (P.G (gradeSum (extGrade I) T.1))) :
    Continuous fun y : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) =>
      (show MayTop P.toContPermCat (Fin (n + 1)) 0 from
        P.psiObj (show ∀ t, P.X (I t) from (show _ × _ from y).1)
          (show ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ from (show _ × _ from y).2)) :=
  continuous_toObj_of_coords (P := P.toContPermCat) (fun _ => P.psiCoord _ _) (continuous_psiX I)
    (continuous_coordMor hV) continuous_coordInv

/-! ### The object homeomorphism -/

lemma gradedMayObjEquiv_symm (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) :
    (P.gradedMayObjEquiv n).symm ⟨I, (x, h)⟩ = P.psiObj x h :=
  (Equiv.symm_apply_eq _).2 (gradedMayObjEquiv_psiObj x h).symm

variable (P n) in
/-- **The canonical object coordinates are a homeomorphism** `Ob 𝒜(𝐧) ≃ₜ ∐_I X^I ×_k G_I^+`
provided the value-unit inversion condition holds in the degrees `μ_I(T)`. -/
noncomputable def gradedObHomeomorph
    (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
      ValueUnitInversion (P.G (gradeSum (extGrade f) T.1))) :
    MayTop P.toContPermCat (Fin (n + 1)) 0 ≃ₜ P.GradedObTop n where
  toEquiv := P.gradedMayObjEquiv n
  continuous_toFun := continuous_gradedObMap hV
  continuous_invFun := continuous_sigma_iff.2 fun I =>
    (continuous_psiObj (hV I)).congr fun _ => (gradedMayObjEquiv_symm _ _).symm

variable (P n) in
/-- The rank of a May object. -/
def rank (a : MayTop P.toContPermCat (Fin (n + 1)) 0) : {t : Fin (n + 1) // t ≠ 0} → ℕ :=
  fun t => P.grade ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (single t))

lemma continuous_rank : Continuous (P.rank n) :=
  continuous_pi fun t => continuous_sigma_fst'.comp
    (P.obEquiv.continuous.comp (continuous_ob (P := P.toContPermCat) (single t)))

/-! ### Continuity of the arrow coordinates -/

variable (P n) in
/-- The coordinate space `∐_I X_I ×_k G_I` of total arrows. -/
abbrev GradedMorTop : Type u :=
  Σ f : ({t : Fin (n + 1) // t ≠ 0} → ℕ),
    KProd (KProd (KPi fun t => P.X (f t)) (GPlus P.G (extGrade f)))
      (KProd (KPi fun t => P.G (f t)) (GPlus P.G (extGrade f)))

variable (P n) in
/-- The canonical arrow coordinates as a map of spaces. -/
noncomputable def gradedMorMap (f : MayArrTop P.toContPermCat (Fin (n + 1)) 0) : P.GradedMorTop n :=
  P.gradedMayMorEquiv n f

lemma continuous_mul_unitsV_fam {M : Type u} [Monoid M] [TopologicalSpace M]
    (hM : KContinuous₂ (fun a b : M => a * b)) {Y : Type u} [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] {v w : Y → UnitsV M} (hv : Continuous v) (hw : Continuous w) :
    Continuous fun y => v y * w y :=
  (kContinuous_mul_unitsV M hM).comp
    ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Y (UnitsV M × UnitsV M) _).1 (hv.prodMk hw))

lemma sigma_fib_higherU (p : P.GradedObTop n) {I : {t : Fin (n + 1) // t ≠ 0} → ℕ} (h : p.1 = I)
    (T : HigherSubsets n) :
    (⟨gradeSum (extGrade I) T.1, (show ∀ T : HigherSubsets n,
        UnitsV (P.G (gradeSum (extGrade I) T.1)) from (show _ × _ from Sigma.fib p h).2) T⟩ :
        Σ i, (P.G i)ˣ) =
      ⟨gradeSum (extGrade p.1) T.1, (show ∀ T : HigherSubsets n,
        UnitsV (P.G (gradeSum (extGrade p.1) T.1)) from (show _ × _ from p.2).2) T⟩ := by
  obtain ⟨f, x⟩ := p
  subst h
  rfl

lemma morMap_fib_obj (p : P.GradedMorTop n) {I : {t : Fin (n + 1) // t ≠ 0} → ℕ} (h : p.1 = I) :
    (show _ × _ from Sigma.fib p h).1 = Sigma.fib (⟨p.1, (show _ × _ from p.2).1⟩ : P.GradedObTop n) h := by
  obtain ⟨f, x⟩ := p
  subst h
  rfl

lemma morMap_fib_label (p : P.GradedMorTop n) {I : {t : Fin (n + 1) // t ≠ 0} → ℕ} (h : p.1 = I)
    (t : {t : Fin (n + 1) // t ≠ 0}) :
    (⟨I t, (show ∀ t, P.G (I t) from (show _ × _ from (show _ × _ from Sigma.fib p h).2).1) t⟩ :
        Σ i, P.G i) =
      ⟨p.1 t, (show ∀ t, P.G (p.1 t) from (show _ × _ from (show _ × _ from p.2).2).1) t⟩ := by
  obtain ⟨f, x⟩ := p
  subst h
  rfl

lemma morMap_fib_incr (p : P.GradedMorTop n) {I : {t : Fin (n + 1) // t ≠ 0} → ℕ} (h : p.1 = I)
    (T : HigherSubsets n) :
    (⟨gradeSum (extGrade I) T.1, (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) from
        (show _ × _ from (show _ × _ from Sigma.fib p h).2).2) T⟩ : Σ i, (P.G i)ˣ) =
      ⟨gradeSum (extGrade p.1) T.1, (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade p.1) T.1)) from
        (show _ × _ from (show _ × _ from p.2).2).2) T⟩ := by
  obtain ⟨f, x⟩ := p
  subst h
  rfl

lemma units_sigma_algebra {j i i' : ℕ} {u u' w : (P.G j)ˣ} {v : (P.G i)ˣ} {v' : (P.G i')ˣ}
    (e : i' = i) (h₁ : (⟨j, u⟩ : Σ i, (P.G i)ˣ) = ⟨i, v⟩) (h₂ : (⟨j, u'⟩ : Σ i, (P.G i)ˣ) = ⟨i', v'⟩)
    (h₃ : (⟨j, w⟩ : Σ i, (P.G i)ˣ) = ⟨i, v⁻¹ * P.ucast e v'⟩) : w = u⁻¹ * u' := by
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.1 h₁
  obtain rfl := eq_of_heq hv
  obtain ⟨rfl, hv'⟩ := Sigma.mk.inj_iff.1 h₂
  obtain rfl := eq_of_heq hv'
  obtain ⟨-, hw⟩ := Sigma.mk.inj_iff.1 h₃
  exact eq_of_heq hw

lemma rank_tgt (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    (P.gradedMayObjEquiv n f.tgt).1 = (P.gradedMayObjEquiv n f.src).1 :=
  funext fun t => grade_tgt_single (P := P) ⟨f, rfl⟩ t

/-- **Continuity of the canonical arrow coordinates under value-unit inversion.** -/
theorem continuous_gradedMorMap
    (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
      ValueUnitInversion (P.G (gradeSum (extGrade f) T.1))) :
    Continuous (P.gradedMorMap n) := by
  have hob := continuous_gradedObMap (P := P) (n := n) hV
  refine continuous_sigma_of_compHaus _ (continuous_rank.comp continuous_arrSrc)
    fun I K _ _ _ g hg h => ?_
  have hs : Continuous fun k => P.gradedObMap n (show MayArr P.toPermCat _ _ from g k).src :=
    hob.comp (continuous_arrSrc.comp hg)
  have ht : Continuous fun k => P.gradedObMap n (show MayArr P.toPermCat _ _ from g k).tgt :=
    hob.comp (continuous_arrTgt.comp hg)
  have hsI : ∀ k, (P.gradedObMap n (show MayArr P.toPermCat _ _ from g k).src).1 = I := h
  have h' : ∀ k, (P.gradedObMap n (show MayArr P.toPermCat _ _ from g k).tgt).1 = I := fun k =>
    (rank_tgt _).trans (h k)
  have hfs := (continuous_fib_iff (fun k => P.gradedObMap n (show MayArr P.toPermCat _ _ from g k).src)
    hsI).2 hs
  have hft := (continuous_fib_iff (fun k => P.gradedObMap n (show MayArr P.toPermCat _ _ from g k).tgt)
    h').2 ht
  refine continuous_toKProd _ ?_ (continuous_toKProd _ ?_ ?_)
  · exact (continuous_congr fun k => (morMap_fib_obj _ (h k)).symm).1 hfs
  · refine continuous_toKPi _ fun t => ?_
    rw [Topology.IsEmbedding.sigmaMk.continuous_iff]
    refine (continuous_congr fun k => ((morMap_fib_label _ (h k) t).trans
      (sigma_labelAt _ _)).symm).1 ?_
    exact continuous_sigmaLabel.comp ((continuous_cv (single t)).comp hg)
  · refine continuous_toKPi _ fun T => ?_
    have c₁ : Continuous fun k => (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) from
        (show _ × _ from Sigma.fib (P.gradedObMap n (show MayArr P.toPermCat _ _ from g k).src) (hsI k)).2) T :=
      (continuous_kpi_apply (M := fun T : HigherSubsets n => UnitsV (P.G (gradeSum (extGrade I) T.1))) T).comp
        (continuous_kprod_snd.comp hfs)
    have c₂ : Continuous fun k => (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) from
        (show _ × _ from Sigma.fib (P.gradedObMap n (show MayArr P.toPermCat _ _ from g k).tgt) (h' k)).2) T :=
      (continuous_kpi_apply (M := fun T : HigherSubsets n => UnitsV (P.G (gradeSum (extGrade I) T.1))) T).comp
        (continuous_kprod_snd.comp hft)
    refine (continuous_mul_unitsV_fam (P.continuous_mul _) ((hV I T).comp c₁) c₂).congr fun k => ?_
    symm
    exact units_sigma_algebra (P := P) (ρ_tgt (P := P) ⟨g k, rfl⟩ T.1)
      ((sigma_fib_higherU _ (hsI k) T).trans
        (sigma_cast_units' (P.ρ_eq n (show MayArr P.toPermCat _ _ from g k).src T.1) _))
      ((sigma_fib_higherU _ (h' k) T).trans
        (sigma_cast_units' (P.ρ_eq n (show MayArr P.toPermCat _ _ from g k).tgt T.1) _))
      ((morMap_fib_incr _ (h k) T).trans
        (sigma_cast_units' (P.ρ_eq n (show MayArr P.toPermCat _ _ from g k).src T.1) _))

/-! ### The inverse arrow coordinates -/

/-- `γ` of a coordinate object is its coordinate arrow, on every part. -/
lemma gammaApp_toObj_val (c : MayCoord P.toPermCat (Fin (n + 1)) 0) (S : RigidSubset (Fin (n + 1)) 0) :
    ((gammaApp c.toObj S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = c.mor S := by
  by_cases hS : 2 ≤ S.deg
  · rw [c.mor_of_le hS]
    exact congrFun (congrArg (fun d => d.1.2) (mayObjCoordEquiv.apply_symm_apply c)) ⟨S, hS⟩
  · rw [gammaApp_val_of_deg_le_one _ _ (by omega), c.mor_of_lt hS]
    change P.ident (P.src (c.mor S)) = _
    rw [c.mor_of_lt hS, P.src_ident]

lemma inv_val_congr {X Y Y' : P.Obj} (f : X ⟶ Y) (f' : X ⟶ Y') [hf : IsIso f] [hf' : IsIso f'] (hY : Y = Y')
    (h : ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val = ((f' : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :
    ((inv f : _ ⟶ _) : ArrowCat.Hom _ _ _).val = ((inv f' : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  subst hY
  obtain rfl : f = f' := ArrowCat.hom_ext h
  rfl

/-- Components of a May arrow in terms of `γ` and its singleton components. -/
lemma app_val_eq_gamma {a b : MayObj P.toPermCat (Fin (n + 1)) 0} (α : a ⟶ b)
    (S : RigidSubset (Fin (n + 1)) 0) :
    (((α : MayObj.Hom a b).app S : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      ((gammaApp a S ≫ Shuffle.mapFam (fun t => (α : MayObj.Hom a b).app (single t)) (ordList S) ≫
        @inv _ _ _ _ (gammaApp b S) (isIso_gammaApp b S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have := isIso_gammaApp b S
  have hn := congrArg (fun φ => (φ : MayObj.Hom _ _).app S) ((gamma P.toPermCat (Fin (n + 1)) 0).naturality α)
  have : (α : MayObj.Hom a b).app S ≫ gammaApp b S =
      gammaApp a S ≫ Shuffle.mapFam (fun t => (α : MayObj.Hom a b).app (single t)) (ordList S) := hn
  exact congrArg (fun φ => ((φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (((IsIso.eq_comp_inv _).2 this).trans (Category.assoc _ _ _))

lemma continuous_mapVal_fam {Y : Type u} [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y]
    {ι : Type*} {y z : Y → ι → P.Obj} (φ : ∀ w k, y w k ⟶ z w k)
    (hφ : ∀ k, Continuous fun w => ((φ w k : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :
    ∀ l : List ι, Continuous fun w => mapVal (φ w) l
  | [] => (continuous_const : Continuous fun _ : Y => P.ident P.unit)
  | k :: l => ContPermCat.continuous_tensorMor_fam (P := P.toContPermCat) (hφ k)
      (continuous_mapVal_fam φ hφ l)

variable {I : {t : Fin (n + 1) // t ≠ 0} → ℕ}

lemma psiObj_ob_single (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (t : {t : Fin (n + 1) // t ≠ 0}) :
    (P.psiObj x h).ob (single t) = P.psiX x t :=
  congrFun (congrArg (fun c => c.1.1) (mayObjCoordEquiv.apply_symm_apply (P.psiCoord x h))) t

variable (P) in
/-- The singleton arrows `(x_t, g_t) : x_t → x_t g_t`. -/
noncomputable def psiSingle (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (g : ∀ t, P.G (I t))
    (k : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) :
    (restriction P.toPermCat (Fin (n + 1)) 0).obj (P.psiObj x h) ⟶
      (restriction P.toPermCat (Fin (n + 1)) 0).obj
        (P.psiObj (fun t => P.act (I t) (x t) (g t)) (fun T => h T * k T)) := fun t =>
  ⟨P.mkMor (I t) (x t) (g t), P.obEquiv.injective (by
      rw [P.obEquiv_src' _ (P.morEquiv_mkMor _ _ _)]
      change _ = P.obEquiv ((P.psiObj x h).ob (single t))
      rw [psiObj_ob_single, obEquiv_psiX]), P.obEquiv.injective (by
      rw [P.obEquiv_tgt' _ (P.morEquiv_mkMor _ _ _)]
      change _ = P.obEquiv ((P.psiObj _ _).ob (single t))
      rw [psiObj_ob_single, obEquiv_psiX])⟩

variable (P) in
/-- The total arrow with coordinates `(I, x, h, g, k)`. -/
noncomputable def psiArr (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (g : ∀ t, P.G (I t))
    (k : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) : MayArr P.toPermCat (Fin (n + 1)) 0 :=
  ⟨P.psiObj x h, P.psiObj (fun t => P.act (I t) (x t) (g t)) (fun T => h T * k T),
    (mayEquivalence P.toPermCat (Fin (n + 1)) 0).fullyFaithfulFunctor.preimage (P.psiSingle x h g k)⟩

lemma psiArr_cv_single (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (g : ∀ t, P.G (I t))
    (k : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (t : {t : Fin (n + 1) // t ≠ 0}) :
    (P.psiArr x h g k).cv (single t) = P.mkMor (I t) (x t) (g t) :=
  congrArg (fun φ => ((φ t : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    ((mayEquivalence P.toPermCat (Fin (n + 1)) 0).fullyFaithfulFunctor.map_preimage (P.psiSingle x h g k))

lemma gradedMorCoord_ext {p q : P.GradedMorCoord n}
    (h₁ : ∀ t, (⟨p.1 t, p.2.1.1 t⟩ : Σ i, P.X i) = ⟨q.1 t, q.2.1.1 t⟩)
    (h₂ : ∀ T : HigherSubsets n, (⟨gradeSum (extGrade p.1) T.1, p.2.1.2 T⟩ : Σ i, (P.G i)ˣ) =
      ⟨gradeSum (extGrade q.1) T.1, q.2.1.2 T⟩)
    (h₃ : ∀ t, (⟨p.1 t, p.2.2.1 t⟩ : Σ i, P.G i) = ⟨q.1 t, q.2.2.1 t⟩)
    (h₄ : ∀ T : HigherSubsets n, (⟨gradeSum (extGrade p.1) T.1, p.2.2.2 T⟩ : Σ i, (P.G i)ˣ) =
      ⟨gradeSum (extGrade q.1) T.1, q.2.2.2 T⟩) : p = q := by
  obtain ⟨f, ⟨x, h⟩, ⟨g, k⟩⟩ := p
  obtain ⟨f', ⟨x', h'⟩, ⟨g', k'⟩⟩ := q
  obtain rfl : f = f' := funext fun t => congrArg Sigma.fst (h₁ t)
  obtain rfl : x = x' := funext fun t => eq_of_heq (Sigma.mk.inj_iff.1 (h₁ t)).2
  obtain rfl : h = h' := funext fun T => eq_of_heq (Sigma.mk.inj_iff.1 (h₂ T)).2
  obtain rfl : g = g' := funext fun t => eq_of_heq (Sigma.mk.inj_iff.1 (h₃ t)).2
  obtain rfl : k = k' := funext fun T => eq_of_heq (Sigma.mk.inj_iff.1 (h₄ T)).2
  rfl

lemma units_sigma_algebra' {j i i' : ℕ} {u u' : (P.G j)ˣ} {v : (P.G i)ˣ} {v' : (P.G i')ˣ}
    (e : i' = i) (h₁ : (⟨j, u⟩ : Σ i, (P.G i)ˣ) = ⟨i, v⟩) (h₂ : (⟨j, u'⟩ : Σ i, (P.G i)ˣ) = ⟨i', v'⟩) :
    (⟨i, v⁻¹ * P.ucast e v'⟩ : Σ i, (P.G i)ˣ) = ⟨j, u⁻¹ * u'⟩ := by
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.1 h₁
  obtain rfl := eq_of_heq hv
  obtain ⟨rfl, hv'⟩ := Sigma.mk.inj_iff.1 h₂
  obtain rfl := eq_of_heq hv'
  rfl

lemma sigma_higher_of_eq {a : MayObj P.toPermCat (Fin (n + 1)) 0} {x : ∀ t, P.X (I t)}
    {h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ}
    (ha : P.gradedMayObjEquiv n a = ⟨I, (x, h)⟩) (T : HigherSubsets n) :
    (⟨gradeSum (extGrade I) T.1, h T⟩ : Σ i, (P.G i)ˣ) = ⟨P.ρ a T.1, P.hcoord a T⟩ := by
  refine Eq.trans ?_ (sigma_cast_units' (P.ρ_eq n a T.1) _)
  change _ = (⟨gradeSum (extGrade (P.gradedMayObjEquiv n a).1) T.1, (P.gradedMayObjEquiv n a).2.2 T⟩ :
    Σ i, (P.G i)ˣ)
  rw [ha]

/-- **`psiArr` has the prescribed coordinates.** -/
theorem gradedMayMorEquiv_psiArr (x : ∀ t, P.X (I t))
    (h : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) (g : ∀ t, P.G (I t))
    (k : ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ) :
    P.gradedMayMorEquiv n (P.psiArr x h g k) = ⟨I, ((x, h), (g, k))⟩ := by
  have ha := gradedMayObjEquiv_psiObj (P := P) x h
  have hb := gradedMayObjEquiv_psiObj (P := P) (fun t => P.act (I t) (x t) (g t)) (fun T => h T * k T)
  refine gradedMorCoord_ext (fun t => ?_) (fun T => ?_) (fun t => ?_) (fun T => ?_)
  · change (⟨(P.gradedMayObjEquiv n (P.psiObj x h)).1 t, (P.gradedMayObjEquiv n (P.psiObj x h)).2.1 t⟩ :
      Σ i, P.X i) = _
    rw [ha]
  · change (⟨gradeSum (extGrade (P.gradedMayObjEquiv n (P.psiObj x h)).1) T.1,
      (P.gradedMayObjEquiv n (P.psiObj x h)).2.2 T⟩ : Σ i, (P.G i)ˣ) = _
    rw [ha]
  · refine (sigma_labelAt _ _).trans ?_
    change (⟨P.morGrade ((P.psiArr x h g k).cv (single t)), P.label ((P.psiArr x h g k).cv (single t))⟩ :
      Σ i, P.G i) = ⟨I t, g t⟩
    rw [psiArr_cv_single]
    exact sigma_label_of_morEquiv _ (P.morEquiv_mkMor _ _ _)
  · refine (sigma_cast_units' (P.ρ_eq n (P.psiObj x h) T.1) _).trans ?_
    change (⟨P.ρ (P.psiObj x h) T.1, (P.hcoord (P.psiObj x h) T)⁻¹ *
      P.ucast (ρ_tgt (P := P) (a := P.psiObj x h) ⟨P.psiArr x h g k, rfl⟩ T.1)
        (P.hcoord (P.psiObj (fun t => P.act (I t) (x t) (g t)) (fun T => h T * k T)) T)⟩ :
        Σ i, (P.G i)ˣ) = ⟨gradeSum (extGrade I) T.1, k T⟩
    refine (units_sigma_algebra' (P := P)
      (i' := P.ρ (P.psiObj (fun t => P.act (I t) (x t) (g t)) (fun T => h T * k T)) T.1)
      (ρ_tgt (P := P) (a := P.psiObj x h) ⟨P.psiArr x h g k, rfl⟩ T.1)
      (sigma_higher_of_eq ha T) (sigma_higher_of_eq hb T)).trans ?_
    rw [inv_mul_cancel_left]

/-! ### Continuity of the inverse arrow coordinates -/

variable (I) in
/-- The arrow-coordinate piece `X_I ×_k G_I`. -/
abbrev MorPiece : Type u :=
  KProd (KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)))
    (KProd (KPi fun t => P.G (I t)) (GPlus P.G (extGrade I)))

variable (I) in
/-- Source coordinates of an arrow-coordinate point. -/
def srcC (y : P.MorPiece I) : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) :=
  (show _ × _ from y).1

variable (I) in
/-- Target coordinates `(x g, h k)` of an arrow-coordinate point. -/
def tgtC (y : P.MorPiece I) : KProd (KPi fun t => P.X (I t)) (GPlus P.G (extGrade I)) :=
  (show KPi fun t => P.X (I t) from fun t => P.act (I t)
      ((show ∀ t, P.X (I t) from (show _ × _ from (show _ × _ from y).1).1) t)
      ((show ∀ t, P.G (I t) from (show _ × _ from (show _ × _ from y).2).1) t),
    show GPlus P.G (extGrade I) from fun T =>
      (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) from
        (show _ × _ from (show _ × _ from y).1).2) T *
      (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade I) T.1)) from
        (show _ × _ from (show _ × _ from y).2).2) T)

variable (I) in
lemma continuous_srcC : Continuous (P.srcC I) := continuous_kprod_fst

variable (I) in
lemma continuous_tgtC : Continuous (P.tgtC I) := by
  refine continuous_toKProd _ (continuous_toKPi _ fun t => ?_) (continuous_toKPi _ fun T => ?_)
  · exact continuous_act_fam _ ((continuous_kpi_apply t).comp (continuous_kprod_fst.comp continuous_kprod_fst))
      ((continuous_kpi_apply t).comp (continuous_kprod_fst.comp continuous_kprod_snd))
  · exact continuous_mul_unitsV_fam (P.continuous_mul _)
      ((continuous_kpi_apply (M := fun T : HigherSubsets n => UnitsV (P.G (gradeSum (extGrade I) T.1))) T).comp
        (continuous_kprod_snd.comp continuous_kprod_fst))
      ((continuous_kpi_apply (M := fun T : HigherSubsets n => UnitsV (P.G (gradeSum (extGrade I) T.1))) T).comp
        (continuous_kprod_snd.comp continuous_kprod_snd))

variable (P I) in
/-- The total arrow with coordinates `y`. -/
noncomputable def psiArrC (y : P.MorPiece I) : MayArrTop P.toContPermCat (Fin (n + 1)) 0 :=
  P.psiArr (show ∀ t, P.X (I t) from (show _ × _ from (show _ × _ from y).1).1)
    (show ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ from (show _ × _ from (show _ × _ from y).1).2)
    (show ∀ t, P.G (I t) from (show _ × _ from (show _ × _ from y).2).1)
    (show ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ from (show _ × _ from (show _ × _ from y).2).2)

/-- **The inverse arrow coordinate map is continuous on each rank piece.** -/
theorem continuous_psiArrC (hV : ∀ T : HigherSubsets n, ValueUnitInversion (P.G (gradeSum (extGrade I) T.1))) :
    Continuous (P.psiArrC I) := by
  refine continuous_toMayArrTop _ ((continuous_psiObj hV).comp (continuous_srcC I))
    ((continuous_psiObj hV).comp (continuous_tgtC I)) fun S => ?_
  refine (continuous_congr fun y => (app_val_eq_gamma _ S).symm).1 ?_
  refine ContPermCat.continuous_hom_comp (P := P.toContPermCat) ?_
    (ContPermCat.continuous_hom_comp (P := P.toContPermCat) ?_ ?_)
  · refine (continuous_congr fun y => (gammaApp_toObj_val _ S).symm).1 ?_
    exact (continuous_coordMor hV S).comp (continuous_srcC I)
  · refine continuous_mapVal_fam _ (fun t => ?_) _
    refine (continuous_congr fun y => (psiArr_cv_single _ _ _ _ t).symm).1 ?_
    exact continuous_mkMor_fam _
      ((continuous_kpi_apply t).comp (continuous_kprod_fst.comp continuous_kprod_fst))
      ((continuous_kpi_apply t).comp (continuous_kprod_fst.comp continuous_kprod_snd))
  · refine (continuous_congr fun y => (inv_val_congr (hf := isIso_gammaApp _ S)
      (hf' := MayCoord.isIso_hom _ S)
      (gammaApp (P.psiObj (show ∀ t, P.X (I t) from (show _ × _ from P.tgtC I y).1)
        (show ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ from
          (show _ × _ from P.tgtC I y).2)) S)
      ((P.psiCoord (show ∀ t, P.X (I t) from (show _ × _ from P.tgtC I y).1)
        (show ∀ T : HigherSubsets n, (P.G (gradeSum (extGrade I) T.1))ˣ from
          (show _ × _ from P.tgtC I y).2)).hom S)
      (congrArg (fun x => (sectionObj (P := P.toPermCat) x).ob S)
        (congrArg (fun c : MayCoord P.toPermCat (Fin (n + 1)) 0 => c.1.1)
          (mayObjCoordEquiv.apply_symm_apply _)))
      (gammaApp_toObj_val _ S)).symm).1 ?_
    exact (continuous_coordInv S).comp (continuous_tgtC I)

/-! ### The arrow homeomorphism and the action-category structure maps -/

variable (P n) in
/-- **The canonical arrow coordinates are a homeomorphism** `Mor 𝒜(𝐧) ≃ₜ ∐_I X_I ×_k G_I` (total-arrow
topology on the left) provided the value-unit inversion condition holds in the degrees `μ_I(T)`. -/
noncomputable def gradedMorHomeomorph
    (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
      ValueUnitInversion (P.G (gradeSum (extGrade f) T.1))) :
    MayArrTop P.toContPermCat (Fin (n + 1)) 0 ≃ₜ P.GradedMorTop n where
  toEquiv := P.gradedMayMorEquiv n
  continuous_toFun := continuous_gradedMorMap hV
  continuous_invFun := continuous_sigma_iff.2 fun I =>
    (continuous_psiArrC (hV I)).congr fun _ => ((Equiv.symm_apply_eq _).2
      (gradedMayMorEquiv_psiArr _ _ _ _).symm).symm

variable (P n) in
/-- Source in the action category: `(x, h; g, k) ↦ (x, h)`. -/
def srcA (p : P.GradedMorTop n) : P.GradedObTop n := ⟨p.1, (show _ × _ from p.2).1⟩

variable (P n) in
/-- Target in the action category: `(x, h; g, k) ↦ (x g, h k)`. -/
def tgtA (p : P.GradedMorTop n) : P.GradedObTop n := ⟨p.1, P.tgtC p.1 p.2⟩

variable (P n) in
/-- Identities in the action category: `(x, h) ↦ (x, h; 1, 1)`. -/
def identA (o : P.GradedObTop n) : P.GradedMorTop n :=
  ⟨o.1, (o.2, (show KPi fun t => P.G (o.1 t) from fun _ => 1,
    show GPlus P.G (extGrade o.1) from fun _ => 1))⟩

lemma sigma_cast_mul' {i j : ℕ} (e : i = j) (v w : (P.G i)ˣ) :
    (⟨j, Equiv.cast (congrArg (fun i => (P.G i)ˣ) e) v * Equiv.cast (congrArg (fun i => (P.G i)ˣ) e) w⟩ :
      Σ i, (P.G i)ˣ) = ⟨i, v * w⟩ := by
  subst e; rfl

lemma sigma_ucast {i j : ℕ} (e : i = j) (v : (P.G i)ˣ) :
    (⟨j, P.ucast e v⟩ : Σ i, (P.G i)ˣ) = ⟨i, v⟩ := by
  subst e; rfl

/-- **Sources correspond.** -/
theorem gradedMayObjEquiv_src (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    P.gradedMayObjEquiv n f.src = P.srcA n (P.gradedMayMorEquiv n f) := rfl

/-- **Targets correspond**: the target of `(x, h; g, k)` is `(x g, h k)`. -/
theorem gradedMayObjEquiv_tgt (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    P.gradedMayObjEquiv n f.tgt = P.tgtA n (P.gradedMayMorEquiv n f) := by
  refine gradedObCoord_ext (fun t => ?_) (fun T => ?_)
  · exact outCoord_tgt_point (P := P) ⟨f, rfl⟩ t
  · refine (sigma_cast_units' (P.ρ_eq n f.tgt T.1) _).trans ?_
    refine Eq.trans ?_ (sigma_cast_mul' (P.ρ_eq n f.src T.1) _ _).symm
    change (⟨P.ρ f.tgt T.1, P.hcoord f.tgt T⟩ : Σ i, (P.G i)ˣ) =
      ⟨P.ρ f.src T.1, P.hcoord f.src T * ((P.hcoord f.src T)⁻¹ *
        P.ucast (ρ_tgt (P := P) (⟨f, rfl⟩ : P.MayOut f.src) T.1) (P.hcoord f.tgt T))⟩
    rw [mul_inv_cancel_left]
    exact (sigma_ucast _ _).symm

variable (P n) in
/-- Composition in the action category: `(x, h; g, k)(x g, h k; g', k') = (x, h; g g', k k')`, the
second arrow read in the rank of the first. -/
def compA (p q : P.GradedMorTop n) (e : q.1 = p.1) : P.GradedMorTop n :=
  ⟨p.1, ((show _ × _ from p.2).1,
    (show KPi fun t => P.G (p.1 t) from fun t =>
        (show ∀ t, P.G (p.1 t) from (show _ × _ from (show _ × _ from p.2).2).1) t *
        (show ∀ t, P.G (p.1 t) from (show _ × _ from (show _ × _ from Sigma.fib q e).2).1) t,
      show GPlus P.G (extGrade p.1) from fun T =>
        (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade p.1) T.1)) from
          (show _ × _ from (show _ × _ from p.2).2).2) T *
        (show ∀ T : HigherSubsets n, UnitsV (P.G (gradeSum (extGrade p.1) T.1)) from
          (show _ × _ from (show _ × _ from Sigma.fib q e).2).2) T))⟩

lemma sigma_one {i j : ℕ} (e : i = j) : (⟨i, (1 : (P.G i)ˣ)⟩ : Σ i, (P.G i)ˣ) = ⟨j, 1⟩ := by
  subst e; rfl

lemma sigma_gcast {i j : ℕ} (e : i = j) (g : P.G i) : (⟨j, P.gcast e g⟩ : Σ i, P.G i) = ⟨i, g⟩ := by
  subst e; rfl

lemma sigma_mul {i j : ℕ} {u u' : (P.G j)ˣ} {v v' : (P.G i)ˣ} (h : (⟨j, u⟩ : Σ i, (P.G i)ˣ) = ⟨i, v⟩)
    (h' : (⟨j, u'⟩ : Σ i, (P.G i)ˣ) = ⟨i, v'⟩) : (⟨j, u * u'⟩ : Σ i, (P.G i)ˣ) = ⟨i, v * v'⟩ := by
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq hv
  obtain ⟨-, hv'⟩ := Sigma.mk.inj_iff.1 h'
  obtain rfl := eq_of_heq hv'
  rfl

lemma sigma_mulG {i : ℕ} {a b b' : P.G i} {j : ℕ} {c : P.G j} (h : (⟨i, b⟩ : Σ i, P.G i) = ⟨j, c⟩)
    (h' : (⟨i, b'⟩ : Σ i, P.G i) = ⟨j, c⟩) : a * b = a * b' := by
  obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨-, hb'⟩ := Sigma.mk.inj_iff.1 h'
  rw [eq_of_heq hb, eq_of_heq hb']

/-- **Identities correspond**: the identity of `(x, h)` is `(x, h; 1, 1)`. -/
theorem gradedMayMorEquiv_ident (a : MayObj P.toPermCat (Fin (n + 1)) 0) :
    P.gradedMayMorEquiv n (MayArr.ident a) = P.identA n (P.gradedMayObjEquiv n a) := by
  refine gradedMorCoord_ext (fun _ => rfl) (fun _ => rfl) (fun t => ?_) (fun T => ?_)
  · exact congrArg (Sigma.mk _) (P.labelAt_ident _ _)
  · refine (sigma_cast_units' (P.ρ_eq n a T.1) _).trans ?_
    change (⟨P.ρ a T.1, (P.outCoord (⟨MayArr.ident a, rfl⟩ : P.MayOut a)).2 T⟩ : Σ i, (P.G i)ˣ) = _
    rw [outCoord_ident]
    exact sigma_one (P.ρ_eq n a T.1)

/-- **Composites correspond**: labels and higher increments multiply. -/
theorem gradedMayMorEquiv_comp (f f' : MayArr P.toPermCat (Fin (n + 1)) 0) (hff : f.tgt = f'.src) :
    P.gradedMayMorEquiv n (MayArr.comp f f' hff) =
      P.compA n (P.gradedMayMorEquiv n f) (P.gradedMayMorEquiv n f')
        ((congrArg (fun b => (P.gradedMayObjEquiv n b).1) hff).symm.trans (rank_tgt f)) := by
  obtain ⟨b', c, β⟩ := f'
  dsimp only at hff
  subst hff
  have hc := outCoord_comp (P := P) (⟨f, rfl⟩ : P.MayOut f.src) (⟨⟨f.tgt, c, β⟩, rfl⟩ : P.MayOut f.tgt)
  refine gradedMorCoord_ext (fun _ => rfl) (fun _ => rfl) (fun t => ?_) (fun T => ?_)
  · change (⟨_, (P.outCoord (⟨MayArr.comp f ⟨f.tgt, c, β⟩ rfl, rfl⟩ : P.MayOut f.src)).1 t⟩ :
      Σ i, P.G i) = _
    rw [hc]
    exact congrArg (Sigma.mk _) (sigma_mulG (sigma_gcast _ _)
      (morMap_fib_label (P.gradedMayMorEquiv n ⟨f.tgt, c, β⟩) (rank_tgt f) t))
  · refine (sigma_cast_units' (P.ρ_eq n f.src T.1) _).trans ?_
    change (⟨P.ρ f.src T.1, (P.outCoord (⟨MayArr.comp f ⟨f.tgt, c, β⟩ rfl, rfl⟩ : P.MayOut f.src)).2 T⟩ :
      Σ i, (P.G i)ˣ) = _
    rw [hc]
    refine (sigma_mul (sigma_cast_units' (P.ρ_eq n f.src T.1) _)
      (((morMap_fib_incr (P.gradedMayMorEquiv n ⟨f.tgt, c, β⟩) (rank_tgt f) T).trans
        (sigma_cast_units' (P.ρ_eq n f.tgt T.1) _)).trans
        (sigma_ucast (ρ_tgt (P := P) (⟨f, rfl⟩ : P.MayOut f.src) T.1) _).symm)).symm

/-- **The graded May description, topological form.** Under the value-unit inversion condition
in the degrees `μ_I(T)`, the canonical coordinates are homeomorphisms
`Ob 𝒜(𝐧) ≃ₜ ∐_I X^I ×_k G_I^+` and `Mor 𝒜(𝐧) ≃ₜ ∐_I X_I ×_k G_I` carrying source, target,
identities and composition of the forward May category to those of the action category
`∐_I X_I ⋊ G_I`: `(x, h; g, k)` runs from `(x, h)` to `(x g, h k)`, identities are `(x, h; 1, 1)`
and composites multiply labels and increments. -/
theorem gradedMay_actionCategory_iso
    (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
      ValueUnitInversion (P.G (gradeSum (extGrade f) T.1))) :
    (∀ f : MayArr P.toPermCat (Fin (n + 1)) 0,
        P.gradedObHomeomorph n hV f.src = P.srcA n (P.gradedMorHomeomorph n hV f)) ∧
      (∀ f : MayArr P.toPermCat (Fin (n + 1)) 0,
        P.gradedObHomeomorph n hV f.tgt = P.tgtA n (P.gradedMorHomeomorph n hV f)) ∧
      (∀ a : MayObj P.toPermCat (Fin (n + 1)) 0,
        P.gradedMorHomeomorph n hV (MayArr.ident a) = P.identA n (P.gradedObHomeomorph n hV a)) ∧
      (∀ (f f' : MayArr P.toPermCat (Fin (n + 1)) 0) (hff : f.tgt = f'.src),
        P.gradedMorHomeomorph n hV (MayArr.comp f f' hff) =
          P.compA n (P.gradedMorHomeomorph n hV f) (P.gradedMorHomeomorph n hV f')
            ((congrArg (fun b => (P.gradedMayObjEquiv n b).1) hff).symm.trans (rank_tgt f))) :=
  ⟨gradedMayObjEquiv_src, gradedMayObjEquiv_tgt, gradedMayMorEquiv_ident, gradedMayMorEquiv_comp⟩

end GradedTPC

end StableAdams.SectionedFibrationClassification
