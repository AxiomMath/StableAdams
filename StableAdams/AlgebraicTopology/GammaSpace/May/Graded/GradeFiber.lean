module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Grading
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingularDiagram
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.TopologyComparison
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The grade-`I` fiber of the May Γ-space is the forward model's singular diagonal

For `P : GradedTPC.{0}` with constant symmetry labels and pointed labels, and `I ∈ ℕⁿ`, the grade-`I` fiber
`(mayGraded P).fiber n I` of the special May Γ-space (simplices of `B_sing 𝒜(𝐧)` of rank `I`) is naturally isomorphic to
the forward model's singular diagonal `ForwardMay.fullSing (toFixedSmash hC hpt) I = diag Sing N 𝓜_I(𝐧)`:

* `gradeI_of_grade`, `grade_of_gradeI`: rank `I` (singletons) is the `GradeI` condition (all subsets);
* `toFwdLevel`, `ofFwdLevel`: strings of `𝒜(𝐧)` with rank-`I` vertices and strings of `𝓜_I(𝐧)` are the same
  strings (functors on `[k]`, identity on records), `toFwdLevel_ofFwdLevel`, `ofFwdLevel_toFwdLevel`; both commute
  literally with every simplicial operator;
* continuity of both on singular simplices (`StableAdams/AlgebraicTopology/GammaSpace/May/Graded/TopologyComparison.lean`: the coherent-family coordinate topologies agree);
* **`fiberIso P hC hpt n I : (mayGraded P).fiber n I ≅ ForwardMay.fullSing (toFixedSmash hC hpt) I`**;
* `fiberIso_act`, `fiberIso_inv_act`: compatibility with every pointed map `d` (`d^𝒜` on the May side, `reindexK` on the
  forward side; the same records).
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : StableAdams.ConnectiveComplexKTheory.Graded.PointedLabels P)
  {n : ℕ} (I : Vec n)

/-- A grade vector as a forward grade (the same subtype). -/
abbrev toNG {n : ℕ} (I : Vec n) : NatGrade (Fin (n + 1)) 0 := I

instance instTopLevelMay (k : ℕ) : TopologicalSpace ((mayCatAt P n).Level k) :=
  ContArrowCat.instTopologicalSpaceLevel _ k

/-- The forward May category `𝓜_I(𝐧)` of the fixed-smash data of `P`. -/
abbrev fwdKI : KBar.KArrowCat.{0} := fwdK (P' hC hpt) (toNG I)

instance instTopLevelFwd (k : ℕ) : TopologicalSpace ((fwdKI hC hpt I).Level k) :=
  KBar.KArrowCat.instTopologicalSpaceLevel _ k

theorem gradeI_of_grade {a : MayTop P.toContPermCat (Fin (n + 1)) 0} (h : objGrade (P.rank n a) = I) :
    GradeI (P' hC hpt) (toNG I) a := by
  have := ForwardMay.gradeI_of_rank hC hpt (P.rank n a) a (fun _ => rfl)
  rw [show (extGrade (P.rank n a) : NatGrade (Fin (n + 1)) 0) = I from h] at this
  exact this

theorem grade_of_gradeI {a : MayTop P.toContPermCat (Fin (n + 1)) 0}
    (h : GradeI (P' hC hpt) (toNG I) a) : objGrade (P.rank n a) = I := by
  apply Subtype.ext
  funext t
  by_cases ht : t = 0
  · subst ht; simp [objGrade, extGrade, I.2]
  · simp only [objGrade, extGrade, ht, dite_false]
    exact (h (single ⟨t, ht⟩)).trans (mu_single' (I := toNG I) ⟨t, ht⟩)

/-! ### Strings -/

variable {I} {k : ℕ}

theorem arr_src_gradeI (F : (mayCatAt P n).Level k) (h : ∀ j, objGrade (P.rank n (F.obj j)) = I) {i j : Fin (k + 1)}
    (φ : i ⟶ j) : GradeI (P' hC hpt) (toNG I)
      (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).src := by
  have e : (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).src =
    F.obj i := ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq
  rw [e]; exact gradeI_of_grade hC hpt I (h i)

theorem arr_tgt_gradeI (F : (mayCatAt P n).Level k) (h : ∀ j, objGrade (P.rank n (F.obj j)) = I) {i j : Fin (k + 1)}
    (φ : i ⟶ j) : GradeI (P' hC hpt) (toNG I)
      (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).tgt := by
  have e : (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).tgt =
    F.obj j := ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq
  rw [e]; exact gradeI_of_grade hC hpt I (h j)

/-- A string of `𝒜(𝐧)` with rank-`I` vertices, as a string of `𝓜_I(𝐧)` (the same records). -/
def toFwdLevel (F : (mayCatAt P n).Level k) (h : ∀ j, objGrade (P.rank n (F.obj j)) = I) : (fwdKI hC hpt I).Level k where
  obj j := (⟨F.obj j, gradeI_of_grade hC hpt I (h j)⟩ : FwdOb (P' hC hpt) _)
  map φ := ⟨⟨((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val, arr_src_gradeI hC hpt F h φ,
      arr_tgt_gradeI hC hpt F h φ⟩,
    Subtype.ext ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
    Subtype.ext ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩
  map_id j := ArrowCat.hom_ext (Subtype.ext
    ((congrArg (fun f : F.obj j ⟶ F.obj j => ((f : ArrowCat.Hom _ _ _).val)) (F.map_id j)).trans rfl))
  map_comp {i _ l} φ ψ := ArrowCat.hom_ext (Subtype.ext
    ((congrArg (fun f : F.obj i ⟶ F.obj l => ((f : ArrowCat.Hom _ _ _).val)) (F.map_comp φ ψ)).trans rfl))

/-- A string of `𝓜_I(𝐧)` as a string of `𝒜(𝐧)` (the same records). -/
def ofFwdLevel (G : (fwdKI hC hpt I).Level k) : (mayCatAt P n).Level k where
  obj j := (G.obj j).1
  map φ := ⟨((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val.1,
    congrArg Subtype.val ((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
    congrArg Subtype.val ((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩
  map_id j := ArrowCat.hom_ext (by rw [G.map_id]; rfl)
  map_comp φ ψ := ArrowCat.hom_ext (by rw [G.map_comp]; rfl)

theorem ofFwdLevel_grade (G : (fwdKI hC hpt I).Level k) (j : Fin (k + 1)) :
    objGrade (P.rank n ((ofFwdLevel hC hpt G).obj j)) = I :=
  grade_of_gradeI hC hpt I (G.obj j).2

theorem ofFwdLevel_toFwdLevel (F : (mayCatAt P n).Level k) (h : ∀ j, objGrade (P.rank n (F.obj j)) = I) :
    ofFwdLevel hC hpt (toFwdLevel hC hpt F h) = F :=
  ContArrowCat.coords_injective (A := mayCatAt P n) k (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem toFwdLevel_ofFwdLevel (G : (fwdKI hC hpt I).Level k) :
    toFwdLevel hC hpt (ofFwdLevel hC hpt G) (ofFwdLevel_grade hC hpt G) = G :=
  KBar.KArrowCat.coords_injective (A := fwdKI hC hpt I) k (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

/-! ### Continuity on singular simplices -/

theorem continuous_toFwdLevel {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {g : T → (mayCatAt P n).Level k} (hg : Continuous g) (h : ∀ t j, objGrade (P.rank n ((g t).obj j)) = I) :
    Continuous fun t => toFwdLevel hC hpt (g t) (h t) := by
  rw [KBar.KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact toFwdOb_continuous hC hpt ((ContArrowCat.continuous_obj (A := mayCatAt P n) j).comp hg)
      (fun t => gradeI_of_grade hC hpt I (h t j))
  · exact toFwdMor_continuous hC hpt ((ContArrowCat.continuous_arr_succ (A := mayCatAt P n) j j.2).comp hg)
      (fun t => arr_src_gradeI hC hpt (g t) (h t) _) (fun t => arr_tgt_gradeI hC hpt (g t) (h t) _)

theorem continuous_ofFwdLevel {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {G : T → (fwdKI hC hpt I).Level k} (hG : Continuous G) : Continuous fun t => ofFwdLevel hC hpt (G t) := by
  rw [ContArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact ofFwdOb_continuous hC hpt ((KBar.KArrowCat.continuous_obj (A := fwdKI hC hpt I) j).comp hG)
  · exact ofFwdMor_continuous hC hpt ((KBar.KArrowCat.continuous_arr_succ (A := fwdKI hC hpt I) j j.2).comp hG)

/-! ### The isomorphism of grading fibers -/

variable (P I) in
/-- The forward model's singular diagonal in grade `I`. -/
abbrev fwdSing : SSet.{0} := ForwardMay.fullSing (P' hC hpt) (toNG I)

theorem fiber_vertex_grade {K : SimplexCategoryᵒᵖ} (x : ((mayGraded P).fiber n I).obj K)
    (w : stdSimplex ℝ (Fin (K.unop.len + 1))) (j : Fin (K.unop.len + 1)) :
    objGrade (P.rank n ((gsxAt (C := mayCatAt P n) x.1 w).obj j)) = I :=
  (congrArg objGrade (gRank_simplex (C := mayCatAt P n) (GradedTPC.continuous_rank (P := P) (n := n))
    (rank_arr P n) x.1 w j)).trans x.2

theorem fiber_vertex_grade_toSSetObjEquiv {K : SimplexCategoryᵒᵖ} (x : ((mayGraded P).fiber n I).obj K)
    (w : Convexity.StdSimplex ℝ (Fin (K.unop.len + 1))) (j : Fin (K.unop.len + 1)) :
    objGrade (P.rank n ((TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K x.1 w).obj j)) = I :=
  (congrArg (fun F : (mayCatAt P n).Level K.unop.len => objGrade (P.rank n (F.obj j)))
    (TopCat.toSSetObjEquiv_apply_eq ((mayCatAt P n).internalNerve.obj K) K x.1 w)).trans (fiber_vertex_grade x _ j)

variable (P I) in
/-- `E_I(𝐧) → diag Sing N 𝓜_I(𝐧)`. -/
def fiberToFwd : (mayGraded P).fiber n I ⟶ fwdSing P hC hpt I where
  app K := TypeCat.ofHom fun x => (TopCat.toSSetObjEquiv ((fwdKI hC hpt I).internalNerve.obj K) K).symm
    ⟨fun w => toFwdLevel hC hpt (TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K x.1 w)
        (fun j => fiber_vertex_grade_toSSetObjEquiv x w j),
      continuous_toFwdLevel hC hpt (TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K x.1).continuous
        (fun t j => fiber_vertex_grade_toSSetObjEquiv x t j)⟩
  naturality K L θ := by
    ext x
    apply (TopCat.toSSetObjEquiv ((fwdKI hC hpt I).internalNerve.obj L) L).injective
    ext w
    rfl

variable (P I) in
/-- `diag Sing N 𝓜_I(𝐧) → E_I(𝐧)`. -/
def fwdToFiber : fwdSing P hC hpt I ⟶ (mayGraded P).fiber n I where
  app K := TypeCat.ofHom fun τ =>
    ⟨(TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K).symm
      ⟨fun w => ofFwdLevel hC hpt (TopCat.toSSetObjEquiv ((fwdKI hC hpt I).internalNerve.obj K) K τ w),
        continuous_ofFwdLevel hC hpt (TopCat.toSSetObjEquiv _ K τ).continuous⟩,
      ofFwdLevel_grade hC hpt _ 0⟩
  naturality K L θ := by
    ext τ
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj L) L).injective
    ext w
    rfl

variable (P I) in
/-- **The grade-`I` fiber of the May Γ-space is the forward model's singular diagonal.** -/
def fiberIso : (mayGraded P).fiber n I ≅ fwdSing P hC hpt I where
  hom := fiberToFwd P hC hpt I
  inv := fwdToFiber P hC hpt I
  hom_inv_id := by
    ext K x
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K).injective
    ext w
    exact ofFwdLevel_toFwdLevel hC hpt _ (fun j => fiber_vertex_grade_toSSetObjEquiv x _ j)
  inv_hom_id := by
    ext K τ
    apply (TopCat.toSSetObjEquiv ((fwdKI hC hpt I).internalNerve.obj K) K).injective
    ext w
    exact toFwdLevel_ofFwdLevel hC hpt _

/-! ### Compatibility with pointed maps -/

/-- **`fiberIso` intertwines `d^𝒜` with the forward reindexing `reindexK`**, for every pointed `d`. -/
theorem fiberIso_act {m n' : ℕ} (d : FinPt.of m ⟶ FinPt.of n') (J : Vec m) :
    (mayGraded P).fiberAct d J ≫ (fiberIso P hC hpt (MonoidGamma.push d J)).hom =
      (fiberIso P hC hpt J).hom ≫ ForwardMay.sdiag.map (reindexK (P := P' hC hpt) d.toFun 0 rfl).nerveMap := by
  ext K x
  apply (TopCat.toSSetObjEquiv ((fwdKI hC hpt (MonoidGamma.push d J)).internalNerve.obj K) K).injective
  ext w
  exact KBar.KArrowCat.coords_injective (A := fwdKI hC hpt (MonoidGamma.push d J)) _
    (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem fiberIso_inv_act {m n' : ℕ} (d : FinPt.of m ⟶ FinPt.of n') (J : Vec m) :
    (fiberIso P hC hpt J).inv ≫ (mayGraded P).fiberAct d J =
      ForwardMay.sdiag.map (reindexK (P := P' hC hpt) d.toFun 0 rfl).nerveMap ≫
        (fiberIso P hC hpt (MonoidGamma.push d J)).inv := by
  refine (Iso.eq_comp_inv (fiberIso P hC hpt (MonoidGamma.push d J))).2 ?_
  rw [Category.assoc, fiberIso_act]
  exact Iso.inv_hom_id_assoc (fiberIso P hC hpt J) _

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
