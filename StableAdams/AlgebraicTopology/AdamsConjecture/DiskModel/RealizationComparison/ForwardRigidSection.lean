module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingularDiagram
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ResetComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.ForwardRigidObjects
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.TopologyComparison
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward rigid section and the Graded rigid May section have the same records

For a graded topological permutative category `P` with constant symmetry labels, pointed labels and value-unit
inversion, a rank `I` and a pointed subset `S`, put `FR = fwdRigidK (toFixedSmash hC hpt) (extGrade I) S` (the
sections of `mayRigSObj`) and `RM = rigidMay P n I S` (the target of `realRigidK`):

* `arrFunctor`: a map of the underlying arrow data preserving sources, targets, identities and composites is a
  functor of the underlying categories;
* `frToRM`, `rmToFR` on objects and arrows (the same coherent May records; rigidity by
  `rigid_of_resetFwd`, `resetFwd_fwdOf`), and the functors `frToRMF`, `rmToFRF`;
* the level maps `frLevel`, `rmLevel`, mutually inverse (`rmLevel_frLevel`, `frLevel_rmLevel`) and continuous
  (`continuous_frLevel`, `continuous_rmLevel`, from `ofFwdOb/Mor_continuous`,
  `toFwdOb/Mor_continuous`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-! ### Functors from maps of arrow data -/

section Generic

universe u

variable {A B : ArrowCat.{u}} (obMap : A.Ob → B.Ob) (morMap : A.Mor → B.Mor)
  (hs : ∀ f, B.src (morMap f) = obMap (A.src f)) (ht : ∀ f, B.tgt (morMap f) = obMap (A.tgt f))
  (hi : ∀ a, morMap (A.ident a) = B.ident (obMap a))
  (hc : ∀ (f g : A.Mor) (h : A.tgt f = A.src g), morMap (A.comp f g h) =
    B.comp (morMap f) (morMap g) ((ht f).trans ((congrArg obMap h).trans (hs g).symm)))

/-- **The functor of a map of arrow data.** -/
def arrFunctor : A.Obj ⥤ B.Obj where
  obj := obMap
  map f := ⟨morMap (f : ArrowCat.Hom _ _ _).val, (hs _).trans (congrArg obMap f.src_eq),
    (ht _).trans (congrArg obMap f.tgt_eq)⟩
  map_id a := ArrowCat.hom_ext (hi a)
  map_comp _ _ := ArrowCat.hom_ext (hc _ _ _)

end Generic

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : PointedLabels P) {n : ℕ} (I : JJ n → ℕ)
  (hV : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))
  (S : RigidSubset (Fin (n + 1)) 0)

/-- The forward rigid section. -/
abbrev FR : KBar.KArrowCat.{0} := fwdRigidK (toFixedSmash hC hpt) (extGrade I) S

variable (P) in
/-- The Graded rigid May section. -/
abbrev RM : ContArrowCat.{0} := rigidMay P n I S

/-! ### Objects -/

/-- A forward rigid object as a Graded rigid object. -/
def frToRMOb (a : (FR hC hpt I S).Ob) : (RM P I S).Ob :=
  show rigidSet P n I S from ⟨show MayTop P.toContPermCat (Fin (n + 1)) 0 from a.1.1,
    rigid_of_resetFwd hC hpt I S a.1 a.2⟩

/-- A Graded rigid object as a forward rigid object. -/
def rmToFROb (c : (RM P I S).Ob) : (FR hC hpt I S).Ob :=
  ⟨fwdOf hC hpt I (show rigidSet P n I S from c),
    resetFwd_fwdOf hC hpt I hV S (show rigidSet P n I S from c)⟩

/-! ### Arrows -/

/-- A forward rigid arrow as a Graded rigid arrow. -/
def frToRMMor (f : (FR hC hpt I S).Mor) : (RM P I S).Mor :=
  show subMor (mayCat P n) (rigidSet P n I S) from
    ⟨show MayArrTop P.toContPermCat (Fin (n + 1)) 0 from f.1.1,
      rigid_of_resetFwd hC hpt I S f.1.srcOb f.2.1, rigid_of_resetFwd hC hpt I S f.1.tgtOb f.2.2⟩

/-- A Graded rigid arrow as a forward rigid arrow. -/
def rmToFRMor (m : (RM P I S).Mor) : (FR hC hpt I S).Mor :=
  ⟨fwdMorOf hC hpt I (show subMor (mayCat P n) (rigidSet P n I S) from m),
    resetFwd_fwdOf hC hpt I hV S ⟨_, (show subMor (mayCat P n) (rigidSet P n I S) from m).2.1⟩,
    resetFwd_fwdOf hC hpt I hV S ⟨_, (show subMor (mayCat P n) (rigidSet P n I S) from m).2.2⟩⟩

theorem rmToFROb_frToRMOb (a : (FR hC hpt I S).Ob) : rmToFROb hC hpt I hV S (frToRMOb hC hpt I S a) = a := rfl

theorem frToRMOb_rmToFROb (c : (RM P I S).Ob) : frToRMOb hC hpt I S (rmToFROb hC hpt I hV S c) = c := rfl

theorem rmToFRMor_frToRMMor (f : (FR hC hpt I S).Mor) :
    rmToFRMor hC hpt I hV S (frToRMMor hC hpt I S f) = f := rfl

theorem frToRMMor_rmToFRMor (m : (RM P I S).Mor) : frToRMMor hC hpt I S (rmToFRMor hC hpt I hV S m) = m := rfl

/-! ### The functors -/

/-- The forward-to-Graded functor of the underlying categories. -/
def frToRMF : (FR hC hpt I S).Obj ⥤ (RM P I S).Obj :=
  arrFunctor (A := (FR hC hpt I S).toArrowCat) (B := (RM P I S).toArrowCat) (frToRMOb hC hpt I S)
    (frToRMMor hC hpt I S) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

/-- The Graded-to-forward functor of the underlying categories. -/
def rmToFRF : (RM P I S).Obj ⥤ (FR hC hpt I S).Obj :=
  arrFunctor (A := (RM P I S).toArrowCat) (B := (FR hC hpt I S).toArrowCat) (rmToFROb hC hpt I hV S)
    (rmToFRMor hC hpt I hV S) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

/-! ### Levels -/

theorem continuous_frOb_val : Continuous (fun a : (FR hC hpt I S).Ob =>
    (a.1 : FwdOb (toFixedSmash hC hpt) (extGrade I))) := (inclFwd _ _ S).continuous_obMap

theorem continuous_frMor_val : Continuous (fun a : (FR hC hpt I S).Mor =>
    (a.1 : FwdMor (toFixedSmash hC hpt) (extGrade I))) := (inclFwd _ _ S).continuous_morMap

theorem continuous_rmOb_val : Continuous (fun a : (RM P I S).Ob =>
    ((show rigidSet P n I S from a).1 : (mayCat P n).Ob)) := continuous_subtype_val.comp continuous_kspace_val

theorem continuous_rmMor_val : Continuous (fun a : (RM P I S).Mor =>
    ((show subMor (mayCat P n) (rigidSet P n I S) from a).1 : (mayCat P n).Mor)) :=
  continuous_subtype_val.comp continuous_kspace_val

theorem continuous_rmToFRMor_val {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {g : T → (RM P I S).Mor} (hg : Continuous g) :
    Continuous fun t => ((rmToFRMor hC hpt I hV S (g t)).1 : FwdMor (toFixedSmash hC hpt) (extGrade I)) :=
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.toFwdMor_continuous hC hpt ((continuous_rmMor_val I S).comp hg)
    (fun t => (fwdMorOf hC hpt I (show subMor (mayCat P n) (rigidSet P n I S) from g t)).2.1)
    (fun t => (fwdMorOf hC hpt I (show subMor (mayCat P n) (rigidSet P n I S) from g t)).2.2)

/-- The forward-to-Graded level map. -/
def frLevel (k : ℕ) (F : (FR hC hpt I S).Level k) : (RM P I S).Level k := F ⋙ frToRMF hC hpt I S

/-- The Graded-to-forward level map. -/
def rmLevel (k : ℕ) (F : (RM P I S).Level k) : (FR hC hpt I S).Level k := F ⋙ rmToFRF hC hpt I hV S

theorem rmLevel_frLevel (k : ℕ) (F : (FR hC hpt I S).Level k) :
    rmLevel hC hpt I hV S k (frLevel hC hpt I S k F) = F :=
  KBar.KArrowCat.coords_injective (A := FR hC hpt I S) k (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem frLevel_rmLevel (k : ℕ) (F : (RM P I S).Level k) :
    frLevel hC hpt I S k (rmLevel hC hpt I hV S k F) = F :=
  ContArrowCat.coords_injective (A := RM P I S) k (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem continuous_frLevel (k : ℕ) : Continuous (frLevel hC hpt I S k) := by
  rw [ContArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (rigidSet P n I S) _).1 ?_
    exact (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.ofFwdOb_continuous hC hpt ((continuous_frOb_val hC hpt I S).comp
      (KBar.KArrowCat.continuous_obj (A := FR hC hpt I S) j))).subtype_mk _
  · refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (subMor (mayCat P n) (rigidSet P n I S)) _).1 ?_
    exact (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.ofFwdMor_continuous hC hpt ((continuous_frMor_val hC hpt I S).comp
      (KBar.KArrowCat.continuous_arr_succ (A := FR hC hpt I S) j j.2))).subtype_mk _

theorem continuous_rmLevel (k : ℕ) : Continuous (rmLevel hC hpt I hV S k) := by
  rw [KBar.KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.toFwdOb_continuous hC hpt ((continuous_rmOb_val I S).comp
      (ContArrowCat.continuous_obj (A := RM P I S) j)) _).subtype_mk _
  · exact (continuous_rmToFRMor_val hC hpt I hV S
      (ContArrowCat.continuous_arr_succ (A := RM P I S) j j.2)).subtype_mk _

/-- The level homeomorphism. -/
def levelHomeo (k : ℕ) : (FR hC hpt I S).Level k ≃ₜ (RM P I S).Level k where
  toFun := frLevel hC hpt I S k
  invFun := rmLevel hC hpt I hV S k
  left_inv := rmLevel_frLevel hC hpt I hV S k
  right_inv := frLevel_rmLevel hC hpt I hV S k
  continuous_toFun := continuous_frLevel hC hpt I S k
  continuous_invFun := continuous_rmLevel hC hpt I hV S k

/-- **The internal nerves of the forward and the Graded rigid sections are isomorphic.** -/
def nerveIso : (FR hC hpt I S).internalNerve ≅ (RM P I S).internalNerve :=
  NatIso.ofComponents (fun Δ => TopCat.isoOfHomeo (levelHomeo hC hpt I hV S Δ.unop.len)) fun _ => rfl

/-- **The sections of `mayRigSObj` are the singular diagonal of the Graded rigid May section.** -/
def secIso : sdiag.obj (FR hC hpt I S).internalNerve ≅ sdiag.obj (RM P I S).internalNerve :=
  sdiag.mapIso (nerveIso hC hpt I hV S)

end StableAdams.ArithmeticFractureSquare.Coherent
