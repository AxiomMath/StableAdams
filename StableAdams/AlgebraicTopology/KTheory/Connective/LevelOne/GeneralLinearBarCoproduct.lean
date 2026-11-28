module

public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.UnitaryBarCoproduct
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusion
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The geometric binding of `BGL^top(ℂ)(𝟏)` and the unitary comparison, summandwise

* `barIncGL n : B GL_n → GL^top(ℂ)` at the object `n`; **`sigmaGLIso : ∐ₙ singBar GL_n ≅ B_sing GL^top(ℂ)`** (as for
  `𝒰`: constant object paths, endomorphism arrows);
* **`bglOneIso : BGL^top(ℂ)(𝟏) ≅ ∐ₙ singBar GL_n`**, and **`dim_bglOne`**: the dimension is the summand index;
* `sigmaMap f : ∐ₙ Xₙ ⟶ ∐ₙ Yₙ`, summandwise;
* `isWeakEquivalence_sigma_unitaryBarComparison`: each summand
  `unitaryBarComparison n : singBar U(n) → singBar GL_n` of the unitary comparison is a Kan–Quillen
  weak equivalence (`isWeakEquivalence_unitaryBarComparison`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.ContArrowCat StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Bar simplices from labels (any group) -/

section MkBar

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G] [T2Space G]

/-- The bar simplex with continuous labels `g`. -/
def mkBar {m : ℕ} (g : Simp m → Fin m → G) (hg : Continuous g) : singBar G _⦋m⦌ :=
  (sEquiv (barCat G) m).symm ⟨fun t => (pointAction G).toLevel (PUnit.unit, g t), by
    refine (pointAction G).continuous_toLevel.comp ?_
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (Simp m) (PUnit.{1} × (Fin m → G)) _).1
      (continuous_const.prodMk hg)⟩

theorem labs_mkBar {m : ℕ} (g : Simp m → Fin m → G) (hg : Continuous g) (t : Simp m) :
    labs G (mkBar g hg) t = g t := by
  change ((pointAction G).ofLevel (sEquiv (barCat G) m (mkBar g hg) t)).2 = g t
  rw [mkBar, Equiv.apply_symm_apply]
  exact congrArg Prod.snd ((pointAction G).ofLevel_toLevel (PUnit.unit, g t))

end MkBar

/-! ### Summandwise maps -/

/-- The summandwise map `∐ₙ Xₙ ⟶ ∐ₙ Yₙ`. -/
def sigmaMap {X Y : ℕ → SSet.{0}} (f : ∀ n, X n ⟶ Y n) : sigmaSSet X ⟶ sigmaSSet Y where
  app K := TypeCat.ofHom fun p => ⟨p.1, (f p.1).app K p.2⟩
  naturality K L θ := by
    ext ⟨n, x⟩
    show (⟨n, (f n).app L ((X n).map θ x)⟩ : Σ n, (Y n).obj L) = ⟨n, (Y n).map θ ((f n).app K x)⟩
    exact congrArg (Sigma.mk n) (NatTrans.naturality_apply (f n) θ x)

theorem sigmaMap_apply {X Y : ℕ → SSet.{0}} (f : ∀ n, X n ⟶ Y n) (K : SimplexCategoryᵒᵖ) (n : ℕ)
    (x : (X n).obj K) : (sigmaMap f).app K ⟨n, x⟩ = ⟨n, (f n).app K x⟩ := rfl

/-! ### `∐ₙ singBar GL_n ≅ B_sing GL^top(ℂ)` -/

/-- The one-object category of `GL_n`. -/
abbrev BarGL (n : ℕ) : ContArrowCat.{0} := barCat (MatrixUnits n)

/-- **The inclusion `B GL_n → GL^top(ℂ)` at the object `n`.** -/
def barIncGL (n : ℕ) : ContArrowFunctor (BarGL n) GC where
  obMap _ := (n : ℕ)
  morMap p := (⟨n, (show PUnit × MatrixUnits n from p).2⟩ : GLMor)
  continuous_obMap := continuous_const
  continuous_morMap := continuous_sigmaMk.comp (continuous_snd.comp continuous_kspace_val)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- The map `∐ₙ singBar GL_n → B_sing GL^top(ℂ)`. -/
def sigmaGL : sigmaSSet (fun n => singBar (MatrixUnits n)) ⟶ GC.singNerve where
  app K := TypeCat.ofHom fun p => (barIncGL p.1).singNerveMap.app K p.2
  naturality K L θ := by
    ext ⟨n, x⟩
    exact (NatTrans.naturality_apply (barIncGL n).singNerveMap θ x).symm

theorem sigmaGL_apply (K : SimplexCategoryᵒᵖ) (n : ℕ) (x : (singBar (MatrixUnits n)).obj K) :
    sigmaGL.app K ⟨n, x⟩ = (barIncGL n).singNerveMap.app K x := rfl

instance : DiscreteTopology GC.Obj := inferInstanceAs (DiscreteTopology ℕ)

instance instTopLevelGC (k : ℕ) : TopologicalSpace (GC.Level k) := ContArrowCat.instTopologicalSpaceLevel GC k

theorem gLevel_obj_succ {k : ℕ} (F : GC.Level k) (j : Fin k) : (F.obj j.succ : ℕ) = F.obj j.castSucc :=
  (((F.map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq).symm.trans
    ((F.map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

theorem gLevel_obj {k : ℕ} (F : GC.Level k) (i : Fin (k + 1)) : (F.obj i : ℕ) = F.obj 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact (gLevel_obj_succ F j).trans ih

theorem gLevel_arr_fst {k : ℕ} (F : GC.Level k) (j : Fin k) : ((GC.coords k F).2 j).1 = (F.obj 0 : ℕ) :=
  (((F.map' j (j + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq).trans (gLevel_obj F j.castSucc)

theorem gsimplex_obj_const {m : ℕ} (s : C(Simp m, GC.Level m)) (t t' : Simp m) :
    ((s t).obj 0 : ℕ) = (s t').obj 0 := by
  have hc : Continuous fun t => ((s t).obj 0 : ℕ) :=
    (ContArrowCat.continuous_obj (A := GC) 0).comp s.continuous
  exact PreconnectedSpace.constant inferInstance hc

/-- The common object of a simplex of `B_sing GL^top(ℂ)`. -/
def idxG {m : ℕ} (σ : GC.singNerve _⦋m⦌) : ℕ := (sEquiv GC m σ (Classical.arbitrary _)).obj 0

theorem arr_fst_idxG {m : ℕ} (σ : GC.singNerve _⦋m⦌) (t : Simp m) (j : Fin m) :
    ((GC.coords m (sEquiv GC m σ t)).2 j).1 = idxG σ :=
  (gLevel_arr_fst _ j).trans (gsimplex_obj_const _ t _)

/-- The general-linear labels of a simplex, in its summand. -/
def labsG {m : ℕ} (σ : GC.singNerve _⦋m⦌) (t : Simp m) (j : Fin m) : MatrixUnits (idxG σ) :=
  liftSig (Y := fun i => MatrixUnits i) (idxG σ) ((GC.coords m (sEquiv GC m σ t)).2 j) (arr_fst_idxG σ t j)

theorem continuous_labsG {m : ℕ} (σ : GC.singNerve _⦋m⦌) : Continuous (labsG σ) :=
  continuous_pi fun j => continuous_liftSig (Y := fun i => MatrixUnits i)
    (fun t => (GC.coords m (sEquiv GC m σ t)).2 j)
    ((continuous_apply j).comp (continuous_snd.comp
      ((ContArrowCat.continuous_coords (A := GC) m).comp (sEquiv GC m σ).continuous))) _ _

theorem sigmaGL_surj {m : ℕ} (σ : GC.singNerve _⦋m⦌) :
    sigmaGL.app _ ⟨idxG σ, mkBar (labsG σ) (continuous_labsG σ)⟩ = σ := by
  apply (sEquiv GC m).injective
  refine ContinuousMap.ext fun t => GC.coords_injective m (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact ((gLevel_obj _ i).trans (gsimplex_obj_const _ t _)).symm
  · change (⟨idxG σ, labs (MatrixUnits (idxG σ)) (mkBar (labsG σ) (continuous_labsG σ)) t j⟩ : GLMor) = _
    rw [labs_mkBar]
    exact mk_liftSig (Y := fun i => MatrixUnits i) _ _ _

theorem sigmaGL_inj {m : ℕ} (p q : (sigmaSSet fun n => singBar (MatrixUnits n)).obj (op ⦋m⦌))
    (h : sigmaGL.app _ p = sigmaGL.app _ q) : p = q := by
  obtain ⟨n, b⟩ := p
  obtain ⟨n', b'⟩ := q
  have t0 : Simp m := Classical.arbitrary _
  have hn : n = n' := congrArg (fun σ : GC.singNerve _⦋m⦌ => ((sEquiv GC m σ t0).obj 0 : ℕ)) h
  subst hn
  refine Sigma.ext rfl (heq_of_eq (bar_ext fun t => funext fun j => ?_))
  have := congrArg (fun σ : GC.singNerve _⦋m⦌ => (GC.coords m (sEquiv GC m σ t)).2 j) h
  change (⟨n, labs (MatrixUnits n) b t j⟩ : GLMor) = ⟨n, labs (MatrixUnits n) b' t j⟩ at this
  exact eq_of_heq (Sigma.mk.inj this).2

instance isIso_sigmaGL : IsIso sigmaGL := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  induction K using Opposite.rec with | op K =>
  induction K using SimplexCategory.rec with | _ m =>
  rw [isIso_iff_bijective]
  exact ⟨fun p q h => sigmaGL_inj p q h, fun σ => ⟨_, sigmaGL_surj σ⟩⟩

/-- **`∐ₙ singBar GL_n ≅ B_sing GL^top(ℂ)`.** -/
def sigmaGLIso : sigmaSSet (fun n => singBar (MatrixUnits n)) ≅ GC.singNerve := asIso sigmaGL

/-- **`BGL^top(ℂ)(𝟏) ≅ ∐ₙ singBar GL_n`.** -/
def bglOneIso :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (BGLnat.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) ≅ sigmaSSet (fun n => singBar (MatrixUnits n)) :=
  GammaSpaceRigidSections.oneSingIso glNatContPermCat ≪≫ sigmaGLIso.symm

/-- **The summand index is the dimension.** -/
theorem dim_bglOne {m : ℕ} (x : (BGLnat.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)).obj (op ⦋m⦌)) :
    (((dimHom.hom.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)).app (op ⦋m⦌)).toFun x).1 1 = (bglOneIso.hom.app (op ⦋m⦌) x).1 := by
  have hp : sigmaGL.app _ (bglOneIso.hom.app _ x) = (GammaSpaceRigidSections.epsOne glNatContPermCat).singNerveMap.app _ x :=
    congrArg (fun f => f.app (op ⦋m⦌) ((GammaSpaceRigidSections.epsOne glNatContPermCat).singNerveMap.app _ x)) sigmaGLIso.inv_hom_id
  refine Eq.trans ?_ (congrArg idxG hp).symm
  exact StableAdams.SectionedFibrationClassification.extGrade_coe _ GammaSpaceRigidSections.oneS

/-! ### The unitary inclusion, summandwise -/

/-- **Each summand of the comparison is a Kan–Quillen weak equivalence.** -/
theorem isWeakEquivalence_sigma_unitaryBarComparison (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (unitaryBarComparison n) :=
  isWeakEquivalence_unitaryBarComparison n

end StableAdams.ConnectiveComplexKTheory.KGeom
