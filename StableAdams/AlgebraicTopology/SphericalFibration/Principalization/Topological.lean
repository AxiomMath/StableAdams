module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.FiberBarEvaluation
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ConstantBaseFiberComparison
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rows and strict fibres of the principalization bar

Fix `S`. Put `Z = B(F(S), G, P)` (the nerve of `bar`), `aug = evAug S : Z ⟶ const E(S)` and
`ρ = p_S : E(S) → B`.

* **Rows** (`isSerre_row`): `Z_q → B`, `(x, g, p) ↦ p_S(x g₁ ⋯ g_q) ↦ b(p)`, is the composite of the level
  homeomorphism `Z_q ≃ₜ k(F(S) × Gᵠ × P)`, the projection to `P` (Serre: keep the other coordinates constant)
  and the Serre fibration `P → B`. No local compactness of `G` or `P` is used.
* **Strict fibres** (`fibIso`): `fibZ aug ρ b ≅ B(F(S), G, P_b)` as simplicial spaces, by the inclusion functor
  `P_b ⊂ P` (`inclFun`) and its inverse restricting the last coordinate (`fibHomeo`); under it
  `fibAug b` corresponds to `fibEv b` (`fibAug_fibIso`).
-/

open CategoryTheory Opposite Topology Simplicial StableAdams.SimplicialSpaceRealization StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

/-- The projection `X × (A × P) → P` is a Serre fibration. -/
theorem isSerreFibration_snd₂ (X A P : Type*) [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace P] :
    IsSerreFibration (⟨fun z : X × (A × P) => z.2.2, continuous_snd.comp continuous_snd⟩ : C(X × (A × P), P)) := by
  intro m g H hH
  refine ⟨⟨fun q => ((g q.1).1, (g q.1).2.1, H q), by fun_prop⟩, fun x => Prod.ext rfl (Prod.ext rfl (hH x)), ?_⟩
  ext q; rfl

/-- A homeomorphism is a Serre fibration. -/
theorem isSerreFibration_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsSerreFibration (e : C(X, Y)) := by
  intro m g H hH
  refine ⟨(e.symm : C(Y, X)).comp H, fun x => ?_, ?_⟩
  · change e.symm (H (x, 0)) = g x
    rw [hH x]; exact e.symm_apply_apply _
  · ext q; exact e.apply_symm_apply _

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  (H : RigidHyp Yf E) (S : Rig n)

/-- The original evaluation augmentation of `B(F(S), G, P)`. -/
abbrev augS : (bar Yf E H.wh S).internalNerve ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (E.obj S) :=
  evAug Yf E H.wh S

/-- `ρ = p_S : E(S) → B`. -/
abbrev rhoS : E.obj S ⟶ Bse E := E.map (retr0 S)

/-! ### The rows -/

/-- The row map `Z_m → B` as `b ∘ π_P ∘ (level homeomorphism)`. -/
def rowMap (m : ℕ) : C((bar Yf E H.wh S).Level m, Bse E) :=
  (bP Yf E).comp ((IsGeneratedBy.homeomorph (X := tests.{u}) (Y := PE Yf E) : C(kify.{u} (PE Yf E), PE Yf E)).comp
    ((kifyMap.{u} (⟨fun z : Fobj Yf S × ((Fin m → GK Yf) × PE Yf E) => z.2.2,
        continuous_snd.comp continuous_snd⟩ : C(Fobj Yf S × ((Fin m → GK Yf) × PE Yf E), PE Yf E))).comp
      ⟨StableAdams.SimplicialSpaceRealization.BarLatch.levelKify (rightAct Yf S) (leftAct Yf E H.wh) m,
        (StableAdams.SimplicialSpaceRealization.BarLatch.levelKify (rightAct Yf S) (leftAct Yf E H.wh) m).continuous⟩))

theorem isSerre_rowMap (m : ℕ) : IsSerreFibration (rowMap H S m) := by
  have h1 := (isSerreFibration_kifyMap_iff.{u}
    (p := (⟨fun z : Fobj Yf S × ((Fin m → GK Yf) × PE Yf E) => z.2.2,
        continuous_snd.comp continuous_snd⟩ : C(Fobj Yf S × ((Fin m → GK Yf) × PE Yf E), PE Yf E)))).2
    (isSerreFibration_snd₂ (Fobj Yf S) (Fin m → GK Yf) (PE Yf E))
  have h2 := isSerreFibration_comp_homeo
    (StableAdams.SimplicialSpaceRealization.BarLatch.levelKify (rightAct Yf S) (leftAct Yf E H.wh) m) _ h1
  exact isSerreFibration_comp (isSerreFibration_comp h2
    (isSerreFibration_homeo (IsGeneratedBy.homeomorph (X := tests.{u}) (Y := PE Yf E)))) (isSerreFibration_bP H)

theorem zB_apply (m : ℕ) (F : (bar Yf E H.wh S).Level m) :
    zB (augS H S) (rhoS S) (op (SimplexCategory.mk m)) F =
      bP Yf E ((rightAct Yf S).ofLevel₂ (leftAct Yf E H.wh) F).2.2 := by
  change pr E S ((evAug Yf E H.wh S).app (op (SimplexCategory.mk m)) F) = _
  rw [evAug_ofLevel₂, pr_eval]
  rfl

theorem isSerre_row (q : SimplexCategoryᵒᵖ) : IsSerreFibration (zB (augS H S) (rhoS S) q).hom := by
  obtain ⟨⟨m⟩⟩ := q
  have e : (zB (augS H S) (rhoS S) (op (SimplexCategory.mk m))).hom = (rowMap H S m : C(_, _)) :=
    ContinuousMap.ext (zB_apply H S m)
  rw [e]
  exact isSerre_rowMap H S m

theorem ofLevel₂_injective {X G Y : Type u} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y]
    [Monoid G] (α : ContRightAction X G) (β : ContLeftAction G Y) {q : ℕ} {F F' : (α.twoSidedCat β).Level q}
    (h : α.ofLevel₂ β F = α.ofLevel₂ β F') : F = F' := by
  rw [← α.toLevel₂_ofLevel₂ β F, h, α.toLevel₂_ofLevel₂]

/-! ### The strict fibres -/

variable (b : Bse E)

/-- **The inclusion functor** `B(F(S), G, P_b) → B(F(S), G, P)`. -/
def inclFun : ContArrowFunctor (fibBar H S b) (bar Yf E H.wh S) where
  obMap o := show Fobj Yf S × PE Yf E from ((show Fobj Yf S × PFib H b from o).1, (show Fobj Yf S × PFib H b from o).2.1)
  morMap m := show Fobj Yf S × (GK Yf × PE Yf E) from ((show Fobj Yf S × (GK Yf × PFib H b) from m).1,
    (show Fobj Yf S × (GK Yf × PFib H b) from m).2.1, (show Fobj Yf S × (GK Yf × PFib H b) from m).2.2.1)
  continuous_obMap := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{u, u}
    (ContinuousMap.prodMap (ContinuousMap.id _) ⟨Subtype.val, continuous_subtype_val⟩)
  continuous_morMap := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{u, u}
    (ContinuousMap.prodMap (ContinuousMap.id _) (ContinuousMap.prodMap (ContinuousMap.id _)
      ⟨Subtype.val, continuous_subtype_val⟩))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

theorem ofLevel₂_inclFun {q : ℕ} (F : (fibBar H S b).Level q) :
    (rightAct Yf S).ofLevel₂ (leftAct Yf E H.wh) ((inclFun H S b).levelMap q F) =
      (((rightAct Yf S).ofLevel₂ (leftFib H b) F).1, ((rightAct Yf S).ofLevel₂ (leftFib H b) F).2.1,
        ((rightAct Yf S).ofLevel₂ (leftFib H b) F).2.2.1) := rfl

theorem zB_inclFun (m : ℕ) (F : (fibBar H S b).Level m) :
    zB (augS H S) (rhoS S) (op (SimplexCategory.mk m)) ((inclFun H S b).levelMap m F) = b := by
  rw [zB_apply, ofLevel₂_inclFun, ← bP_eq H]
  exact ((rightAct Yf S).ofLevel₂ (leftFib H b) F).2.2.2

theorem mem_PFib_of_zB (m : ℕ) (F : (bar Yf E H.wh S).Level m)
    (hF : zB (augS H S) (rhoS S) (op (SimplexCategory.mk m)) F = b) :
    (bQ Yf E).comp (rhoP H) ((rightAct Yf S).ofLevel₂ (leftAct Yf E H.wh) F).2.2 = b := by
  rw [bP_eq H]
  exact (zB_apply H S m F).symm.trans hF

/-- The forward level map `B(F(S), G, P_b)_m → (Z_m)_b`. -/
def fibFwd (m : ℕ) : C((fibBar H S b).Level m, (fibZ (augS H S) (rhoS S) b).obj (op (SimplexCategory.mk m))) :=
  ⟨fun F => ⟨(inclFun H S b).levelMap m F, zB_inclFun H S b m F⟩,
    ((inclFun H S b).continuous_levelMap _).subtype_mk _⟩

/-- The inverse level map, restricting the last coordinate to `P_b`. -/
def fibBwd (m : ℕ) : C((fibZ (augS H S) (rhoS S) b).obj (op (SimplexCategory.mk m)), (fibBar H S b).Level m) :=
  ⟨fun F => (rightAct Yf S).toLevel₂ (leftFib H b)
      (((rightAct Yf S).ofLevel₂ (leftAct Yf E H.wh) (show (bar Yf E H.wh S).Level m from F.1)).1,
        ((rightAct Yf S).ofLevel₂ (leftAct Yf E H.wh) (show (bar Yf E H.wh S).Level m from F.1)).2.1,
        ⟨((rightAct Yf S).ofLevel₂ (leftAct Yf E H.wh) (show (bar Yf E H.wh S).Level m from F.1)).2.2,
          mem_PFib_of_zB H S b m F.1 F.2⟩), by
    haveI := ((isCGWHSimplicial_fibZ (augS H S) (rhoS S)
      (StableAdams.SimplicialSpaceRealization.BarLatch.isCGWHSimplicial_nerve _) (H.wh (zero n)) b).cg (op (SimplexCategory.mk m)))
    refine ((rightAct Yf S).continuous_toLevel₂ (leftFib H b)).comp
      ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (Fobj Yf S × (Fin m → GK Yf) × PFib H b) _).1 ?_)
    have hc : Continuous fun F : (fibZ (augS H S) (rhoS S) b).obj (op (SimplexCategory.mk m)) =>
        (show Fobj Yf S × (Fin m → GK Yf) × PE Yf E from
          (rightAct Yf S).ofLevel₂ (leftAct Yf E H.wh) (show (bar Yf E H.wh S).Level m from F.1)) :=
      continuous_kspace_val.comp (((rightAct Yf S).continuous_ofLevel₂ (leftAct Yf E H.wh)).comp continuous_subtype_val)
    exact (continuous_fst.comp hc).prodMk ((continuous_fst.comp (continuous_snd.comp hc)).prodMk
      ((continuous_snd.comp (continuous_snd.comp hc)).subtype_mk _))⟩

/-- **The strict fibre is the fibre bar**, levelwise. -/
def fibHomeo (m : ℕ) : (fibBar H S b).Level m ≃ₜ (fibZ (augS H S) (rhoS S) b).obj (op (SimplexCategory.mk m)) where
  toFun := fibFwd H S b m
  invFun := fibBwd H S b m
  left_inv F := by
    apply ofLevel₂_injective (rightAct Yf S) (leftFib H b)
    change (rightAct Yf S).ofLevel₂ (leftFib H b) ((rightAct Yf S).toLevel₂ (leftFib H b) _) = _
    rw [(rightAct Yf S).ofLevel₂_toLevel₂]
    rfl
  right_inv F := by
    apply Subtype.ext
    apply ofLevel₂_injective (rightAct Yf S) (leftAct Yf E H.wh)
    change (rightAct Yf S).ofLevel₂ (leftAct Yf E H.wh)
      ((inclFun H S b).levelMap _ ((rightAct Yf S).toLevel₂ (leftFib H b) _)) = _
    rw [ofLevel₂_inclFun, (rightAct Yf S).ofLevel₂_toLevel₂]
  continuous_toFun := (fibFwd H S b m).continuous
  continuous_invFun := (fibBwd H S b m).continuous

/-- **`B(F(S), G, P_b) ≅ fibZ b`** as simplicial spaces. -/
def fibIso : (fibBar H S b).internalNerve ≅ fibZ (augS H S) (rhoS S) b :=
  NatIso.ofComponents (fun q => TopCat.isoOfHomeo (fibHomeo H S b q.unop.len)) fun θ => by
    ext F
    exact Subtype.ext rfl

theorem fibAug_fibIso (q : SimplexCategoryᵒᵖ) (F : (fibBar H S b).Level q.unop.len) :
    ((fibAug (augS H S) (rhoS S) b).app q ((fibIso H S b).hom.app q F)).1 = ((fibEv H S b).app q F).1 := rfl

/-- The identification `E(S)_b = fibT ρ b`. -/
def fibTHomeo : Fib E S b ≃ₜ fibT (rhoS S) b where
  toFun e := ⟨e.1, e.2⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The map `E(S)_b → fibT ρ b`. -/
def fibTMap : C(Fib E S b, fibT (rhoS S) b) := ⟨fun e => ⟨e.1, e.2⟩, continuous_subtype_val.subtype_mk _⟩

variable (hu : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} ({1} : Set (GK Yf)))
include hu

end StableAdams.ConnectiveComplexKTheory.Principalization
