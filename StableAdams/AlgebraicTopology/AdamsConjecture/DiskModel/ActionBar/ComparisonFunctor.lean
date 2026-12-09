module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLCoordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.NormalizerFactor
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.PointedLabels
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Hypotheses
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.RigidRetraction
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized rigid actions and the E-side comparison coordinates

* `actHomFunctorM` (generic): `actHomFunctor` for monoid labels (the realized rigid label objects
  `MP = G^J ×_k G_J^+` are monoids, so the group-only `actMap` does not apply);
* `actDR`: for every section `(I, S)`, the actual realized rigid action of `(D, GL)` (the action
  whose internal nerve is `glNerve`);
* `fib_actS` (generic): the realized rigid action in coordinates is `gAct`;
* E side: `obE`, `labE` (`nG`), `continuous_obE`, `continuous_nG`, `continuous_labE`, `obER`,
  `actER`: the coordinate objects and labels of `(E, N)` (the action of `enNerve`), with values in
  the singleton family `rigidFam n (Iv I) (Sv S)`, through `h_E = h_D ∘ τ̃` (`sphE`) and the literal
  `τ̃` labels.
-/

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

section generic

variable {G H : Type} [Monoid G] [TopologicalSpace G] [Monoid H] [TopologicalSpace H]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (α : ContRightAction X G) (β : ContRightAction Y H)

/-- The internal functor `X ⋊ G ⟶ Y ⋊ H` of an equivariant pair, for monoid labels (generic;
`actHomFunctor` with `Monoid` in place of `Group`, same formulas). -/
def actHomFunctorM (f : X → Y) (hf : Continuous f) (φ : G →* H) (hφ : Continuous φ)
    (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) :
    ContArrowFunctor α.actionCat β.actionCat where
  obMap := f
  morMap p := show Y × H from (f (show X × G from p).1, φ (show X × G from p).2)
  continuous_obMap := hf
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (StableAdams.SectionedFibrationClassification.KSpace (X × G)) (Y × H) _).1
      ((hf.comp (continuous_fst.comp continuous_kspace_val)).prodMk
        (hφ.comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap p := (hfφ _ _).symm
  morMap_ident x := by
    change (show Y × H from (f x, φ 1)) = show Y × H from (f x, 1)
    rw [map_one]
  morMap_comp p q _ := by
    change (show Y × H from (f (show X × G from p).1,
      φ ((show X × G from p).2 * (show X × G from q).2))) =
      show Y × H from (f (show X × G from p).1,
        φ (show X × G from p).2 * φ (show X × G from q).2)
    rw [map_mul]

end generic

variable {n : ℕ}

/-- The actual realized rigid action of `(D, GL)` at `(I, S)` (the action whose internal nerve is `glNerve`). -/
abbrev actDR (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n) :
    ContRightAction (OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier))) (MPD I) :=
  realActS dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _) StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels
    (up (nz S.carrier)) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedDGL n _)
    (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedDGL n _)

variable (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- Generic: the realized rigid action in coordinates is the coordinate action `gAct`. -/
lemma fib_actS {P : GradedPermCat (Over SpecC)} (B : StableAdams.AlgebraicPermutativeCategories.BlockPres P) (hG : StableAdams.AlgebraicPermutativeCategories.GroupConds P)
    {m : ℕ} (J : Fin m → ℕ) [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
    [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
    (hpt : PointedLabels (B.RR hG)) (T : RigidSubset (Fin (m + 1)) 0) (y : OIQS B hG J T) (g : MJ B hG J) :
    fibSHomeo B hG J T (actS B hG J hpt T y g) = gAct (B.RR hG) m (gradeOf J) T hpt (fibSHomeo B hG J T y) g := by
  rw [actS, Homeomorph.apply_symm_apply]

/-! ### The `(E, N)` side -/

/-- The realized `(E, N)` data. -/
abbrev PE : StableAdams.SectionedFibrationClassification.GradedTPC.{0} := enBlock.RR enGroupConds

/-- The coordinate rigid locus of the E-side section `(I, S)`. -/
abbrev YSE : Type := YS PE n (gradeOf (vecI I)) (up (nz S.carrier))

/-- The coordinate labels of the E-side section. -/
abbrev MPE : Type := MP PE n (gradeOf (vecI I))

lemma memE (y : YSE I S) (t : Fin n) :
    sphE (Iv I t) (yx PE n _ (show {y // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).1 (eSucc n t)) ∈
      sphSet (Iv I t) (decide (t ∈ Sv S)) := by
  by_cases h : t ∈ Sv S
  · rw [decide_eq_true h]; exact Set.mem_univ _
  · rw [decide_eq_false h]
    have hy := (show {y // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).2 (eSucc n t)
      (fun h' => h (succ_mem_up.1 h'))
    rw [hy]
    exact sphE_ptR _

/-- **The E-side coordinate objects** `(x, h) ↦ (h_E (x_t))_t = (h_D (τ̃ x_t))_t`. -/
def obE (y : YSE I S) : ∀ t, (rigidFam n (Iv I) (Sv S)).X t :=
  fun t => ⟨_, memE I S y t⟩

/-- **The E-side coordinate labels** `(g, k) ↦ (nG (g_t))_t ∈ N^I` (through the literal `τ̃` labels). -/
def labE : MPE I →* ∀ t, (rigidFam n (Iv I) (Sv S)).H t where
  toFun m t := nG (Iv I t) ((show ∀ s, PE.G (gradeOf (vecI I) s) from (show _ × _ from m).1) (eSucc n t))
  map_one' := funext fun t => map_one (nG (Iv I t))
  map_mul' _ _ := funext fun t => map_mul (nG (Iv I t)) _ _

theorem continuous_obE : Continuous (obE I S) :=
  continuous_pi fun t => ((sphE (Iv I t)).continuous.comp ((continuous_kpi_apply (eSucc n t)).comp
    (continuous_kprod_fst.comp (continuous_subtype_val.comp continuous_kspace_val)))).subtype_mk _

theorem continuous_nG (i : ℕ) : Continuous (nG i) :=
  Continuous.subtype_mk ((continuous_glG i).comp (continuous_fGAn (sphereTauHom SpecC) i)) _

theorem continuous_labE : Continuous (labE I S) :=
  continuous_pi fun t => (continuous_nG (Iv I t)).comp ((continuous_kpi_apply (eSucc n t)).comp continuous_kprod_fst)

/-- The E-side objects on the realized rigid locus. -/
def obER (y : OIQS enBlock enGroupConds (vecI I) (up (nz S.carrier))) : ∀ t, (rigidFam n (Iv I) (Sv S)).X t :=
  obE I S (fibSHomeo enBlock enGroupConds (vecI I) (up (nz S.carrier)) y)

/-- The actual realized rigid action of `(E, N)` at `(I, S)` (the action whose internal nerve is `enNerve`). -/
abbrev actER : ContRightAction (OIQS enBlock enGroupConds (vecI I) (up (nz S.carrier))) (MPE I) :=
  realActS enBlock enGroupConds (vecI I) (fun _ _ => realizedEN_vui _)
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedEN_pointedLabels
    (up (nz S.carrier)) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedEN n _)
    (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedEN n _)

end StableAdams.ArithmeticFractureSquare.DiskSphere
