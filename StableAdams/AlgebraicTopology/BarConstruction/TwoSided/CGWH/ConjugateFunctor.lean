module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ConjugationTransformation
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.FamilyHomotopy
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.NerveLevels
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Conjugated functors into an action category, and conjugated families

For a continuous right action `β` of a topological group `H` on `Y`, a continuous internal functor
`G' : C → Y ⋊ H` and a continuous label map `a : C₀ → H`:

* `caf_ext`: continuous internal functors are determined by their object and arrow maps;
* **`conjFun G' a`**: the conjugate functor `c ↦ G'(c) · a(c)⁻¹`, `f ↦ a(src f) · lab G'(f) · a(tgt f)⁻¹`;
* **`conjFun_eq`**: any `F` with `F(c) · a(c) = G'(c)` and `lab F(f) · a(tgt f) = a(src f) · lab G'(f)` *is*
  `conjFun G' a`;
* `conjTrans G' a`: the conjugation transformation `conjFun G' a ⇒ G'`.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.ContArrowFunctor

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

theorem caf_ext {A B : ContArrowCat.{0}} {F G : ContArrowFunctor A B} (h1 : F.obMap = G.obMap)
    (h2 : F.morMap = G.morMap) : F = G := by
  cases F; cases G; cases h1; cases h2; rfl

variable {C : ContArrowCat.{0}} {Y H : Type} [TopologicalSpace Y] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (β : ContRightAction Y H)

omit [IsTopologicalGroup H] in
theorem continuous_toActMor (u : C.Mor → Y) (hu : Continuous u) (l : C.Mor → H) (hl : Continuous l) :
    Continuous fun f => (show β.actionCat.Mor from (u f, l f)) := by
  have := C.cgMor
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff C.Mor (Y × H) _).1 (hu.prodMk hl)

omit [IsTopologicalGroup H] in
theorem continuous_lab : Continuous (lab β) := continuous_snd.comp continuous_kspace_val

/-- **The conjugate functor** `c ↦ G'(c) · a(c)⁻¹`. -/
def conjFun (G' : ContArrowFunctor C β.actionCat) (a : C.Ob → H) (ha : Continuous a) :
    ContArrowFunctor C β.actionCat where
  obMap c := β.act (G'.obMap c) (a c)⁻¹
  morMap f := show Y × H from (β.act (G'.obMap (C.src f)) (a (C.src f))⁻¹,
    a (C.src f) * lab β (G'.morMap f) * (a (C.tgt f))⁻¹)
  continuous_obMap := by
    have := C.cgOb
    exact β.continuous_act.comp ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff C.Ob (Y × H) _).1
      (G'.continuous_obMap.prodMk ha.inv))
  continuous_morMap := by
    refine continuous_toActMor β _ ?_ _ ?_
    · have := C.cgMor
      exact β.continuous_act.comp ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff C.Mor (Y × H) _).1
        ((G'.continuous_obMap.comp C.continuous_src).prodMk (ha.comp C.continuous_src).inv))
    · exact ((ha.comp C.continuous_src).mul ((continuous_lab β).comp G'.continuous_morMap)).mul
        (ha.comp C.continuous_tgt).inv
  src_morMap _ := rfl
  tgt_morMap f := by
    have hy : β.act (G'.obMap (C.src f)) (lab β (G'.morMap f)) = G'.obMap (C.tgt f) := by
      rw [← G'.tgt_morMap f, ← G'.src_morMap f]; rfl
    change β.act (β.act (G'.obMap (C.src f)) (a (C.src f))⁻¹)
        (a (C.src f) * lab β (G'.morMap f) * (a (C.tgt f))⁻¹) = β.act (G'.obMap (C.tgt f)) (a (C.tgt f))⁻¹
    rw [← hy]
    erw [← β.act_mul, ← β.act_mul]
    congr 1
    group
  morMap_ident c := by
    refine Prod.ext ?_ ?_
    · change β.act (G'.obMap (C.src (C.ident c))) (a (C.src (C.ident c)))⁻¹ = β.act (G'.obMap c) (a c)⁻¹
      rw [C.src_ident]
    · change a (C.src (C.ident c)) * lab β (G'.morMap (C.ident c)) * (a (C.tgt (C.ident c)))⁻¹ = 1
      rw [G'.morMap_ident, C.src_ident, C.tgt_ident]
      change a c * 1 * (a c)⁻¹ = 1
      group
  morMap_comp f g h := by
    refine Prod.ext ?_ ?_
    · change β.act (G'.obMap (C.src (C.comp f g h))) (a (C.src (C.comp f g h)))⁻¹ =
        β.act (G'.obMap (C.src f)) (a (C.src f))⁻¹
      rw [C.src_comp]
    · change a (C.src (C.comp f g h)) * lab β (G'.morMap (C.comp f g h)) * (a (C.tgt (C.comp f g h)))⁻¹ =
        (a (C.src f) * lab β (G'.morMap f) * (a (C.tgt f))⁻¹) *
          (a (C.src g) * lab β (G'.morMap g) * (a (C.tgt g))⁻¹)
      rw [G'.morMap_comp f g h, C.src_comp, C.tgt_comp]
      change _ * (lab β (G'.morMap f) * lab β (G'.morMap g)) * _ = _
      rw [show a (C.tgt f) = a (C.src g) from congrArg a h]
      group

/-- **A functor satisfying the conjugation conditions is the conjugate functor.** -/
theorem conjFun_eq (F G' : ContArrowFunctor C β.actionCat) (a : C.Ob → H) (ha : Continuous a)
    (hobj : ∀ c, β.act (F.obMap c) (a c) = G'.obMap c)
    (hmor : ∀ f : C.Mor, lab β (F.morMap f) * a (C.tgt f) = a (C.src f) * lab β (G'.morMap f)) :
    conjFun β G' a ha = F := by
  have ho : ∀ c, β.act (G'.obMap c) (a c)⁻¹ = F.obMap c := fun c => by
    rw [← hobj c]
    erw [← β.act_mul, mul_inv_cancel, β.act_one]
  refine caf_ext (funext ho) (funext fun f => ?_)
  change (show Y × H from (β.act (G'.obMap (C.src f)) (a (C.src f))⁻¹,
    a (C.src f) * lab β (G'.morMap f) * (a (C.tgt f))⁻¹)) = F.morMap f
  have hl : a (C.src f) * lab β (G'.morMap f) * (a (C.tgt f))⁻¹ = lab β (F.morMap f) := by
    rw [← hmor f, mul_inv_cancel_right]
  rw [ho, hl]
  exact Prod.ext (F.src_morMap f).symm rfl

/-- The conjugation transformation `conjFun G' a ⇒ G'`. -/
def conjTrans (G' : ContArrowFunctor C β.actionCat) (a : C.Ob → H) (ha : Continuous a) :
    ContNatTrans (conjFun β G' a ha) G' :=
  conjNatTrans β (conjFun β G' a ha) G' a ha
    (fun c => by
      change β.act (β.act (G'.obMap c) (a c)⁻¹) (a c) = _
      erw [← β.act_mul, inv_mul_cancel, β.act_one])
    (fun f => by
      change a (C.src f) * lab β (G'.morMap f) * (a (C.tgt f))⁻¹ * a (C.tgt f) = _
      rw [inv_mul_cancel_right])

omit [IsTopologicalGroup H] in
/-- Continuity into the arrows of an action category whose underlying product is compactly generated. -/
theorem continuous_toActMorCG [UCompactlyGeneratedSpace.{0} (Y × H)] {T : Type} [TopologicalSpace T]
    {φ : T → β.actionCat.Mor} (hφ : Continuous fun t => (show Y × H from φ t)) : Continuous φ :=
  (StableAdams.ConnectiveComplexKTheory.kspaceHomeomorph (Y × H)).symm.continuous.comp hφ

/-- **The conjugated family.** For a jointly continuous family `G t` and a fixed continuous `a`, the family
`conjTrans (G t) a : conjFun (G t) a ⇒ G t` is jointly continuous. -/
theorem famNatCont_conj [UCompactlyGeneratedSpace.{0} (Y × H)] (G : unitInterval → ContArrowFunctor C β.actionCat)
    (a : C.Ob → H) (ha : Continuous a)
    (hGob : Continuous fun p : unitInterval × C.Ob => (G p.1).obMap p.2)
    (hGmor : Continuous fun p : unitInterval × C.Mor => (show Y × H from (G p.1).morMap p.2)) :
    FamNatCont (fun t => conjFun β (G t) a ha) G (fun t => conjTrans β (G t) a ha) where
  hFob := β.continuous_act.comp ((StableAdams.ConnectiveComplexKTheory.kspaceHomeomorph (Y × H)).symm.continuous.comp
    (hGob.prodMk (ha.comp continuous_snd).inv))
  hFmor := by
    refine continuous_toActMorCG β (Continuous.prodMk ?_ ?_)
    · exact β.continuous_act.comp ((StableAdams.ConnectiveComplexKTheory.kspaceHomeomorph (Y × H)).symm.continuous.comp
        ((hGob.comp (continuous_fst.prodMk (C.continuous_src.comp continuous_snd))).prodMk
          (ha.comp (C.continuous_src.comp continuous_snd)).inv))
    · exact ((ha.comp (C.continuous_src.comp continuous_snd)).mul (continuous_snd.comp hGmor)).mul
        (ha.comp (C.continuous_tgt.comp continuous_snd)).inv
  hGob := hGob
  hGmor := continuous_toActMorCG β hGmor
  happ := by
    refine continuous_toActMorCG β (Continuous.prodMk ?_ (ha.comp continuous_snd))
    exact β.continuous_act.comp ((StableAdams.ConnectiveComplexKTheory.kspaceHomeomorph (Y × H)).symm.continuous.comp
      (hGob.prodMk (ha.comp continuous_snd).inv))

end StableAdams.SectionedFibrationClassification.FracQ
