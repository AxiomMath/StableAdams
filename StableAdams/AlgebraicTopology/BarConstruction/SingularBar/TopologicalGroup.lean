module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ActionNerve
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
public import Aesop.BuiltinRules
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular bar of a topological group and its functoriality

For a sequential Hausdorff topological group `G` (so CGWH), the group-only bar `N_•(*, G)` is the
nerve of the action category of the trivial action of `G` on a point, built from
`StableAdams.SectionedFibrationClassification.ContRightAction.actionCat`, and `B_sing G = diag Sing N_•(*, G)` is its singular
nerve. A continuous homomorphism induces a continuous internal functor and hence a map of singular
bars; this is functorial, so strictly commuting squares of continuous homomorphisms give strictly
commuting squares of bar maps.
-/

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory

open CategoryTheory StableAdams.SectionedFibrationClassification TopologicalSpace

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

theorem isWeakHausdorff_of_t2 (X : Type u) [TopologicalSpace X] [T2Space X] :
    IsWeakHausdorff X := fun _ f => (isCompact_range f.continuous).isClosed

/-- The trivial right action of `G` on a point, as CGWH action data. -/
def pointAction : ContRightAction PUnit.{u + 1} G where
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul :=
    (continuous_fst.mul continuous_snd).comp (continuous_kspace_val (Y := G × G))
  continuous_act := continuous_const

/-- The one-object internal category with arrows `G`, whose nerve is `N_•(*, G)`. -/
def barCat : ContArrowCat.{u} := (pointAction G).actionCat

/-- The singular bar `B_sing G = diag Sing N_•(*, G)`. -/
def singBar : SSet.{u} := (barCat G).singNerve

variable {G}
variable {H K : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [SequentialSpace K]
  [T2Space K]

/-- The continuous internal functor induced by a continuous homomorphism. -/
def barFunctor (f : H →* G) (hf : Continuous f) : ContArrowFunctor (barCat H) (barCat G) where
  obMap x := x
  morMap p := show PUnit × G from ((show PUnit × H from p).1, f (show PUnit × H from p).2)
  continuous_obMap := continuous_id
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (PUnit.{u + 1} × H)) (PUnit × G) _).1
      ((continuous_fst.comp continuous_kspace_val).prodMk
        (hf.comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := by
    change ((a, f 1) : PUnit × G) = (a, 1)
    rw [map_one]
    rfl
  morMap_comp p q _ := by
    change (((show PUnit × H from p).1, f ((show PUnit × H from p).2 * (show PUnit × H from q).2)) :
      PUnit × G) = ((show PUnit × H from p).1, f (show PUnit × H from p).2 *
        f (show PUnit × H from q).2)
    rw [map_mul]

/-- The singular-bar map induced by a continuous homomorphism. -/
def singBarMap (f : H →* G) (hf : Continuous f) : singBar H ⟶ singBar G :=
  (barFunctor f hf).singNerveMap

theorem barFunctor_id :
    barFunctor (MonoidHom.id G) continuous_id = ContArrowFunctor.id (barCat G) := rfl

theorem barFunctor_comp (f : H →* G) (hf : Continuous f) (g : G →* K) (hg : Continuous g) :
    barFunctor (g.comp f) (hg.comp hf) = (barFunctor f hf).comp (barFunctor g hg) := rfl

theorem singBarMap_id : singBarMap (MonoidHom.id G) continuous_id = 𝟙 (singBar G) := by
  rw [singBarMap, barFunctor_id, ContArrowFunctor.singNerveMap_id]; rfl

theorem singBarMap_comp (f : H →* G) (hf : Continuous f) (g : G →* K) (hg : Continuous g) :
    singBarMap (g.comp f) (hg.comp hf) = singBarMap f hf ≫ singBarMap g hg := by
  rw [singBarMap, barFunctor_comp, ContArrowFunctor.singNerveMap_comp]; rfl

/-- Bar maps depend only on the homomorphism. -/
theorem singBarMap_congr {f f' : H →* G} (h : f = f') (hf : Continuous f) (hf' : Continuous f') :
    singBarMap f hf = singBarMap f' hf' := by subst h; rfl

/-- A strictly commuting square of continuous homomorphisms gives a strictly commuting square of
singular-bar maps. -/
theorem singBarMap_square {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [SequentialSpace L] [T2Space L] {f₁ : H →* G} {g₁ : G →* K} {f₂ : H →* L} {g₂ : L →* K}
    (hf₁ : Continuous f₁) (hg₁ : Continuous g₁) (hf₂ : Continuous f₂) (hg₂ : Continuous g₂)
    (h : g₁.comp f₁ = g₂.comp f₂) :
    singBarMap f₁ hf₁ ≫ singBarMap g₁ hg₁ = singBarMap f₂ hf₂ ≫ singBarMap g₂ hg₂ := by
  rw [← singBarMap_comp, ← singBarMap_comp]
  exact singBarMap_congr h _ _

end StableAdams.ConnectiveComplexKTheory
