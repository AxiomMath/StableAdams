module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.NerveLevels
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomologyInvariance
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of action bars

A continuous map `f : X → Y` equivariant along a continuous homomorphism `φ : G →* H` induces a
continuous internal functor `X ⋊ G ⟶ Y ⋊ H` (`actHomFunctor`), hence a map of selected bars
`B(G, X) ⟶ B(H, Y)`.  If `φ = id` and `f` is a homotopy equivalence of spaces (not necessarily
equivariantly), every nerve level `X × Gᵖ → Y × Gᵖ` is a homotopy equivalence, so the induced map
of bars is a rational homology isomorphism (`quasiIso_actMap_of_homotopyEquiv`).
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification Opposite ContinuousMap
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (α : ContRightAction X G) (β : ContRightAction Y H)

/-- The internal functor `X ⋊ G ⟶ Y ⋊ H` induced by an equivariant pair `(f, φ)`. -/
def actHomFunctor (f : X → Y) (hf : Continuous f) (φ : G →* H) (hφ : Continuous φ)
    (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) :
    ContArrowFunctor α.actionCat β.actionCat where
  obMap := f
  morMap p := show Y × H from (f (show X × G from p).1, φ (show X × G from p).2)
  continuous_obMap := hf
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (X × G)) (Y × H) _).1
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

theorem ofLevel_actHomFunctor_levelMap (f : X → Y) (hf : Continuous f) (φ : G →* H)
    (hφ : Continuous φ) (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) {p : ℕ}
    (F : α.actionCat.Level p) :
    β.ofLevel ((actHomFunctor α β f hf φ hφ hfφ).levelMap p F) =
      (f (α.ofLevel F).1, fun i => φ ((α.ofLevel F).2 i)) := rfl

/-- The map of selected bars induced by an equivariant pair. -/
abbrev actMap (f : X → Y) (hf : Continuous f) (φ : G →* H) (hφ : Continuous φ)
    (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) :
    α.actionCat.singNerve ⟶ β.actionCat.singNerve :=
  (actHomFunctor α β f hf φ hφ hfφ).singNerveMap

section HomotopyInvariance

variable (γ : ContRightAction Y G)

/-- The level homotopy equivalence `X ×_k Gᵖ ≃ₕ Y ×_k Gᵖ` induced by `e : X ≃ₕ Y`. -/
def actLevelHomotopyEquiv (e : X ≃ₕ Y) (p : ℕ)
    [UCompactlyGeneratedSpace.{0} (X × (Fin p → G))]
    [UCompactlyGeneratedSpace.{0} (Y × (Fin p → G))] :
    ContinuousMap.HomotopyEquiv (α.actionCat.internalNerve.obj (op ⦋p⦌)) (γ.actionCat.internalNerve.obj (op ⦋p⦌)) :=
  ((α.levelHomeomorph p).trans (kspaceHomeomorph _)).toHomotopyEquiv.trans
    ((e.prodCongr (ContinuousMap.HomotopyEquiv.refl _)).trans
      ((γ.levelHomeomorph p).trans (kspaceHomeomorph _)).symm.toHomotopyEquiv)

theorem actLevelHomotopyEquiv_apply (f : X → Y) (hf : Continuous f)
    (hfφ : ∀ x g, f (α.act x g) = γ.act (f x) g) (e : X ≃ₕ Y) (he : ∀ x, e x = f x) (p : ℕ)
    [UCompactlyGeneratedSpace.{0} (X × (Fin p → G))]
    [UCompactlyGeneratedSpace.{0} (Y × (Fin p → G))] :
    ⇑(actLevelHomotopyEquiv α γ e p).toFun =
      ⇑((actHomFunctor α γ f hf (MonoidHom.id G) continuous_id hfφ).nerveMap.app (op ⦋p⦌)) := by
  funext F
  apply (γ.levelHomeomorph p).injective
  change γ.ofLevel (γ.toLevel (e (α.ofLevel F).1, (α.ofLevel F).2)) =
    γ.ofLevel ((actHomFunctor α γ f hf (MonoidHom.id G) continuous_id hfφ).levelMap p F)
  rw [γ.ofLevel_toLevel]
  exact Prod.ext (he _) rfl

/-- **Homotopy invariance of action bars in the space.** If `f : X → Y` is `G`-equivariant and a
homotopy equivalence of spaces, then `B(G, X) ⟶ B(G, Y)` is a rational homology isomorphism. -/
theorem quasiIso_actMap_of_homotopyEquiv (f : X → Y) (hf : Continuous f)
    (hfφ : ∀ x g, f (α.act x g) = γ.act (f x) g) (e : X ≃ₕ Y) (he : ∀ x, e x = f x)
    [∀ p, UCompactlyGeneratedSpace.{0} (X × (Fin p → G))]
    [∀ p, UCompactlyGeneratedSpace.{0} (Y × (Fin p → G))] :
    QuasiIso (SSet.chainComplexMap (actMap α γ f hf (MonoidHom.id G) continuous_id hfφ) ratCoeff) :=
  quasiIso_singNerveMap_of_level_homotopyEquiv' _ (fun p => actLevelHomotopyEquiv α γ e p)
    (fun p => actLevelHomotopyEquiv_apply α γ f hf hfφ e he p)

end HomotopyInvariance

end StableAdams.ConnectiveComplexKTheory
