module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak invariance of simplicial two-sided Grothendieck constructions

Let `C, D` be simplicial categories with
the same object set `O` (`TwoSidedGrothendieckInvariance.FixedObj.SCat O`) and `f : C → D` identity on `O` and weak on
every hom simplicial set. Let `F_k : C_kᵒᵖ ⥤ Cat`, `G_k : C_k ⥤ Cat` (and `F', G'` over `D`) have
strict simplicial transitions commuting with their actions, and let action- and
transition-compatible maps `F_k(z) → F'_k(z)`, `G_k(z) → G'_k(z)` be weak on the diagonals of their
ordinary nerves for every `z`. Then the induced map
`diag_{p,k} N_p Gr_{C_k}(F_k, G_k) ⟶ diag_{p,k} N_p Gr_{D_k}(F'_k, G'_k)` is weak
(`simplicial_two_sided_grothendieck_invariance`). No model structure on the degree categories is
used.

Proof: the natural two-sided comparison
`χ : diag E(F_k, G_k) ⟶ N Gr(F_k, G_k)` (`ReducedSuspensionCWStructure.TwoSided.familyChi`) has weak further diagonal
and commutes with the induced map; so it suffices to treat the three-variable bar. Exchanging the
internal degree with the bar degree (`diag₃FlipIso`, `diag₃_weak_of_flip`), it suffices that
for each bar degree `n` the partial diagonal in nerve width and internal degree is weak; it is
literally the column `Col C n (diag N F) (diag N G)`
(`∐_{z₀ → ⋯ → z_n} diag N F(z_n) × C(z₀,z₁) × ⋯ × diag N G(z₀)`), whose map is weak by
`colMap_weak` (finite products and arbitrary coproducts of weak maps).
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.Diagonal

/-- The two-sided bar as a functor `TSData ⥤ bisimplicial sets`. -/
def barBis : TSData.{w} ⥤ BisSet.{w} where
  obj D := bar D.F D.G
  map f := barMap f.v f.φ f.ψ
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Exchanging two indices of a trisimplicial set -/

/-- `diag₃ T ≅ diag₃ T.flip` (identity components). -/
noncomputable def diag₃FlipIso (T : TrisSet.{w}) : diag₃.obj T ≅ diag₃.obj T.flip :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro k k' θ
    change ((((T.map θ).app k).app k ≫ ((T.obj k').map θ).app k) ≫ ((T.obj k').obj k').map θ) ≫ 𝟙 _ =
      𝟙 _ ≫ ((((T.obj k).map θ).app k ≫ ((T.map θ).app k').app k) ≫ ((T.obj k').obj k').map θ)
    rw [Category.comp_id, Category.id_comp]
    congr 1
    exact (NatTrans.congr_app ((T.map θ).naturality θ) k).symm)

/-- **Iterated invariance with the two outer indices exchanged**. -/
theorem diag₃_weak_of_flip {T T' : TrisSet.{w}} (g : T ⟶ T')
    (hg : ∀ n, SSetW.IsWeakEquivalence (diag.map (((flipFunctor _ _ _).map g).app n))) :
    SSetW.IsWeakEquivalence (diag₃.map g) := by
  refine weak_of_conj (diag₃FlipIso T) (diag₃FlipIso T') ?_
    (diag₃_weakEquivalence_of_diag ((flipFunctor _ _ _).map g) hg)
  ext k x
  rfl

/-! ### The main theorem -/

variable {O : Type w} {C D : SCat O} {F : FCoeff C} {G : GCoeff C} {F' : FCoeff D}
  {G' : GCoeff D}

/-- The bar column at bar degree `n` is literally `Col C n (diag N F) (diag N G)`. -/
noncomputable def colIso (F : FCoeff C) (G : GCoeff C) (n : SimplexCategoryᵒᵖ) :
    diag.obj ((family C F G ⋙ barBis).flip.obj n) ≅
      Col C n.unop.len (fun z => diag.obj (NF F z)) (fun z => diag.obj (NG G z)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- **Weak invariance of simplicial two-sided Grothendieck constructions.** -/
theorem simplicial_two_sided_grothendieck_invariance (f : SFun C D) (mF : FMap f F F')
    (mG : GMap f G G') (hU : ∀ a b : O, SSetW.IsWeakEquivalence (f.app a b))
    (hF : ∀ z : O, SSetW.IsWeakEquivalence (diag.map (NFmap mF z)))
    (hG : ∀ z : O, SSetW.IsWeakEquivalence (diag.map (NGmap mG z))) :
    SSetW.IsWeakEquivalence
      (diag.map (Functor.whiskerRight (familyHom f mF mG) nerveQFunctor.{w})) := by
  have hbar : SSetW.IsWeakEquivalence
      (diag.map (Functor.whiskerRight (familyHom f mF mG) barFunctor.{w})) := by
    change SSetW.IsWeakEquivalence (diag₃.map (Functor.whiskerRight (familyHom f mF mG) barBis))
    refine diag₃_weak_of_flip _ fun n => ?_
    exact weak_of_conj (colIso F G n) (colIso F' G' n) rfl
      (colMap_weak f hU n.unop.len _ _ hF hG)
  have hsq : Functor.whiskerRight (familyHom f mF mG) barFunctor ≫ familyChi (family D F' G') =
      familyChi (family C F G) ≫ Functor.whiskerRight (familyHom f mF mG) nerveQFunctor := by
    ext1 k
    exact chiNat.naturality ((familyHom f mF mG).app k)
  have h := congrArg diag.map hsq
  rw [diag.map_comp, diag.map_comp] at h
  have hc : SSetW.IsWeakEquivalence (diag.map (familyChi (family C F G)) ≫
      diag.map (Functor.whiskerRight (familyHom f mF mG) nerveQFunctor)) := by
    rw [← h]
    exact hbar.comp (familyChi_diag_weak _)
  exact SSetW.IsWeakEquivalence.of_comp_right (familyChi_diag_weak _) hc

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
