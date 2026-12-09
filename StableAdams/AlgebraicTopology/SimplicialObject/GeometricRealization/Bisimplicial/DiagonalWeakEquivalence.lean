module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.LocalOnTarget
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.LevelwiseWeakInvariance
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.RowRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rowwise weak equivalences of bisimplicial sets give diagonal weak equivalences

For a map `φ : K ⟶ K'` of bisimplicial sets (`StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet`) such that every
row `φ_p : K_{p,•} ⟶ K'_{p,•}` is a weak equivalence of simplicial sets, the diagonal
`diag φ : diag K ⟶ diag K'` is a weak equivalence (`isWeak_diag_of_rowwise`).

The proof uses the following realization results:
* the row spaces `W_p = |K_{p,•}|` form a proper simplicial CGWH space (`isCGWHSimplicial_row`,
  `isProper_row`), so the levelwise weak equivalence `|φ_p|` realizes to a weak equivalence
  `Q W → Q W'` (`isWeak_map_of_levelwise`);
* `Q W ≃ₜ T K` (`qwHomeo`, natural) and `|diag K| ≃ₜ T K` (`dHomeo`, natural) conjugate it to
  `|diag φ|`.

No properness or separation hypothesis is placed on anything: the bisimplicial set is arbitrary.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace DiagonalWE

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-- Weak equivalences of simplicial sets are invariant under conjugation by isomorphisms. -/
lemma isWeak_of_iso_conj {A A' C C' : SSet.{u}} (g : A ⟶ C) (g' : A' ⟶ C') (e₁ : A' ≅ A)
    (e₂ : C' ≅ C) (h : e₁.hom ≫ g = g' ≫ e₂.hom) (hg : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g' := by
  refine LocalWeak.isWeak_of_conj (SSet.toTop.map g).hom (SSet.toTop.map g').hom
    (TopCat.homeoOfIso (SSet.toTop.mapIso e₁)) (TopCat.homeoOfIso (SSet.toTop.mapIso e₂))
    (fun x => ?_) hg
  have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h) x
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at this
  exact this.symm

/-- **From the row realization to the diagonal.** If the map of ordinary realizations of the row
spaces `Q |K_{p,•}| → Q |K'_{p,•}|` is a weak equivalence, so is `diag φ`. -/
theorem isWeak_diag_of_isWeak_Qmap {K K' : BisSet.{u}} (φ : K ⟶ K')
    (hQ : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (map (Functor.whiskerRight φ SSet.toTop))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map φ) := by
  have hT : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (Tmap φ) := by
    refine LocalWeak.isWeak_of_conj _ (Tmap φ) (qwHomeo K).symm (qwHomeo K').symm
      (fun y => ?_) hQ
    have := qwHomeo_natural φ ((qwHomeo K).symm y)
    rw [Homeomorph.apply_symm_apply] at this
    rw [← this, Homeomorph.symm_apply_apply]
  exact LocalWeak.isWeak_of_conj (Tmap φ) _ (dHomeo K) (dHomeo K')
    (fun x => dHomeo_natural φ x) hT

/-- **The diagonal lemma.** A rowwise weak equivalence of bisimplicial sets is a weak equivalence
on diagonals. -/
theorem isWeak_diag_of_rowwise {K K' : BisSet.{u}} (φ : K ⟶ K')
    (h : ∀ p, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (φ.app p)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map φ) :=
  isWeak_diag_of_isWeak_Qmap φ (isWeak_map_of_levelwise _ (isCGWHSimplicial_row K)
    (isCGWHSimplicial_row K') (isProper_row K) (isProper_row K') fun n => h n)

/-- The diagonal of the transpose. -/
def diagFlipIso (K : BisSet.{u}) : diag.obj K.flip ≅ diag.obj K :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    change ((K.obj k).map θ ≫ (K.map θ).app k') ≫ 𝟙 _ = 𝟙 _ ≫ ((K.map θ).app k ≫ (K.obj k').map θ)
    rw [Category.comp_id, Category.id_comp]
    exact (K.map θ).naturality θ)

/-- **The diagonal lemma, columnwise.** A columnwise weak equivalence of bisimplicial sets is a
weak equivalence on diagonals. -/
theorem isWeak_diag_of_colwise {K K' : BisSet.{u}} (φ : K ⟶ K')
    (h : ∀ l, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (((flipFunctor _ _ _).map φ).app l)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map φ) :=
  isWeak_of_iso_conj (diag.map ((flipFunctor _ _ _).map φ)) (diag.map φ) (diagFlipIso K).symm
    (diagFlipIso K').symm (by ext k x; rfl) (isWeak_diag_of_rowwise _ h)

end DiagonalWE

end StableAdams.EtaleHomotopyType
