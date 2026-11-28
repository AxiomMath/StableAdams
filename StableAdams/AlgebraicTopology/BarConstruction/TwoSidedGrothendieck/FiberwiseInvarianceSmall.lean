module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibrewise invariance of two-sided Grothendieck constructions over a fixed base

Coefficient weak invariance of the nerve/bar comparison, ordinary case: for a small category
`W` and strict coefficient maps `φ : F ⟶ F'`, `ψ : G ⟶ G'` over the identity of `W` whose
functors are weak on nerves fibrewise, the change-of-coefficient functor
`qMap (𝟭 W) φ ψ : 𝒬(F, W, G) ⥤ 𝒬(F', W, G')` is weak on nerves (`weak_qMap_id`).

Proof: `χ` is natural (`TwoSidedNerveBarComparison.TwoSidedBar.chi_natural`) and weak (`chi_weak`); the bar map is
in each bar degree a coproduct over chains of products of the fibrewise nerve maps
(`colIso`), hence weak, and diagonal invariance concludes.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.GrOne

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

variable {W : Type w} [SmallCategory W] (F : Wᵒᵖ ⥤ Cat.{w, w}) (G : W ⥤ Cat.{w, w})

/-- The summands of a bar column. -/
abbrev colX (n : ℕ) (σ : ComposableArrows W n) : SSet.{w} :=
  nerve (F.obj (op (σ.obj (Fin.last n)))) ⊗ nerve (G.obj (σ.obj 0))

/-- A bar column as an explicit coproduct of products. -/
def colHom (n : ℕ) : barCol F G n ⟶ SigmaSS (colX F G n) where
  app _ := TypeCat.ofHom fun e => ⟨e.1, (e.2.1, e.2.2)⟩
  naturality _ _ _ := rfl

instance colHom_isIso (n : ℕ) : IsIso (colHom F G n) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun k => ?_
  refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2 ⟨fun e =>
    (⟨e.1, e.2.1, e.2.2⟩ : E F G n k.unop.len), ?_, ?_⟩)
  · rintro ⟨σ, a, b⟩; rfl
  · rintro ⟨σ, a, b⟩; rfl

variable {F G} {F' : Wᵒᵖ ⥤ Cat.{w, w}} {G' : W ⥤ Cat.{w, w}}
  (φ : F ⟶ (𝟭 W).op ⋙ F') (ψ : G ⟶ 𝟭 W ⋙ G')

/-- **Fibrewise invariance over a fixed base.** -/
theorem weak_qMap_id (hφ : ∀ w : W, SSetW.IsWeakEquivalence (nerveMap (φ.app (op w)).toFunctor))
    (hψ : ∀ w : W, SSetW.IsWeakEquivalence (nerveMap (ψ.app w).toFunctor)) :
    SSetW.IsWeakEquivalence (nerveMap (qMap (𝟭 W) φ ψ)) := by
  have hbar : SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (barMap (𝟭 W) φ ψ)) := by
    refine StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise _ fun N => ?_
    refine weak_of_conj (@asIso _ _ _ _ _ (colHom_isIso F G N.unop.len))
      (@asIso _ _ _ _ _ (colHom_isIso F' G' N.unop.len))
      (g := sigmaMapSS fun σ => nerveMap (φ.app (op (σ.obj (Fin.last _)))).toFunctor ⊗ₘ
        nerveMap (ψ.app (σ.obj 0)).toFunctor) rfl ?_
    exact weak_sigmaMapSS _ fun σ => SSetW.isWeakEquivalence_tensorHom (hφ _) (hψ _)
  have h := chi_natural (𝟭 W) φ ψ
  have hc : SSetW.IsWeakEquivalence (chi F G ≫ nerveMap (qMap (𝟭 W) φ ψ)) := by
    rw [← h]; exact hbar.comp (chi_weak F' G')
  exact SSetW.IsWeakEquivalence.of_comp_right (chi_weak F G) hc

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.GrOne
