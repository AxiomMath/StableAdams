module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.CurryEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat

universe u

namespace StableAdams.EvenPicardSpectrum.MayRectification

/-- A simplicial prism with core-valued endpoints and equivalence components
has a core factor with the same underlying simplicial map. -/
noncomputable def prismToCore {K L : SSet.{u}} [L.Quasicategory]
    {a b : K ⟶ (Core.core L : SSet.{u})} (H : K ⊗ Δ[1] ⟶ L)
    (h₀ : ι₀ ≫ H = a ≫ (Core.core L).ι)
    (h₁ : ι₁ ≫ H = b ≫ (Core.core L).ι)
    (components : ∀ x : K _⦋0⦌, IsEquivEdge (SSet.Edge.mk'
      (H.app _ ((K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, DerPB.ι1) :
        (K ⊗ Δ[1]) _⦋1⦌)))) : K ⊗ Δ[1] ⟶ (Core.core L : SSet.{u}) := by
  refine DerPB.toCore H (fun z => ?_)
  let Q : (Δ[1] : SSet.{u}) ⊗ K ⟶ L := (β_ (Δ[1] : SSet.{u}) K).hom ≫ H
  have edgeOfCore (f : K ⟶ (Core.core L : SSet.{u})) (e : K _⦋1⦌) :
      IsEquivEdge (SSet.Edge.mk' ((f.app _ e).1)) := by
    have h := (f.app _ e).2 (𝟙 ⦋1⦌)
    change IsEquivEdge (SSet.Edge.mk' (L.map (𝟙 (op ⦋1⦌)) (f.app _ e).1)) at h
    rwa [L.map_id] at h
  have ends (i : Fin 2) (e : K _⦋1⦌) :
      IsEquivEdge (SSet.Edge.mk' (Q.app _ ((DerPB.dI i, e) :
        ((Δ[1] : SSet.{u}) ⊗ K) _⦋1⦌))) := by
    fin_cases i
    · have eq := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋1⦌)) e
      change H.app _ ((e, DerPB.dI 0) : (K ⊗ Δ[1]) _⦋1⦌) = (a.app _ e).1 at eq
      change IsEquivEdge (SSet.Edge.mk' (H.app _ ((e, DerPB.dI 0) : (K ⊗ Δ[1]) _⦋1⦌)))
      rw [eq]
      exact edgeOfCore a e
    · have eq := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
      change H.app _ ((e, DerPB.dI 1) : (K ⊗ Δ[1]) _⦋1⦌) = (b.app _ e).1 at eq
      change IsEquivEdge (SSet.Edge.mk' (H.app _ ((e, DerPB.dI 1) : (K ⊗ Δ[1]) _⦋1⦌)))
      rw [eq]
      exact edgeOfCore b e
  obtain ⟨e, t⟩ := z
  exact DerPB.square_edges Q ends components (t, e)

@[reassoc (attr := simp)]
theorem prismToCore_ι {K L : SSet.{u}} [L.Quasicategory]
    {a b : K ⟶ (Core.core L : SSet.{u})} (H : K ⊗ Δ[1] ⟶ L)
    (h₀ : ι₀ ≫ H = a ≫ (Core.core L).ι)
    (h₁ : ι₁ ≫ H = b ≫ (Core.core L).ι) (components) :
    prismToCore H h₀ h₁ components ≫ (Core.core L).ι = H := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
