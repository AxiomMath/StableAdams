module

public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ChainFunctorMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChainEnrichedFunctor

@[expose] public section

/-!
# The enriched functor `Φ(X) : F[n] → C` of a chain
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v u

open SSet Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O] {n : ℕ}

lemma extT_map {i j : Fin (n + 1)} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (t : HomT.{v} i j U) (r : Fin n) :
    extT ((hom.{v} i j).map θ t) r = (Δ[n] : SSet.{v}).map θ (extT t r) := by
  unfold extT
  split_ifs <;> rfl

lemma resA_map (X : ComposableArrows (Lvl O n) n) {p p' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌)
    (σ : (Δ[n] : SSet.{v}).obj (Opposite.op ⦋p⦌)) (r : Fin n) :
    (lvlMap θ).map (resA X σ r) = resA X ((Δ[n] : SSet.{v}).map θ.op σ) r := by
  change (EnrichedCategory.Hom (V := SSet.{v}) _ _).map θ.op
    ((EnrichedCategory.Hom (V := SSet.{v}) _ _).map (stdSimplex.objEquiv σ).op _) =
    (EnrichedCategory.Hom (V := SSet.{v}) _ _).map (θ ≫ stdSimplex.objEquiv σ).op _
  rw [op_comp]
  exact (Functor.map_comp_apply _ _ _ _).symm

lemma chain_lvlMap (X : ComposableArrows (Lvl O n) n) {p p' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌) {i j : Fin (n + 1)}
    (t : HomT.{v} i j (Opposite.op ⦋p⦌)) :
    chain X t ⋙ lvlMap θ = chain X ((hom.{v} i j).map θ.op t) := by
  refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (lvlMap θ).map ((chain X t).map' r (r + 1) (by omega) hr) =
    (chain X ((hom.{v} i j).map θ.op t)).map' r (r + 1) (by omega) hr
  unfold chain
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r hr, ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r hr]
  refine (resA_map X θ (extT t ⟨r, hr⟩) ⟨r, hr⟩).trans ?_
  rw [extT_map]

lemma chain_lvlMap_map (X : ComposableArrows (Lvl O n) n) {p p' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌) {i j : Fin (n + 1)}
    (t : HomT.{v} i j (Opposite.op ⦋p⦌)) {a b : Fin (n + 1)} (f : a ⟶ b) :
    (lvlMap θ).map ((chain X t).map f) = (chain X ((hom.{v} i j).map θ.op t)).map f := by
  have h := Functor.congr_hom (chain_lvlMap X θ t) f
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- **`Φ(X) : F[n] → C`.** -/
noncomputable def phi (X : ComposableArrows (Lvl O n) n) : EnrichedFunctor SSet.{v} (FC.{v} n) O where
  obj i := (X.obj i.down).as
  map i j :=
    { app := fun U => ↾fun t => phiApp X (p := U.unop.len) t
      naturality := fun U V θ => by
        ext t
        change phiApp X ((hom.{v} i.down j.down).map θ.unop.op t) =
          (EnrichedCategory.Hom (V := SSet.{v}) (X.obj i.down).as (X.obj j.down).as).map θ.unop.op (phiApp X t)
        unfold phiApp
        exact (chain_lvlMap_map X θ.unop t _).symm }
  map_id i := by
    ext U x
    change (chain X _).map (homOfLE le_rfl) = lid _ _
    rw [show homOfLE (le_refl i.down) = 𝟙 i.down from rfl, CategoryTheory.Functor.map_id]
    rfl
  map_comp i k j := by
    ext U ⟨t, t'⟩
    change (chain X (concat t t')).map (homOfLE (t.2.trans t'.2)) =
      (chain X t).map (homOfLE t.2) ≫ (chain X t').map (homOfLE t'.2)
    rw [show homOfLE (t.2.trans t'.2) = homOfLE t.2 ≫ homOfLE t'.2 from rfl, CategoryTheory.Functor.map_comp]
    congr 1
    · refine mk_map_congr _ _ _ _ _ _ fun r h1 h2 => ?_
      have h0 : i.down < r.succ := lt_of_le_of_lt h1 r.castSucc_lt_succ
      rw [extT_of _ r ⟨h0, h2.trans t'.2⟩, extT_of _ r ⟨h0, h2⟩, concat_left _ _ _ h2]
    · refine mk_map_congr _ _ _ _ _ _ fun r h1 h2 => ?_
      have h0 : k.down < r.succ := lt_of_le_of_lt h1 r.castSucc_lt_succ
      rw [extT_of _ r ⟨lt_of_le_of_lt t.2 h0, h2⟩, extT_of _ r ⟨h0, h2⟩, concat_right _ _ _ (not_le.2 h0)]

end FreeChain

end StableAdams.SectionedFibrationClassification
