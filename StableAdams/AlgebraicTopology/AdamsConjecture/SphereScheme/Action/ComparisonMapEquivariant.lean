module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.EquivariantSmashPower
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.NormalizerAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComparisonMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivariance of the comparison `z : D^1 ⟶ S` and of its smash powers
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

section generic

variable {B U V U' V' G : Scheme.{0}} {pU : U ⟶ B} {pV : V ⟶ B} {pU' : U' ⟶ B} {pV' : V' ⟶ B}
  {pG : G ⟶ B} {aU : pullback pU pG ⟶ U} {aV : pullback pV pG ⟶ V}
  {aU' : pullback pU' pG ⟶ U'} {aV' : pullback pV' pG ⟶ V'}
  (g : U ⟶ U') (h : V ⟶ V') (hg : g ≫ pU' = pU) (hh : h ≫ pV' = pV)
  (hgA : ∀ {T : Scheme.{0}} (x : T ⟶ U) (k : T ⟶ G) (hx : x ≫ pU = k ≫ pG),
    pullback.lift x k hx ≫ aU ≫ g = pullback.lift (x ≫ g) k (by rw [Category.assoc, hg, hx]) ≫ aU')
  (hhA : ∀ {T : Scheme.{0}} (x : T ⟶ V) (k : T ⟶ G) (hx : x ≫ pV = k ≫ pG),
    pullback.lift x k hx ≫ aV ≫ h = pullback.lift (x ≫ h) k (by rw [Category.assoc, hh, hx]) ≫ aV')
  (s : SimplexCategory)

include hgA hhA in
/-- Cone functoriality for a square of equivariant maps is equivariant for the cone actions. -/
theorem coneAct_coneHomApp :
    coneAct pU pV pG aU aV s ≫ coneHomApp g h s =
      pullback.map _ _ _ _ (coneHomApp g h s) (𝟙 G) (𝟙 B)
        (by rw [Category.comp_id, coneHomApp_coneStrApp g h hg hh])
        (by rw [Category.comp_id, Category.id_comp]) ≫ coneAct pU' pV' pG aU' aV' s := by
  refine coneAct_pb_ext pU pV pG (s := s) ?_ ?_ ?_
  · intro T b k hb
    rw [lift_pbMap_assoc, liftEq (show (b ≫ coprod.inl) ≫ coneHomApp g h s = b ≫ coprod.inl by
      rw [Category.assoc, coneHomApp, coprod.inl_desc]) (Category.comp_id _),
      coneAct_base _ _ _ _ _ _ _ _ hb, coneAct_base_assoc _ _ _ _ _ _ _ _ hb, coneHomApp,
      coprod.inl_desc]
  · intro T x k hx
    rw [lift_pbMap_assoc, liftEq (show (x ≫ coprod.inl ≫ coprod.inr) ≫ coneHomApp g h s =
      (x ≫ h) ≫ coprod.inl ≫ coprod.inr by
        rw [Category.assoc, Category.assoc, coneHomApp, coprod.inr_desc, coprod.inl_desc,
          Category.assoc]) (Category.comp_id _),
      coneAct_V _ _ _ _ _ _ _ _ (by rw [Category.assoc, hh, hx]),
      coneAct_V_assoc _ _ _ _ _ _ _ _ hx, coneHomApp, coprod.inr_desc, coprod.inl_desc,
      reassoc_of% (hhA x k hx)]
  · intro T a x k hx
    rw [lift_pbMap_assoc, liftEq (show (x ≫ Sigma.ι (fun _ : Mixed s => U) a ≫ coprod.inr ≫
      coprod.inr) ≫ coneHomApp g h s =
      (x ≫ g) ≫ Sigma.ι (fun _ : Mixed s => U') a ≫ coprod.inr ≫ coprod.inr by
        rw [Category.assoc, Category.assoc, Category.assoc, coneHomApp, coprod.inr_desc,
          coprod.inr_desc, Sigma.ι_desc, Category.assoc]) (Category.comp_id _),
      coneAct_U _ _ _ _ _ _ _ _ _ (by rw [Category.assoc, hg, hx]),
      coneAct_U_assoc _ _ _ _ _ _ _ _ _ hx, coneHomApp, coprod.inr_desc, coprod.inr_desc,
      Sigma.ι_desc, reassoc_of% (hgA x k hx)]

end generic

variable (B : Scheme.{0})

/-- The two summand squares of `z`: the identity on `U_1` and the structure map `A_1 ⟶ B` onto
the pole are equivariant (the pole carries the trivial action). -/
lemma zHom_coneAct (s : SimplexCategory) :
    coneAct (pU B 1) (pA B 1) (glStr B 1) (actU B 1) (actA B 1) s ≫
        coneHomApp (𝟙 (AffU B 1)) (AffA B 1 ↘ B) s =
      pullback.map _ _ _ _ (coneHomApp (𝟙 (AffU B 1)) (AffA B 1 ↘ B) s) (𝟙 _) (𝟙 B)
        (by rw [Category.comp_id, coneHomApp_coneStrApp _ _ (Category.id_comp _) (Category.comp_id _)])
        (by rw [Category.comp_id, Category.id_comp]) ≫
        coneAct (pU B 1) (𝟙 B) (glStr B 1) (actU B 1) (triv1 B) s :=
  coneAct_coneHomApp (𝟙 _) (AffA B 1 ↘ B) (Category.id_comp _) (Category.comp_id _)
    (fun x k hx => by
      rw [Category.comp_id]
      exact (congrArg (· ≫ actU B 1) (liftEqG (Category.comp_id x).symm rfl hx)))
    (fun x k hx => by
      rw [pullback.lift_fst, actA_over, pullback.lift_fst_assoc])
    s

/-- `z : D^1 ⟶ S` is `G_1`-equivariant. -/
theorem zHom_isEquivariant : (DAct1 B).IsEquivariant (SAct B) (zHom B) := by
  intro s T x k h
  have e1 := coneActCompl_inr (pU := pU B 1) (pV := pA B 1) (glStr B 1) (actU B 1) (actA B 1)
    (f := (puncturedOpens B 1).ι) rfl x k h
  have e2 := actFull_coneActCompl (pU := pU B 1) (pV := 𝟙 B) (glStr B 1) (actU B 1) (triv1 B) s
    (f := pU B 1) (Category.comp_id _)
  have e3 := e1 =≫ coneHomApp (𝟙 (AffU B 1)) (AffA B 1 ↘ B) s
  simp only [Category.assoc] at e3
  rw [zHom_coneAct, lift_pbMap_gen_assoc] at e3
  erw [e2]
  refine e3.trans ?_
  congr 1

/-- The represented positive smash powers
`z^{∧(m+1)} : E^{m+1} ⟶ S^{m+1}` are `N_{m+1}`-equivariant, on every point of `E^{m+1} ×_B N_{m+1}`
(including the collapsed basepoint components). -/
theorem zPow_equivariant (m : ℕ) (s : SimplexCategory) :
    NActE B m s ≫ ((zPow B m).app s).hom =
      pullback.map _ _ _ _ ((zPow B m).app s).hom (𝟙 _) (𝟙 B)
        (by rw [Category.comp_id, SplitHom.comm]) (by rw [Category.comp_id, Category.id_comp]) ≫
        NActS B m s := by
  apply N_pb_ext
  intro σ P c t hc
  rw [reassoc_of% (NActPow_pt σ c t hc), lift_pbMap_gen_assoc,
    liftEqG rfl (Category.comp_id _),
    NActPow_pt σ _ t (by rw [Category.assoc, SplitHom.comm, hc])]
  exact (zHom_isEquivariant B).powAct σ (Γ := torTuple B m) c t hc

end StableAdams.AlgebraicPermutativeCategories
