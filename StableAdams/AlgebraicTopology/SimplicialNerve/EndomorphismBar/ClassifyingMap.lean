module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.StringPrismOrdinalMaps
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.StringPrismComposition
import Mathlib.CategoryTheory.Monoidal.Mon
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coherent classifying map of an endomorphism simplicial monoid

Kitchloo, proof of Theorem 5.12. In a simplicial category `C` (objects `O`), the
endomorphisms `C(Y, Y)` of one object form a simplicial monoid. Its diagonal bar construction
`endBar Y` has `q`-simplices the strings of `q` composable `q`-simplices of `C(Y, Y)`, which are
exactly `(A_{(Y,…,Y)})_q` in the coherent string-prism conventions. Faces and degeneracies are
the block composites `ABlock`.

* `endBar Y`: this simplicial set (`ABlock_id`, `ABlock_comp`, naturality of `ABlock`).
* **`endBarMap Y : endBar Y ⟶ N_hc C`**: the coherent classifying map. A `q`-simplex goes to the
  diagonal value `Γ_{(Y,…,Y)}(a, id_[q])` of the universal string prism, i.e. `η_C` of the string
  `Y →a₁ ⋯ →a_q Y` in the level category `C_q`. It is simplicial by `Gamma_block` and the naturality of `Γ`.

For `C = 𝓜_cf` of a simplicial model category, followed by `Ψ`, this is the coherent
action map whose loops are compared with `cmpPsi`. The actual May leg is
compared with it by the cotensor rectification.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

open StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.Binerve SSet

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)

/-- The constant string `(Y, …, Y)` of length `q`. -/
abbrev cst (q : ℕ) : Fin (q + 1) → O := fun _ => Y

/-- The structure map of `endBar`: restrict every entry along `θ`, then take block composites. -/
def barMap {q s : ℕ} (α : ⦋s⦌ ⟶ ⦋q⦌) (a : (AStr (cst Y q)).obj (op ⦋q⦌)) :
    (AStr (cst Y s)).obj (op ⦋s⦌) :=
  (ABlock (cst Y q) α).app (op ⦋s⦌) ((AStr (cst Y q)).map α.op a)

theorem barMap_id {q : ℕ} (a : (AStr (cst Y q)).obj (op ⦋q⦌)) : barMap Y (𝟙 ⦋q⦌) a = a := by
  unfold barMap
  rw [ABlock_id, op_id, Functor.map_id_apply]
  rfl

theorem barMap_comp {q s t : ℕ} (α : ⦋s⦌ ⟶ ⦋q⦌) (β : ⦋t⦌ ⟶ ⦋s⦌) (a : (AStr (cst Y q)).obj (op ⦋q⦌)) :
    barMap Y (β ≫ α) a = barMap Y β (barMap Y α a) := by
  unfold barMap
  have hn := NatTrans.naturality_apply (ABlock (cst Y q) α) β.op ((AStr (cst Y q)).map α.op a)
  change _ = (ABlock (reStr (cst Y q) α) β).app (op ⦋t⦌)
    ((AStr (reStr (cst Y q) α)).map β.op ((ABlock (cst Y q) α).app (op ⦋s⦌) ((AStr (cst Y q)).map α.op a)))
  rw [← hn]
  have hc := congrArg (fun f => (f.app (op ⦋t⦌)) ((AStr (cst Y q)).map β.op ((AStr (cst Y q)).map α.op a)))
    (ABlock_comp (cst Y q) α β)
  simp only [NatTrans.comp_app, types_comp_apply] at hc
  rw [hc, op_comp, Functor.map_comp_apply]

/-- **The diagonal bar construction of the simplicial monoid `C(Y, Y)`.** -/
def endBar : SSet.{u} where
  obj U := (AStr (cst Y U.unop.len)).obj (op ⦋U.unop.len⦌)
  map {U V} θ := ↾fun a => barMap Y θ.unop a
  map_id U := by
    ext a
    exact barMap_id Y (q := U.unop.len) a
  map_comp {U V W} θ θ' := by
    ext a
    exact barMap_comp Y θ.unop θ'.unop a

/-- The diagonal simplex `id_[q] ∈ Δ[q]_q`. -/
abbrev diagSimplex (q : ℕ) : (Δ[q] : SSet.{u}).obj (op ⦋q⦌) := stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)

/-- **The coherent classifying map** `endBar Y ⟶ N_hc C`: a `q`-simplex `a` goes to
`Γ_{(Y,…,Y)}(a, id_[q])`. -/
def endBarMap : endBar Y ⟶ hcNerve.{u, u} O where
  app U := ↾fun a => (Gamma (cst Y U.unop.len)).app (op ⦋U.unop.len⦌) (a, diagSimplex U.unop.len)
  naturality {U V} θ := by
    ext a
    change (Gamma (cst Y V.unop.len)).app (op ⦋V.unop.len⦌)
        (barMap Y θ.unop a, diagSimplex V.unop.len) =
      (hcNerve.{u, u} O).map θ ((Gamma (cst Y U.unop.len)).app (op ⦋U.unop.len⦌)
        (a, diagSimplex U.unop.len))
    have hb := congrArg (fun f => (f.app (op ⦋V.unop.len⦌))
      ((AStr (cst Y U.unop.len)).map θ a, diagSimplex V.unop.len))
      (Gamma_block (cst Y U.unop.len) θ.unop)
    have hn := NatTrans.naturality_apply (Gamma (cst Y U.unop.len)) θ
      (show (AStr (cst Y U.unop.len) ⊗ Δ[U.unop.len]).obj U from (a, diagSimplex U.unop.len))
    refine hb.trans (Eq.trans ?_ hn)
    change (Gamma (cst Y U.unop.len)).app V (_, _) = (Gamma (cst Y U.unop.len)).app V (_, _)
    congr 2


/-- **The suspension (edge-family) map** `C(Y,Y) × Δ[1] ⟶ endBar Y`: a `q`-simplex `(a, v)` with
`v : [q] ⟶ [1]` goes to the block composites of the one-arrow string `a` along `v` (entries `a`
where `v` steps from `0` to `1`, identities elsewhere). -/
def endSusp : AStr (cst Y 1) ⊗ Δ[1] ⟶ endBar Y where
  app U := ↾fun av => (ABlock (cst Y 1) (stdSimplex.objEquiv av.2)).app (op ⦋U.unop.len⦌) av.1
  naturality {U V} θ := by
    ext ⟨a, v⟩
    change (ABlock (cst Y 1) (θ.unop ≫ stdSimplex.objEquiv v)).app (op ⦋V.unop.len⦌)
        ((AStr (cst Y 1)).map θ a) =
      barMap Y θ.unop ((ABlock (cst Y 1) (stdSimplex.objEquiv v)).app (op ⦋U.unop.len⦌) a)
    unfold barMap
    have hn := NatTrans.naturality_apply (ABlock (cst Y 1) (stdSimplex.objEquiv v)) θ a
    have hc := congrArg (fun f => (f.app (op ⦋V.unop.len⦌)) ((AStr (cst Y 1)).map θ a))
      (ABlock_comp (cst Y 1) (stdSimplex.objEquiv v) θ.unop)
    simp only [NatTrans.comp_app, types_comp_apply] at hc
    rw [← hc]
    exact congrArg _ hn

/-- **The coherent classifying map restricted to edge families is the universal one-arrow prism**:
`endSusp Y ≫ endBarMap Y = Γ_{(Y,Y)}`. -/
theorem endSusp_endBarMap : endSusp Y ≫ endBarMap Y = Gamma (cst Y 1) := by
  ext U ⟨a, v⟩
  change (Gamma (cst Y U.unop.len)).app (op ⦋U.unop.len⦌)
      ((ABlock (cst Y 1) (stdSimplex.objEquiv v)).app (op ⦋U.unop.len⦌) a, diagSimplex U.unop.len) =
    (Gamma (cst Y 1)).app U (a, v)
  have hb := congrArg (fun f => (f.app (op ⦋U.unop.len⦌)) (a, diagSimplex U.unop.len))
    (Gamma_block (cst Y 1) (stdSimplex.objEquiv v))
  refine hb.trans ?_
  change (Gamma (cst Y 1)).app U (a, _) = (Gamma (cst Y 1)).app U (a, v)
  congr 2
  change (SSet.stdSimplex.map (stdSimplex.objEquiv v)).app U (stdSimplex.objEquiv.symm (𝟙 _)) = v
  apply stdSimplex.objEquiv.injective
  exact Category.id_comp (stdSimplex.objEquiv v)

/-- Transport of the universal prism along an equality of strings. -/
theorem gamma_eq_of_str {r : ℕ} {x y : Fin (r + 1) → O} (h : x = y) :
    (eqToHom (congrArg AStr h) ▷ Δ[r]) ≫ Gamma y = Gamma x := by
  subst h
  simp

omit [EnrichedCategory SSet O] in
theorem str2_eq_cst : str2 Y Y = cst Y 1 := by
  funext i
  fin_cases i <;> rfl

open StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.SectionedFibrationClassification.MappingSpace in
/-- **The one-arrow mapping prism at a vertex factors through the coherent classifying map**:
`prism2 x x = ((oneArr ≫ cast) × 1) ≫ endSusp ≫ endBarMap`. Hence the mapping-space map `cMap x x`
(and, after `Ψ`, `cmpPsi`) is the loop map of `endBarMap` along the suspension. -/
theorem oneArr_gamma_eq_endBar (x : (hcNerve.{u, u} O) _⦋0⦌) :
    (oneArr x x ▷ Δ[1]) ≫ Gamma (str2 (vo x) (vo x)) =
      ((oneArr x x ≫ eqToHom (congrArg AStr (str2_eq_cst (vo x)))) ▷ Δ[1]) ≫
        endSusp (vo x) ≫ endBarMap (vo x) := by
  rw [endSusp_endBarMap, comp_whiskerRight, Category.assoc, gamma_eq_of_str (str2_eq_cst (vo x))]

section Natural

variable {O' : Type u} [EnrichedCategory SSet.{u} O'] (H : EnrichedFunctor SSet.{u} O O')

/-- **Functoriality of the coherent end bar** in enriched functors: apply `H` to every entry. -/
def endBarFunctor : endBar Y ⟶ endBar (H.obj Y) where
  app U := ↾fun a => (AMap H (cst Y U.unop.len)).app (op ⦋U.unop.len⦌) a
  naturality {U V} θ := by
    ext a
    change (AMap H (cst Y V.unop.len)).app (op ⦋V.unop.len⦌) (barMap Y θ.unop a) =
      barMap (H.obj Y) θ.unop ((AMap H (cst Y U.unop.len)).app (op ⦋U.unop.len⦌) a)
    unfold barMap
    have hb := congrArg (fun f => (f.app (op ⦋V.unop.len⦌)) ((AStr (cst Y U.unop.len)).map θ a))
      (ABlock_natural H (cst Y U.unop.len) θ.unop)
    simp only [NatTrans.comp_app, types_comp_apply] at hb
    refine hb.trans ?_
    exact congrArg _ (NatTrans.naturality_apply (AMap H (cst Y U.unop.len)) θ a)

/-- **The coherent classifying map is natural**: `endBarMap Y ≫ N_hc(H) = endBarFunctor H Y ≫ endBarMap (H Y)`. -/
theorem endBarMap_natural :
    endBarMap Y ≫ StableAdams.SectionedFibrationClassification.DiscreteHc.hcMap H = endBarFunctor Y H ≫ endBarMap (H.obj Y) := by
  ext U a
  exact congrArg (fun f => f.app (op ⦋U.unop.len⦌) (a, diagSimplex U.unop.len))
    (Gamma_natural H (cst Y U.unop.len))

/-- **The suspension is natural**: `endSusp Y ≫ endBarFunctor H Y = (A_H × 1) ≫ endSusp (H Y)`. -/
theorem endSusp_natural :
    endSusp Y ≫ endBarFunctor Y H = (AMap H (cst Y 1) ▷ Δ[1]) ≫ endSusp (H.obj Y) := by
  ext U ⟨a, v⟩
  exact congrArg (fun f => f.app (op ⦋U.unop.len⦌) a)
    (ABlock_natural H (cst Y 1) (stdSimplex.objEquiv v))

end Natural

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
