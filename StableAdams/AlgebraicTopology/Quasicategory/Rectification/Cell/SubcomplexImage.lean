module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Simplices
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.ColimitSubcomplex
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free Kan filling after comma rectification

For `p : E → N B` and a subcomplex `V ⊆ E`, the image of `L_B V (b) → L_B E (b)` is the preimage of `V` under the
first projection, so `L_B(-)(b)` preserves monomorphisms and intersections and sends finite supports to finite
supports; `|L_B V (b)| ≤ κ` when `|V|, |N B| ≤ κ` (a simplex is a simplex of `V` with an arrow to `b`). Hence
`T L_B(-)(b)` has the mono, intersection and finite-support laws and the uniform size bound.
-/

open CategoryTheory Limits Simplicial Opposite Cardinal

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet CommaRect

lemma Tsub_mono {X : SSet.{u}} {A A' : X.Subcomplex} (h : A ≤ A') : Tsub A ≤ Tsub A' := by
  rintro U _ ⟨z, rfl⟩
  refine ⟨(T.map (Subcomplex.homOfLE h)).app U z, ?_⟩
  change (T.map (Subcomplex.homOfLE h) ≫ T.map A'.ι).app U z = _
  rw [← T.map_comp, Subcomplex.homOfLE_ι]

variable {B : Type u} [SmallCategory B] {E : SSet.{u}} (p : E ⟶ nerve B) (b : B)

/-- `L_B` of a monomorphism over `N B` is a monomorphism. -/
instance LBf_mono {E' : SSet.{u}} {p' : E' ⟶ nerve B} (f : E' ⟶ E) [Mono f] (hf : f ≫ p = p') :
    Mono (LBf f hf b) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro s s' h
  have hfi : Function.Injective (f.app (op ⦋n⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  refine ext_simplex p' (hfi ?_) ?_
  · have := congrArg ((pullback.fst p (fgt b)).app _) h
    rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, LBf_fst] at this
  · have := congrArg ((pullback.snd p (fgt b)).app _) h
    rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, LBf_snd] at this

/-- The image of `L_B V (b)` in `L_B E (b)`. -/
noncomputable abbrev LBsub (V : E.Subcomplex) : (LB p b).Subcomplex := Subcomplex.range (LBf V.ι rfl b)

lemma ofPair_congr' {n : ℕ} {e e' : E _⦋n⦌} (he : e = e') {β : (p.app _ e).obj (Fin.last n) ⟶ b}
    {β' : (p.app _ e').obj (Fin.last n) ⟶ b} (hβ : HEq β β') : ofPair p e β = ofPair p e' β' := by
  subst he
  rw [eq_of_heq hβ]

end KanFill

end StableAdams.SectionedFibrationClassification
