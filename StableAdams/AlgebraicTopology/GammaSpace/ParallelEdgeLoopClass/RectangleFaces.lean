module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

@[expose] public section

open CategoryTheory Simplicial

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem triangle_src {K : SSet.{1}} (t : K _⦋2⦌) :
    K.δ 1 (K.δ 1 t) = K.δ 1 (K.δ 2 t) :=
  SSet.δ_comp_δ_self_apply (i := 1) t

private theorem triangle_tgt {K : SSet.{1}} (t : K _⦋2⦌) :
    K.δ 0 (K.δ 1 t) = K.δ 0 (K.δ 0 t) :=
  (SSet.δ_comp_δ_self_apply (i := 0) t).symm

private theorem triangle_mid {K : SSet.{1}} (t : K _⦋2⦌) :
    K.δ 0 (K.δ 2 t) = K.δ 1 (K.δ 0 t) :=
  SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t

private def markedDiagonal {K : SSet.{1}} {x y x' y' : K _⦋0⦌}
    (e : K.Edge x y) (f : K.Edge x' y') (T S : K _⦋2⦌)
    (hT : K.δ 2 T = e.edge) (hS : K.δ 0 S = f.edge)
    (hTS : K.δ 1 T = K.δ 1 S) : K.Edge x y' :=
  SSet.Edge.mk (K.δ 1 T)
    ((triangle_src T).trans ((congrArg (K.δ 1) hT).trans e.src_eq))
    ((congrArg (K.δ 0) hTS).trans
      ((triangle_tgt S).trans ((congrArg (K.δ 0) hS).trans f.tgt_eq)))

theorem markedCompStruct_of_rectangleFaces {K : SSet.{1}}
    {x y x' y' : K _⦋0⦌} (e₀ e₁ : K.Edge x y) (f₀ f₁ : K.Edge x' y')
    (T₀ U₀ T₁ U₁ : K _⦋2⦌)
    (he₀ : K.δ 2 T₀ = e₀.edge) (hf₀ : K.δ 0 U₀ = f₀.edge)
    (he₁ : K.δ 2 T₁ = e₁.edge) (hf₁ : K.δ 0 U₁ = f₁.edge)
    (diag₀ : K.δ 1 T₀ = K.δ 1 U₀) (diag₁ : K.δ 1 T₁ = K.δ 1 U₁)
    (source : K.δ 2 U₀ = K.δ 2 U₁) (target : K.δ 0 T₀ = K.δ 0 T₁) :
    ∃ (r : K.Edge x x') (s : K.Edge y y') (d₀ d₁ : K.Edge x y'),
      Nonempty (SSet.Edge.CompStruct e₀ s d₀) ∧
      Nonempty (SSet.Edge.CompStruct r f₀ d₀) ∧
      Nonempty (SSet.Edge.CompStruct e₁ s d₁) ∧
      Nonempty (SSet.Edge.CompStruct r f₁ d₁) := by
  let d₀ := markedDiagonal e₀ f₀ T₀ U₀ he₀ hf₀ diag₀
  let d₁ := markedDiagonal e₁ f₁ T₁ U₁ he₁ hf₁ diag₁
  let r : K.Edge x x' := SSet.Edge.mk (K.δ 2 U₀)
    ((triangle_src U₀).symm.trans ((congrArg (K.δ 1) diag₀.symm).trans d₀.src_eq))
    ((triangle_mid U₀).trans ((congrArg (K.δ 1) hf₀).trans f₀.src_eq))
  let s : K.Edge y y' := SSet.Edge.mk (K.δ 0 T₀)
    ((triangle_mid T₀).symm.trans ((congrArg (K.δ 0) he₀).trans e₀.tgt_eq))
    ((triangle_tgt T₀).symm.trans d₀.tgt_eq)
  exact ⟨r, s, d₀, d₁,
    ⟨SSet.Edge.CompStruct.mk T₀ he₀ rfl rfl⟩,
    ⟨SSet.Edge.CompStruct.mk U₀ rfl hf₀ diag₀.symm⟩,
    ⟨SSet.Edge.CompStruct.mk T₁ he₁ target.symm rfl⟩,
    ⟨SSet.Edge.CompStruct.mk U₁ source.symm hf₁ diag₁.symm⟩⟩

end StableAdams.EvenPicardSpectrum.MayRectification
