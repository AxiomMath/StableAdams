module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ParameterSimplex
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive-run completions: the one-step calculus

For the stipulated
simplicial model data `D` and `K = Δ[q]`, a `q`-arrow `X → Y` of `C_q` is a `q`-simplex of
`Map(X, Y)` (`QA`), equivalently a tensor map `X ⊗ Δ[q] → Y` (`RestrictedEndRoofComparison.DT.ofT`, `toT`); the
enriched composite of parameter maps is composition in `C_q = Deg M q`, strictly associative.

A *pre-state* `Pre V Y` records the data of a partially processed run: a current completed object
`W` with its leg `ι : X → W`, the accumulated block composite `F : X → Y` (a `q`-arrow) and the
accumulated completed parameter map `G : V → W` (a `q`-arrow). `complete p` forms the retained
tensor pushout `Y ⊔_{X ⊗ K} (W ⊗ K)` and its ordinary fibrant replacement `R`; `extend p e`
postcomposes the block composite.

* comparisons `cmpBoth` of two completions along a `q`-arrow `θ : W → W'` satisfying the seam
  relation `Rel` (descent through the pushout, then `R`);
* their laws: identity, composition, legs, completed parameter maps;
* input maps `PreMap` and their completions `completeMap`, natural with respect to `cmpBoth`.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) (q : ℕ)

/-- A `q`-arrow `X → Y` of `C_q`: a `q`-simplex of `Map(X, Y)`. -/
abbrev QA (X Y : M) : Type v := toDeg q X ⟶ toDeg q Y

/-- The constant `q`-arrow of an ordinary map. -/
abbrev dg {X Y : M} (f : X ⟶ Y) : QA q X Y := (degF (C := M) q).map f

/-- A tensor map `X ⊗ Δ[q] → Y` as a `q`-arrow. -/
abbrev oT {X Y : M} (g : tens D X Δ[q] ⟶ Y) : QA q X Y := ofT D q g

/-- A `q`-arrow as a tensor map `X ⊗ Δ[q] → Y`. -/
abbrev tT {X Y : M} (s : QA q X Y) : tens D X Δ[q] ⟶ Y := toT D q s

variable {D q}

@[simp] lemma oT_tT {X Y : M} (s : QA q X Y) : oT D q (tT D q s) = s := ofT_toT D q s

lemma oT_injective {X Y : M} : Function.Injective (oT D q (X := X) (Y := Y)) :=
  Function.LeftInverse.injective (toT_ofT D q)

lemma oT_tens_comp {X X' Y : M} (a : X ⟶ X') (g : tens D X' Δ[q] ⟶ Y) :
    oT D q (tensMap D a Δ[q] ≫ g) = dg q a ≫ oT D q g := ofT_tensMap_comp D q a g

lemma oT_comp {X Y Y' : M} (g : tens D X Δ[q] ⟶ Y) (b : Y ⟶ Y') :
    oT D q (g ≫ b) = oT D q g ≫ dg q b := ofT_comp D q g b

lemma dg_comp {X Y Z : M} (a : X ⟶ Y) (b : Y ⟶ Z) : dg q (a ≫ b) = dg q a ≫ dg q b :=
  (degF (C := M) q).map_comp a b

lemma dg_id (X : M) : dg q (𝟙 X) = 𝟙 _ := (degF (C := M) q).map_id X

lemma tensMap_comp' {X Y Z : M} (a : X ⟶ Y) (b : Y ⟶ Z) :
    tensMap D (a ≫ b) Δ[q] = tensMap D a Δ[q] ≫ tensMap D b Δ[q] := by
  simp [tensMap]

lemma tensMap_id' (X : M) : tensMap D (𝟙 X) Δ[q] = 𝟙 _ := by
  simp [tensMap]

variable (D q)

/-! ### Pre-states -/

/-- A partially processed run with parameter source `V` and current target `Y`. -/
structure Pre (V Y : M) where
  /-- the source of the open block (the last completed object of the run) -/
  X : M
  /-- the current completed object -/
  W : M
  /-- the current leg `X → W` -/
  ι : X ⟶ W
  /-- the accumulated block composite `X → Y` -/
  F : QA q X Y
  /-- the accumulated completed parameter map `V → W` -/
  G : QA q V W

variable {D q}
variable {V : M}

/-- `P = Y ⊔_{X ⊗ K} (W ⊗ K)`, the retained tensor pushout. -/
abbrev Pre.P {Y : M} (p : Pre q V Y) : M := pushout (tT D q p.F) (tensMap D p.ι Δ[q])

variable (D)

/-- **Completion**: `R(Y ⊔_{X ⊗ K} W ⊗ K)`, leg `Y → R P`, block composite reset to `1_Y`,
parameter map extended by the completed family `W ⊗ K → R P`. -/
abbrev complete {Y : M} (p : Pre q V Y) : Pre q V Y where
  X := Y
  W := (SimplicialModelFunctionComplex.R D.factTrivCof).obj (p.P (D := D))
  ι := pushout.inl _ _ ≫ SimplicialModelFunctionComplex.j D.factTrivCof _
  F := 𝟙 _
  G := p.G ≫ oT D q (pushout.inr _ _ ≫ SimplicialModelFunctionComplex.j D.factTrivCof _)

/-- The completed parameter family `W → R P` as a `q`-arrow. -/
abbrev gC {Y : M} (p : Pre q V Y) : QA q p.W (complete D p).W :=
  oT D q (pushout.inr _ _ ≫ SimplicialModelFunctionComplex.j D.factTrivCof (p.P (D := D)))

/-- Extend the open block by a further `q`-arrow. -/
abbrev extend {Y Y' : M} (p : Pre q V Y) (e : QA q Y Y') : Pre q V Y' where
  X := p.X
  W := p.W
  ι := p.ι
  F := p.F ≫ e
  G := p.G

variable {D}

lemma complete_G {Y : M} (p : Pre q V Y) : (complete D p).G = p.G ≫ gC D p := rfl

/-- The pushout seam equation in `C_q`. -/
lemma seam {Y : M} (p : Pre q V Y) : dg q p.ι ≫ gC D p = p.F ≫ dg q (complete D p).ι := by
  rw [gC, ← oT_tens_comp, ← Category.assoc, ← pushout.condition, Category.assoc, oT_comp, oT_tT]

lemma inl_trivCof {Y : M} (p : Pre q V Y) (hι : trivialCofibrations M p.ι) :
    trivialCofibrations M (pushout.inl (tT D q p.F) (tensMap D p.ι Δ[q])) :=
  MorphismProperty.of_isPushout (IsPushout.of_hasPushout _ _) (tensorTrivCof D p.ι hι Δ[q])

lemma complete_ι_trivCof {Y : M} (p : Pre q V Y) (hι : trivialCofibrations M p.ι) :
    trivialCofibrations M (complete D p).ι :=
  (trivialCofibrations M).comp_mem _ _ (inl_trivCof p hι) (SimplicialModelFunctionComplex.j_trivialCofibration _ _)

lemma complete_W_cf {Y : M} (p : Pre q V Y) (hι : trivialCofibrations M p.ι)
    (hY : IsCofibrant Y) : cfProperty M (complete D p).W := by
  have hc := complete_ι_trivCof (D := D) p hι
  have : Cofibration (complete D p).ι := (mem_trivialCofibrations_iff _).1 hc |>.1
  exact ⟨isCofibrant_of_cofibration (complete D p).ι, SimplicialModelFunctionComplex.isFibrant_R _ _⟩

/-! ### Comparisons -/

variable (D)

variable {D}

/-! ### Maps of pre-states -/

/-- A map of pre-states over `β : V ⟶ V'` and `y : Y ⟶ Y'`. -/
structure PreMap {V' Y Y' : M} (β : V ⟶ V') (y : Y ⟶ Y') (p : Pre q V Y) (p' : Pre q V' Y')
    where
  ξ : p.X ⟶ p'.X
  Ψ : p.W ⟶ p'.W
  hι : p.ι ≫ Ψ = ξ ≫ p'.ι
  hF : p.F ≫ dg q y = dg q ξ ≫ p'.F

/-- The induced map of pushouts. -/
def PreMap.Pmap {V' Y Y' : M} {β : V ⟶ V'} {y : Y ⟶ Y'} {p : Pre q V Y} {p' : Pre q V' Y'}
    (φ : PreMap β y p p') : p.P (D := D) ⟶ p'.P (D := D) :=
  pushout.map _ _ _ _ y (tensMap D φ.Ψ Δ[q]) (tensMap D φ.ξ Δ[q])
    (by apply oT_injective; rw [oT_comp, oT_tT, oT_tens_comp, oT_tT, φ.hF])
    (by rw [← tensMap_comp', φ.hι, tensMap_comp'])

@[reassoc (attr := simp)]
lemma PreMap.inl_Pmap {V' Y Y' : M} {β : V ⟶ V'} {y : Y ⟶ Y'} {p : Pre q V Y}
    {p' : Pre q V' Y'} (φ : PreMap β y p p') :
    pushout.inl _ _ ≫ φ.Pmap (D := D) = y ≫ pushout.inl _ _ := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma PreMap.inr_Pmap {V' Y Y' : M} {β : V ⟶ V'} {y : Y ⟶ Y'} {p : Pre q V Y}
    {p' : Pre q V' Y'} (φ : PreMap β y p p') :
    pushout.inr _ _ ≫ φ.Pmap (D := D) = tensMap D φ.Ψ Δ[q] ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

variable (D)

/-- The completed map of a map of pre-states. -/
def completeMap {V' Y Y' : M} {β : V ⟶ V'} {y : Y ⟶ Y'} {p : Pre q V Y} {p' : Pre q V' Y'}
    (φ : PreMap β y p p') : PreMap β y (complete D p) (complete D p') where
  ξ := y
  Ψ := (SimplicialModelFunctionComplex.R D.factTrivCof).map (φ.Pmap (D := D))
  hι := by simp only [complete, Category.assoc, ← SimplicialModelFunctionComplex.j_naturality, PreMap.inl_Pmap_assoc]
  hF := by simp [complete]

variable {D}

lemma gC_completeMap {V' Y Y' : M} {β : V ⟶ V'} {y : Y ⟶ Y'} {p : Pre q V Y}
    {p' : Pre q V' Y'} (φ : PreMap β y p p') :
    gC D p ≫ dg q (completeMap D φ).Ψ = dg q φ.Ψ ≫ gC D p' := by
  rw [gC, gC, ← oT_comp, Category.assoc]
  change oT D q (_ ≫ _ ≫ (SimplicialModelFunctionComplex.R D.factTrivCof).map (φ.Pmap (D := D))) = _
  rw [← SimplicialModelFunctionComplex.j_naturality, PreMap.inr_Pmap_assoc, oT_tens_comp]



end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun
