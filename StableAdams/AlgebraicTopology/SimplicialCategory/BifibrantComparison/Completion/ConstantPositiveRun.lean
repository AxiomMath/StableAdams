module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.PositiveRun
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constant positive runs: tensor versus ordinary completion

Fix the stipulated simplicial model data `D` and `q`. Regarding an ordinary map as a constant
`q`-simplex (`dg`) compares the tensor completion at `K = Δ[q]` with the ordinary completion at
`K = Δ[0]`.

* `col`, `res`: the collapse `X ⊗ Δ[q] → X ⊗ Δ[0]` and the induced restriction of `0`-arrows to
  `q`-arrows;
* `KC p p₀`: a comparison of a tensor pre-state `p` with an ordinary pre-state `p₀`, with the
  induced map of pushouts `KC.Pm`; `completeKC` is the comparison after completing both
  pre-states, natural in maps of pre-states (`completeMap_KC`);
* `gC_ordinary_weak`: if the block composite is ordinary weak (`IsW0`) and the leg a trivial
  cofibration, the completed forward arrow of the ordinary algorithm is (the constant simplex of)
  an ordinary weak map.

No assertion that the tensor-completed forward arrows are constant is made.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.RunOrd

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT
  StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {q : ℕ}

/-! ### Collapse and restriction -/

variable (D q) in
/-- The collapse `X ⊗ Δ[q] → X ⊗ Δ[0]`. -/
abbrev col (X : M) : tens D X Δ[q] ⟶ tens D X Δ[0] :=
  (D.tensor.obj X).map (SSet.stdSimplex.map (toZeroD q))

lemma col_nat {X X' : M} (a : X ⟶ X') :
    tensMap D a Δ[q] ≫ col D q X' = col D q X ≫ tensMap D a Δ[0] :=
  ((D.tensor.map a).naturality _).symm

variable (q) in
/-- Restriction of `0`-arrows to constant `q`-arrows along `[q] → [0]`. -/
abbrev res {X Y : M} (s : QA 0 X Y) : QA q X Y := (opF (C := M) (toZeroD q)).map s

lemma res_comp {X Y Z : M} (s : QA 0 X Y) (t : QA 0 Y Z) :
    res q (s ≫ t) = res q s ≫ res q t := (opF (C := M) (toZeroD q)).map_comp s t

lemma res_id (X : M) : res q (𝟙 (toDeg 0 X)) = 𝟙 (toDeg q X) :=
  (opF (C := M) (toZeroD q)).map_id _

lemma res_dg {X Y : M} (f : X ⟶ Y) : res q (dg 0 f) = dg q f := opF_degF_map _ f

/-- `oT (col ≫ g) = res (oT g)`: precomposition with the collapse is restriction of simplices. -/
lemma oT_col {X Y : M} (g : tens D X Δ[0] ⟶ Y) :
    oT D q (col D q X ≫ g) = res q (oT D 0 g) := by
  change SSet.yonedaEquiv (D.tensorEquiv X Y Δ[q] ((D.tensor.obj X).map
      (SSet.stdSimplex.map (toZeroD q)) ≫ g)) =
    (sHom X Y).map (toZeroD q).op (SSet.yonedaEquiv (D.tensorEquiv X Y Δ[0] g))
  rw [D.tensorEquiv_naturality_K, SSet.yonedaEquiv_naturality]

lemma tT_res {X Y : M} (s : QA 0 X Y) : tT D q (res q s) = col D q X ≫ tT D 0 s :=
  oT_injective (by rw [oT_tT, oT_col, oT_tT])

lemma tT_dg_comp {X X' Y : M} (a : X ⟶ X') (s : QA q X' Y) :
    tT D q (dg q a ≫ s) = tensMap D a Δ[q] ≫ tT D q s :=
  oT_injective (by rw [oT_tT, oT_tens_comp, oT_tT])

/-- Every `0`-arrow is the constant simplex of a unique ordinary map. -/
def ord0 {X Y : M} (s : QA 0 X Y) : X ⟶ Y :=
  (homEquiv' X Y).symm (s : (sHom X Y).obj (op ⦋0⦌))

lemma dg_ord0 {X Y : M} (s : QA 0 X Y) : dg 0 (ord0 s) = s := by
  have h : (homEquiv' X Y) ((homEquiv' X Y).symm (s : (sHom X Y).obj (op ⦋0⦌))) = s :=
    Equiv.apply_symm_apply _ _
  change (sHom X Y).map (toZeroD 0).op
    ((homEquiv' X Y) ((homEquiv' X Y).symm (s : (sHom X Y).obj (op ⦋0⦌)))) = s
  rw [h, toZeroD_zero]
  exact Functor.map_id_apply _ _ _

lemma dg_injective {X Y : M} {a b : X ⟶ Y} (h : dg q a = dg q b) : a = b :=
  degF_injective q h

/-! ### Comparison data between a `q`-pre-state and a `0`-pre-state -/

variable {V : M}

/-- A comparison of a tensor pre-state with an ordinary pre-state: maps of the open block source
and of the current object, compatible with the legs, the block composite constant, and the
completed parameter maps sent to the constant ordinary ones. -/
structure KC {Y : M} (p : Pre q V Y) (p₀ : Pre 0 V Y) where
  ξ : p.X ⟶ p₀.X
  κ : p.W ⟶ p₀.W
  hι : p.ι ≫ κ = ξ ≫ p₀.ι
  hF : p.F = dg q ξ ≫ res q p₀.F
  hG : p.G ≫ dg q κ = res q p₀.G

/-- The induced map of retained pushouts `Y ⊔_{X ⊗ Δ[q]} W ⊗ Δ[q] → Y ⊔_{X₀ ⊗ Δ[0]} W₀ ⊗ Δ[0]`. -/
def KC.Pm {Y : M} {p : Pre q V Y} {p₀ : Pre 0 V Y} (c : KC p p₀) :
    p.P (D := D) ⟶ p₀.P (D := D) :=
  pushout.desc (pushout.inl _ _) (tensMap D c.κ Δ[q] ≫ col D q _ ≫ pushout.inr _ _) (by
    rw [c.hF, tT_dg_comp, tT_res, ← Category.assoc (tensMap D p.ι Δ[q]), ← tensMap_comp', c.hι,
      tensMap_comp']
    simp only [Category.assoc]
    rw [reassoc_of% (col_nat (D := D) (q := q) p₀.ι), ← pushout.condition])

@[reassoc (attr := simp)]
lemma KC.inl_Pm {Y : M} {p : Pre q V Y} {p₀ : Pre 0 V Y} (c : KC p p₀) :
    pushout.inl _ _ ≫ c.Pm (D := D) = pushout.inl _ _ := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma KC.inr_Pm {Y : M} {p : Pre q V Y} {p₀ : Pre 0 V Y} (c : KC p p₀) :
    pushout.inr _ _ ≫ c.Pm (D := D) = tensMap D c.κ Δ[q] ≫ col D q _ ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

lemma gC_KC {Y : M} {p : Pre q V Y} {p₀ : Pre 0 V Y} (c : KC p p₀) :
    gC D p ≫ dg q ((SimplicialModelFunctionComplex.R D.factTrivCof).map (c.Pm (D := D))) = dg q c.κ ≫ res q (gC D p₀) := by
  rw [gC, gC, ← oT_comp, Category.assoc, ← SimplicialModelFunctionComplex.j_naturality, KC.inr_Pm_assoc, oT_tens_comp,
    oT_col]

variable (D) in
/-- The comparison after completing both pre-states. -/
def completeKC {Y : M} {p : Pre q V Y} {p₀ : Pre 0 V Y} (c : KC p p₀) :
    KC (complete D p) (complete D p₀) where
  ξ := 𝟙 Y
  κ := (SimplicialModelFunctionComplex.R D.factTrivCof).map (c.Pm (D := D))
  hι := by
    simp only [complete, Category.assoc, ← SimplicialModelFunctionComplex.j_naturality, KC.inl_Pm_assoc,
      Category.id_comp]
  hF := by
    change 𝟙 _ = dg q (𝟙 Y) ≫ res q (𝟙 _)
    rw [dg_id, res_id, Category.id_comp]
  hG := by
    rw [complete_G, complete_G, Category.assoc, gC_KC, ← Category.assoc, c.hG, res_comp]

lemma completeKC_κ {Y : M} {p : Pre q V Y} {p₀ : Pre 0 V Y} (c : KC p p₀) :
    (completeKC D c).κ = (SimplicialModelFunctionComplex.R D.factTrivCof).map (c.Pm (D := D)) := rfl

variable {m : ℕ}

/-! ### Naturality in ordinary marked maps of input diagrams -/

lemma completeMap_KC {V' Y Y' : M} {β : V ⟶ V'} {y : Y ⟶ Y'} {p : Pre q V Y}
    {p' : Pre q V' Y'} {p₀ : Pre 0 V Y} {p₀' : Pre 0 V' Y'} (φ : PreMap β y p p')
    (φ₀ : PreMap β y p₀ p₀') (c : KC p p₀) (c' : KC p' p₀') (hn : φ.Ψ ≫ c'.κ = c.κ ≫ φ₀.Ψ) :
    (completeMap D φ).Ψ ≫ (completeKC D c').κ = (completeKC D c).κ ≫ (completeMap D φ₀).Ψ := by
  change (SimplicialModelFunctionComplex.R D.factTrivCof).map _ ≫ (SimplicialModelFunctionComplex.R D.factTrivCof).map _ =
    (SimplicialModelFunctionComplex.R D.factTrivCof).map _ ≫ (SimplicialModelFunctionComplex.R D.factTrivCof).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply pushout.hom_ext
  · simp
  · rw [PreMap.inr_Pmap_assoc, KC.inr_Pm, KC.inr_Pm_assoc, ← Category.assoc, ← tensMap_comp', hn,
      tensMap_comp', Category.assoc, reassoc_of% (col_nat (D := D) (q := q) φ₀.Ψ),
      PreMap.inr_Pmap]

/-! ### Forward arrows of the ordinary algorithm are weak -/

/-- A `0`-arrow is ordinary weak when it is the constant simplex of an ordinary weak map. -/
def IsW0 {X Y : M} (s : QA 0 X Y) : Prop := ∃ g : X ⟶ Y, weakEquivalences M g ∧ dg 0 g = s

/-- **Each completion forward arrow of the ordinary algorithm is ordinary weak**: if the block
composite is ordinary weak and the leg a trivial cofibration, the completed family
`W → R(Y ⊔_X W)` is (the constant simplex of) an ordinary weak map. -/
theorem gC_ordinary_weak {Y : M} (p : Pre 0 V Y) (hF : IsW0 p.F)
    (hι : trivialCofibrations M p.ι) : IsW0 (gC D p) := by
  obtain ⟨F₀, hF₀, hFe⟩ := hF
  refine ⟨ord0 (gC D p), ?_, dg_ord0 _⟩
  have hs : p.ι ≫ ord0 (gC D p) = F₀ ≫ (complete D p).ι := by
    apply dg_injective (q := 0)
    rw [dg_comp, dg_ord0, seam, dg_comp F₀ (complete D p).ι, hFe]
  have h2 : weakEquivalences M (p.ι ≫ ord0 (gC D p)) := by
    rw [hs]
    exact (weakEquivalences M).comp_mem _ _ hF₀ (complete_ι_trivCof p hι).2
  exact (weakEquivalences M).of_precomp _ _ hι.2 h2

end StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.RunOrd
