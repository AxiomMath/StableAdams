module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Basic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.RelativeKunneth
public import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The cells of the identity of a simplicial set

For a simplicial set `Y` and a nondegenerate `d`-simplex `σ` of `Y`, the cell `Yσ = fibre (𝟙 Y) σ`
of the identity `𝟙 Y` (the pullback of `𝟙 Y` along the characteristic map `Δ[d] ⟶ Y` of `σ`) is
canonically isomorphic to `Δ[d]`, via the second projection, and under this isomorphism
the subcomplex `∂Yσ` corresponds to `∂Δ[d]`.  Hence the pair `cellPair (𝟙 Y) σ = (∂Yσ ⊆ Yσ)` is
isomorphic to `(∂Δ[d] ⊆ Δ[d])`, which is the pair `kunnethPair d K` for a terminal simplicial
set `K`.

## Main results

* `Row0.idCellIso`: the isomorphism of pairs `kunnethPair d K ≅ cellPair (𝟙 Y) σ` for a terminal
  simplicial set `K`, with components `idCellLeft`, `idCellRight`.
* `Row0.isZero_homology_cellPair_id`: `H_n(Yσ, ∂Yσ) = 0` in the degrees `n = q + d` with
  `q ≠ 0` (relative homology of `(Δ[d], ∂Δ[d])` vanishes above degree `d`); this combines
  `idCellIso` with the Künneth-lite isomorphism `kunnethIso` and the vanishing of the homology of a
  point in positive degrees.

The auxiliary declarations (`range_le_preimage`, `isIso_fromPreimage`, `isIso_fst_of_isTerminal`,
`cellFst`, `cellSnd`, `fibreBoundaryProj`) are general facts about subcomplexes, pullbacks and
products of simplicial sets.
-/

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.Row0

/-! ### Auxiliary facts on subcomplexes and products -/

/-- If `g ≫ π` factors through the inclusion of a subcomplex `S`, then the range of `g` lies in
the preimage of `S` under `π`. -/
lemma range_le_preimage {P X B' : SSet.{u}} (π : X ⟶ B') (S : B'.Subcomplex) (g : P ⟶ X)
    (h : P ⟶ (S : SSet.{u})) (w : g ≫ π = h ≫ S.ι) :
    SSet.Subcomplex.range g ≤ S.preimage π := by
  rintro n _ ⟨x, rfl⟩
  have := ConcreteCategory.congr_hom (NatTrans.congr_app w n) x
  change π.app n (g.app n x) ∈ S.obj n
  rw [show π.app n (g.app n x) = (S.ι.app n (h.app n x)) from this]
  exact (h.app n x).2

/-- The restriction `p⁻¹ A ⟶ A` of an isomorphism `p` to a subcomplex `A` and its preimage is an
isomorphism. -/
instance isIso_fromPreimage {X Y : SSet.{u}} (A : X.Subcomplex) (p : Y ⟶ X) [IsIso p] :
    IsIso (A.fromPreimage p) := by
  have hle : SSet.Subcomplex.range (A.ι ≫ inv p) ≤ A.preimage p := by
    rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_inv]
  refine ⟨SSet.Subcomplex.lift (A.ι ≫ inv p) hle, ?_, ?_⟩
  · rw [← cancel_mono (A.preimage p).ι]
    simp
  · rw [← cancel_mono A.ι]
    simp

/-- The projection `X ⊗ K ⟶ X` is an isomorphism if `K` is terminal. -/
lemma isIso_fst_of_isTerminal {X K : SSet.{u}} (hK : IsTerminal K) : IsIso (fst X K) :=
  ⟨lift (𝟙 X) (hK.from X),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (hK.hom_ext _ _), by simp⟩

/-- The singular simplicial set of a point is a terminal simplicial set: `Sing` is a right adjoint,
hence preserves the terminal object `PUnit` of `TopCat`. -/
def isTerminalSingPUnit : IsTerminal (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) :=
  (TopCat.isTerminalPUnit.{u}).isTerminalObj TopCat.toSSet _

/-! ### The cell of the identity -/

section Cell

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate d)

/-- The first projection `Yσ ⟶ X`, with type stated in terms of `fibre`. -/
abbrev cellFst : fibre f σ ⟶ X := pullback.fst f (cellMap σ)

/-- The second projection `Yσ ⟶ Δ[d]`, with type stated in terms of `fibre`. -/
abbrev cellSnd : fibre f σ ⟶ (Δ[d] : SSet.{u}) := pullback.snd f (cellMap σ)

/-- The second projection of the cell of the identity is an isomorphism. -/
instance isIso_cellSnd_id : IsIso (cellSnd (𝟙 Y) σ) :=
  inferInstanceAs (IsIso (pullback.snd (𝟙 Y) (cellMap σ)))

/-- The map `∂Yσ ⟶ ∂Δ[d]` induced by the second projection. -/
def fibreBoundaryProj : (fibreBoundary f σ : SSet.{u}) ⟶
    ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).fromPreimage (cellSnd f σ)

/-- `fibreBoundaryProj` followed by the inclusion `∂Δ[d] ⊆ Δ[d]` is the second projection restricted
to `∂Yσ`. -/
@[reassoc (attr := simp)]
lemma fibreBoundaryProj_ι : fibreBoundaryProj f σ ≫ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι =
    (fibreBoundary f σ).ι ≫ cellSnd f σ := rfl

/-- The projection `∂Yσ ⟶ ∂Δ[d]` of the cell of the identity is an isomorphism. -/
instance isIso_fibreBoundaryProj_id : IsIso (fibreBoundaryProj (𝟙 Y) σ) :=
  inferInstanceAs (IsIso ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).fromPreimage (cellSnd (𝟙 Y) σ)))

variable (K : SSet.{u})

/-- The map `Δ[d] ⊗ K ⟶ Yσ` into the cell of the identity of `Y`, whose second projection is the
first projection of `Δ[d] ⊗ K`; it is an isomorphism if `K` is terminal (`isIso_idCellRight`). -/
def idCellRight : (Δ[d] : SSet.{u}) ⊗ K ⟶ fibre (𝟙 Y) σ :=
  pullback.lift (fst _ _ ≫ cellMap σ) (fst _ _) (by simp)

/-- The first projection of `idCellRight`: `(α, k) ↦ σ ∘ α`. -/
@[reassoc (attr := simp)]
lemma idCellRight_fst :
    idCellRight σ K ≫ cellFst (𝟙 Y) σ = fst _ _ ≫ cellMap σ :=
  pullback.lift_fst _ _ _

/-- The second projection of `idCellRight` is the first projection of `Δ[d] ⊗ K`. -/
@[reassoc (attr := simp)]
lemma idCellRight_snd : idCellRight σ K ≫ cellSnd (𝟙 Y) σ = fst _ _ :=
  pullback.lift_snd _ _ _

/-- The restriction `∂Δ[d] ⊗ K ⟶ ∂Yσ` of `idCellRight` to the boundaries. -/
def idCellLeft : ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ K ⟶
    (fibreBoundary (𝟙 Y) σ : SSet.{u}) :=
  SSet.Subcomplex.lift ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ K ≫ idCellRight σ K)
    (range_le_preimage (cellSnd (𝟙 Y) σ) (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) _
      (fst _ _) (by simp))

/-- `idCellLeft` is the restriction of `idCellRight` to the boundaries. -/
@[reassoc (attr := simp)]
lemma idCellLeft_ι : idCellLeft σ K ≫ (fibreBoundary (𝟙 Y) σ).ι =
    (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ K ≫ idCellRight σ K :=
  rfl

/-- The morphism of pairs `(∂Δ[d] ⊗ K ⟶ Δ[d] ⊗ K) ⟶ (∂Yσ ⟶ Yσ)` into the cell pair of the
identity of `Y`. -/
def idCellPair : kunnethPair d K ⟶ cellPair (𝟙 Y) σ :=
  SSetPair.homMk (idCellLeft σ K) (idCellRight σ K) (idCellLeft_ι σ K)

variable {K}

/-- If `K` is terminal, `idCellRight` is an isomorphism. -/
lemma isIso_idCellRight (hK : IsTerminal K) : IsIso (idCellRight σ K) := by
  have := isIso_fst_of_isTerminal (X := (Δ[d] : SSet.{u})) hK
  exact IsIso.of_isIso_fac_right (idCellRight_snd σ K)

/-- If `K` is terminal, `idCellLeft` is an isomorphism. -/
lemma isIso_idCellLeft (hK : IsTerminal K) : IsIso (idCellLeft σ K) := by
  have := isIso_fst_of_isTerminal (X := ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u})) hK
  have h : idCellLeft σ K ≫ fibreBoundaryProj (𝟙 Y) σ = fst _ _ := by
    rw [← cancel_mono (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι]
    simp
  exact IsIso.of_isIso_fac_right h

/-- The isomorphism of pairs `(∂Δ[d] ⊗ K ⟶ Δ[d] ⊗ K) ≅ (∂Yσ ⟶ Yσ)` for the identity of `Y`, for a
terminal simplicial set `K`: the cell of the identity over `σ` is `Δ[d]`. -/
def idCellIso (hK : IsTerminal K) : kunnethPair d K ≅ cellPair (𝟙 Y) σ :=
  MorphismProperty.Arrow.isoMk (@asIso _ _ _ _ (idCellLeft σ K) (isIso_idCellLeft σ hK))
    (@asIso _ _ _ _ (idCellRight σ K) (isIso_idCellRight σ hK)) (idCellLeft_ι σ K)

/-- The underlying morphism of pairs of `idCellIso` is `idCellPair`. -/
lemma idCellIso_hom (hK : IsTerminal K) : (idCellIso σ hK).hom = idCellPair σ K :=
  MorphismProperty.Arrow.Hom.ext rfl rfl

end Cell

/-! ### Vanishing of the relative homology of the cells of the identity -/

section Vanishing

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {Y : SSet.{u}} {d : ℕ} (σ : Y.nonDegenerate d)

/-- **The relative homology of the cell of the identity** `(Yσ, ∂Yσ) ≅ (Δ[d], ∂Δ[d])` vanishes in
the degrees `n = q + d` with `q ≠ 0`, i.e. above the dimension `d` of the cell. -/
theorem isZero_homology_cellPair_id (q n : ℕ) (hq : q ≠ 0) (hn : q + d = n) :
    IsZero ((cellPair (𝟙 Y) σ).homology R n) := by
  subst hn
  have hK := isTerminalSingPUnit.{u}
  have h : IsZero ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).homology R q) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C q R
      (TopCat.of PUnit.{u + 1}) hq
  exact h.of_iso (((SSetPair.homologyFunctor R (q + d)).mapIso (idCellIso σ hK)).symm ≪≫
    kunnethIso R d q _)

end Vanishing

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.Row0
