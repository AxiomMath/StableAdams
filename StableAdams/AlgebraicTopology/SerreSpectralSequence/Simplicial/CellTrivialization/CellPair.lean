module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Basic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.RelativeKunneth
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Cell trivializations of a simplicial map

The generic pair, horn, excision and homotopy-invariance lemmas are as in
`StableAdams/AlgebraicTopology/SerreSpectralSequence/FiberTransport/SimplexTrivialization.lean` and
`StableAdams/AlgebraicTopology/SerreSpectralSequence/FiberTransport/SimplexTrivializationFaces.lean`; the topological fibre
trivialization by a lifting function is replaced by an abstract structure `CellTriv f F`, an
isomorphism `Φ̂ σ : Δ[d] ⊗ F ≅ Yσ` over `Δ[d]` for every nondegenerate simplex `σ`, strictly
compatible with the faces `δ i`, `i ≠ 0`, and compatible with `δ 0` up to a homotopy over
`Δ[d + 1]`.
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
/-- A simplicial homotopy `H : X ⊗ Δ[1] ⟶ Y` from `f` to `g` which stays over a given map
`b : X ⟶ B'`: the composite of `H` with a map `πY : Y ⟶ B'` is `b ∘ fst`, i.e. every stage of the
homotopy commutes with the projections to `B'`. -/
structure OverHomotopy {X Y B' : SSet.{u}} (πY : Y ⟶ B') (b : X ⟶ B') (f g : X ⟶ Y) where
  /-- The simplicial homotopy. -/
  homotopy : SSet.Homotopy f g
  /-- Every stage of the homotopy lies over `b`. -/
  over : homotopy.h ≫ πY = fst X (Δ[1] : SSet.{u}) ≫ b

section Relative

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- The five lemma for pairs of simplicial sets: a morphism of pairs `φ : P ⟶ P'` which induces
isomorphisms on the homology of both `P.left ⟶ P'.left` and `P.right ⟶ P'.right` in all degrees
induces isomorphisms on relative homology.  This is the five lemma applied to the morphism of
short exact sequences `0 → C(P.left) → C(P.right) → C(P) → 0` induced by `φ`. -/
theorem isIso_homologyMap_pair_of_isIso_left_right {P P' : SSetPair.{u}} (φ : P ⟶ P')
    (hl : ∀ n, IsIso (SSet.homologyMap φ.left R n))
    (hr : ∀ n, IsIso (SSet.homologyMap φ.right R n)) (n : ℕ) :
    IsIso (SSetPair.homologyMap φ R n) := by
  have h₁ : QuasiIso (SSet.chainComplexMap φ.left R) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hl i
  have h₂ : QuasiIso (SSet.chainComplexMap φ.right R) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hr i
  have h₃ : QuasiIso (SSetPair.chainComplexMap φ R) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ (pairShortComplexMap R φ)
      (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R) h₁ h₂
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

/-- The projection `K ⊗ Δ[1] ⟶ K` induces isomorphisms on all simplicial homology groups: it is
the composite of the braiding `K ⊗ Δ[1] ≅ Δ[1] ⊗ K` with the projection `Δ[1] ⊗ K ⟶ K`, which is a
homology isomorphism because `Δ[1]` is contractible onto a vertex. -/
theorem isIso_homologyMap_fst_stdSimplex_one (K : SSet.{u}) (n : ℕ) :
    IsIso (SSet.homologyMap (fst K (Δ[1] : SSet.{u})) R n) := by
  have h : fst K (Δ[1] : SSet.{u}) = (β_ K (Δ[1] : SSet.{u})).hom ≫ snd (Δ[1] : SSet.{u}) K :=
    (braiding_hom_snd _ _).symm
  rw [h, SSet.homologyMap_comp]
  have h₁ : IsIso (SSet.homologyMap (β_ K (Δ[1] : SSet.{u})).hom R n) :=
    (SSet.homologyFunctor R n).map_isIso _
  have h₂ := (Kunneth.coneContraction.{u} 1).isIso_homologyMap_snd R K n
  infer_instance

/-- The product `P ⊗ Δ[1]` of a pair of simplicial sets with the standard `1`-simplex: the pair
given by the monomorphism `P.hom ▷ Δ[1] : P.left ⊗ Δ[1] ⟶ P.right ⊗ Δ[1]`. -/
noncomputable abbrev pairTensorInterval (P : SSetPair.{u}) : SSetPair.{u} :=
  SSetPair.of (P.hom ▷ (Δ[1] : SSet.{u}))

/-- The projection `P ⊗ Δ[1] ⟶ P` as a morphism of pairs. -/
noncomputable def pairTensorIntervalFst (P : SSetPair.{u}) : pairTensorInterval P ⟶ P :=
  SSetPair.homMk (fst P.left (Δ[1] : SSet.{u})) (fst P.right (Δ[1] : SSet.{u}))
    (whiskerRight_fst P.hom _).symm

/-- The inclusion `ι₀ : P ⟶ P ⊗ Δ[1]` as a morphism of pairs. -/
noncomputable def pairTensorIntervalι₀ (P : SSetPair.{u}) : P ⟶ pairTensorInterval P :=
  SSetPair.homMk SSet.ι₀ SSet.ι₀ (SSet.ι₀_comp P.hom)

/-- The inclusion `ι₁ : P ⟶ P ⊗ Δ[1]` as a morphism of pairs. -/
noncomputable def pairTensorIntervalι₁ (P : SSetPair.{u}) : P ⟶ pairTensorInterval P :=
  SSetPair.homMk SSet.ι₁ SSet.ι₁ (SSet.ι₁_comp P.hom)

/-- The first component of the projection `P ⊗ Δ[1] ⟶ P` is the projection `P.left ⊗ Δ[1] ⟶
P.left`. -/
@[simp] lemma pairTensorIntervalFst_left (P : SSetPair.{u}) :
    (pairTensorIntervalFst P).left = fst P.left (Δ[1] : SSet.{u}) := rfl

/-- The second component of the projection `P ⊗ Δ[1] ⟶ P` is the projection `P.right ⊗ Δ[1] ⟶
P.right`. -/
@[simp] lemma pairTensorIntervalFst_right (P : SSetPair.{u}) :
    (pairTensorIntervalFst P).right = fst P.right (Δ[1] : SSet.{u}) := rfl

/-- The inclusion `ι₀ : P ⟶ P ⊗ Δ[1]` is a section of the projection. -/
lemma pairTensorIntervalι₀_fst (P : SSetPair.{u}) :
    pairTensorIntervalι₀ P ≫ pairTensorIntervalFst P = 𝟙 P :=
  MorphismProperty.Arrow.Hom.ext (SSet.ι₀_fst _) (SSet.ι₀_fst _)

/-- The inclusion `ι₁ : P ⟶ P ⊗ Δ[1]` is a section of the projection. -/
lemma pairTensorIntervalι₁_fst (P : SSetPair.{u}) :
    pairTensorIntervalι₁ P ≫ pairTensorIntervalFst P = 𝟙 P :=
  MorphismProperty.Arrow.Hom.ext (SSet.ι₁_fst _) (SSet.ι₁_fst _)

/-- The projection `P ⊗ Δ[1] ⟶ P` induces isomorphisms on relative homology: it induces
isomorphisms on the homology of both members of the pair, so the five lemma applies. -/
theorem isIso_homologyMap_pairTensorIntervalFst (P : SSetPair.{u}) (n : ℕ) :
    IsIso (SSetPair.homologyMap (pairTensorIntervalFst P) R n) :=
  isIso_homologyMap_pair_of_isIso_left_right R _
    (fun m => by
      rw [pairTensorIntervalFst_left]
      exact isIso_homologyMap_fst_stdSimplex_one R P.left m)
    (fun m => by
      rw [pairTensorIntervalFst_right]
      exact isIso_homologyMap_fst_stdSimplex_one R P.right m) n

/-- Homotopy invariance of relative simplicial homology: if `φ, ψ : P ⟶ Q` are morphisms of pairs
and `(H', H) : P ⊗ Δ[1] ⟶ Q` is a morphism of pairs (that is, `H : P.right ⊗ Δ[1] ⟶ Q.right` and
`H' : P.left ⊗ Δ[1] ⟶ Q.left` are compatible with `P.hom ▷ Δ[1]` and `Q.hom`) restricting to `φ`
along `ι₀` and to `ψ` along `ι₁`, then `φ` and `ψ` induce the same map on relative homology.
Indeed, `ι₀` and `ι₁` are both sections of the projection `P ⊗ Δ[1] ⟶ P`, which is an isomorphism
on relative homology, so they induce the same map `Hₙ(P) ⟶ Hₙ(P ⊗ Δ[1])`. -/
theorem homologyMap_pair_eq_of_homotopy {P Q : SSetPair.{u}} {φ ψ : P ⟶ Q}
    (H : (P.right ⊗ Δ[1] : SSet.{u}) ⟶ Q.right) (H' : (P.left ⊗ Δ[1] : SSet.{u}) ⟶ Q.left)
    (h₀ : SSet.ι₀ ≫ H = φ.right) (h₁ : SSet.ι₁ ≫ H = ψ.right)
    (hH : (P.hom ▷ (Δ[1] : SSet.{u})) ≫ H = H' ≫ Q.hom) (n : ℕ) :
    SSetPair.homologyMap φ R n = SSetPair.homologyMap ψ R n := by
  let Hp : pairTensorInterval P ⟶ Q := SSetPair.homMk H' H hH.symm
  -- the left components of the homotopy restrict to those of `φ` and `ψ` since `Q.hom` is mono
  have e₀ : φ = pairTensorIntervalι₀ P ≫ Hp := by
    refine MorphismProperty.Arrow.Hom.ext ?_ h₀.symm
    rw [← cancel_mono Q.hom]
    change φ.left ≫ Q.hom = (SSet.ι₀ ≫ H') ≫ Q.hom
    rw [Category.assoc, ← hH, ← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀]
    exact MorphismProperty.Arrow.w φ
  have e₁ : ψ = pairTensorIntervalι₁ P ≫ Hp := by
    refine MorphismProperty.Arrow.Hom.ext ?_ h₁.symm
    rw [← cancel_mono Q.hom]
    change ψ.left ≫ Q.hom = (SSet.ι₁ ≫ H') ≫ Q.hom
    rw [Category.assoc, ← hH, ← Category.assoc, SSet.ι₁_comp, Category.assoc, h₁]
    exact MorphismProperty.Arrow.w ψ
  have := isIso_homologyMap_pairTensorIntervalFst R P n
  have key : SSetPair.homologyMap (pairTensorIntervalι₀ P) R n =
      SSetPair.homologyMap (pairTensorIntervalι₁ P) R n := by
    rw [← cancel_mono (SSetPair.homologyMap (pairTensorIntervalFst P) R n),
      ← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, pairTensorIntervalι₀_fst,
      pairTensorIntervalι₁_fst]
  rw [e₀, e₁, SSetPair.homologyMap_comp, SSetPair.homologyMap_comp, key]


end Relative


section Fibre

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate d)

/-- The first projection `Yσ ⟶ X`, with type stated in terms of `fibre`. -/
abbrev FiberTriv.fstMap : fibre f σ ⟶ X := pullback.fst f (cellMap σ)

/-- The second projection `Yσ ⟶ Δ[d]`, with type stated in terms of `fibre`. -/
abbrev FiberTriv.sndMap : fibre f σ ⟶ (Δ[d] : SSet.{u}) := pullback.snd f (cellMap σ)

/-- Two maps into the pullback `Yσ` are equal if their two projections are. -/
theorem FiberTriv.fibre_hom_ext {T : SSet.{u}} {a b : T ⟶ fibre f σ}
    (h₁ : a ≫ fstMap f σ = b ≫ fstMap f σ)
    (h₂ : a ≫ sndMap f σ = b ≫ sndMap f σ) : a = b :=
  pullback.hom_ext h₁ h₂

/-- The map into `Yσ` with given projections. -/
abbrev FiberTriv.fibreLift {T : SSet.{u}} (a : T ⟶ X) (b : T ⟶ (Δ[d] : SSet.{u}))
    (w : a ≫ f = b ≫ cellMap σ) : T ⟶ fibre f σ := pullback.lift a b w

/-- The first projection of `fibreLift`. -/
theorem FiberTriv.fibreLift_fst {T : SSet.{u}} (a : T ⟶ X) (b : T ⟶ (Δ[d] : SSet.{u}))
    (w : a ≫ f = b ≫ cellMap σ) : fibreLift f σ a b w ≫ fstMap f σ = a :=
  pullback.lift_fst a b w

/-- The second projection of `fibreLift`. -/
theorem FiberTriv.fibreLift_snd {T : SSet.{u}} (a : T ⟶ X) (b : T ⟶ (Δ[d] : SSet.{u}))
    (w : a ≫ f = b ≫ cellMap σ) : fibreLift f σ a b w ≫ sndMap f σ = b :=
  pullback.lift_snd a b w

/-- The first projection of a simplex of a lift into `Yσ`. -/
theorem FiberTriv.fibreFst_lift {T : SSet.{u}} (a : T ⟶ X) (b : T ⟶ (Δ[d] : SSet.{u}))
    (w : a ≫ f = b ≫ cellMap σ) {m : ℕ} (z : T _⦋m⦌) :
    fibreFst f σ ((pullback.lift a b w).app (op ⦋m⦌) z) = a.app (op ⦋m⦌) z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst a b w) (op ⦋m⦌)) z

/-- The second projection of a simplex of a lift into `Yσ`. -/
theorem FiberTriv.fibreSnd_lift {T : SSet.{u}} (a : T ⟶ X) (b : T ⟶ (Δ[d] : SSet.{u}))
    (w : a ≫ f = b ≫ cellMap σ) {m : ℕ} (z : T _⦋m⦌) :
    fibreSnd f σ ((pullback.lift a b w).app (op ⦋m⦌) z) = b.app (op ⦋m⦌) z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd a b w) (op ⦋m⦌)) z

/-- The first projection of `Yσ` is compatible with the simplicial operators. -/
theorem FiberTriv.fibreFst_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (z : (fibre f σ) _⦋m⦌) :
    fibreFst f σ ((fibre f σ).map θ.op z) = X.map θ.op (fibreFst f σ z) :=
  NatTrans.naturality_apply (pullback.fst f (cellMap σ)) θ.op z

/-- The second projection of `Yσ` is compatible with the simplicial operators. -/
theorem FiberTriv.fibreSnd_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (z : (fibre f σ) _⦋m⦌) :
    fibreSnd f σ ((fibre f σ).map θ.op z) = (Δ[d] : SSet.{u}).map θ.op (fibreSnd f σ z) :=
  NatTrans.naturality_apply (pullback.snd f (cellMap σ)) θ.op z

end Fibre

open FiberTriv

/-- A simplicial homotopy from a morphism `H : X ⊗ Δ[1] ⟶ Y` inducing `f` and `g`. -/
def FiberTriv.mkHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) : SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- If `g ≫ π = h ≫ S.ι` then the range of `g` lies in the preimage of `S` under `π`. -/
theorem FiberTriv.range_le_preimage {P X B' : SSet.{u}} (π : X ⟶ B') (S : B'.Subcomplex) (g : P ⟶ X)
    (h : P ⟶ (S : SSet.{u})) (w : g ≫ π = h ≫ S.ι) : SSet.Subcomplex.range g ≤ S.preimage π := by
  rintro n _ ⟨x, rfl⟩
  have := ConcreteCategory.congr_hom (NatTrans.congr_app w n) x
  show π.app n (g.app n x) ∈ S.obj n
  rw [show π.app n (g.app n x) = (S.ι.app n (h.app n x)) from this]
  exact (h.app n x).2

section Faces

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (τ : Y.nonDegenerate d)
  (i : Fin (d + 2)) (hτ : τ.1 = Y.δ i σ.1)

include hτ in
/-- The characteristic map of a face is the composite of the face inclusion `δ i : Δ[d] ⟶ Δ[d + 1]`
and the characteristic map. -/
theorem cellMap_face : cellMap τ = SSet.stdSimplex.δ i ≫ cellMap σ := by
  rw [cellMap, cellMap, hτ]
  exact (SSet.yonedaEquiv_symm_naturality_left _ _).symm

/-- The map `Yτ ⟶ Yσ` of simplicial sets induced by the face inclusion `δ i : Δ[d] ⟶ Δ[d + 1]`
(pasting of pullback squares): `(x, α) ↦ (x, δ i ∘ α)`. -/
noncomputable def fibreFaceMap : fibre f τ ⟶ fibre f σ :=
  fibreLift f σ (fstMap f τ) (sndMap f τ ≫ SSet.stdSimplex.δ i) (by
    rw [Category.assoc, ← cellMap_face σ τ i hτ]
    exact pullback.condition)

/-- The first projection of `fibreFaceMap`. -/
theorem fibreFaceMap_comp_fst : fibreFaceMap f σ τ i hτ ≫ fstMap f σ = fstMap f τ :=
  fibreLift_fst _ _ _ _ _

/-- The second projection of `fibreFaceMap` is the second projection followed by the face `δ i`. -/
theorem fibreFaceMap_comp_snd :
    fibreFaceMap f σ τ i hτ ≫ sndMap f σ = sndMap f τ ≫ SSet.stdSimplex.δ i :=
  fibreLift_snd _ _ _ _ _

end Faces


section HornDef

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (i : Fin (d + 2))

/-- The subcomplex `Y_{Λ_i} ⊆ Yσ`: the preimage, under the second projection `Yσ ⟶ Δ[d + 1]`,
of the horn `Λ[d + 1, i] ⊆ Δ[d + 1]`. -/
def fibreHorn : (fibre f σ).Subcomplex :=
  (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).preimage (sndMap f σ)

/-- A simplex of `Yσ` lies in `Y_{Λ_i}` iff its image in `Δ[d + 1]` lies in the horn
`Λ[d + 1, i]`. -/
theorem mem_fibreHorn_iff {m : SimplexCategoryᵒᵖ} (z : (fibre f σ).obj m) :
    z ∈ (fibreHorn f σ i).obj m ↔
      (sndMap f σ).app m z ∈ (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).obj m :=
  Iff.rfl

/-- The horn part `Y_{Λ_i}` of the fibre is contained in the boundary part `∂Yσ`, since the horn
`Λ[d + 1, i]` is contained in the boundary `∂Δ[d + 1]`. -/
theorem fibreHorn_le_fibreBoundary : fibreHorn f σ i ≤ fibreBoundary f σ :=
  SSet.Subcomplex.preimage_monotone (sndMap f σ) (Kunneth.horn_le_boundary d i)

/-- The pair `(Y_{Λ_i} ⊆ ∂Yσ)`: the Y-side analogue of
`kunnethHornPair d i K = (Λ[d + 1, i] ⊗ K ⊆ ∂Δ[d + 1] ⊗ K)`.  Its larger member is the boundary
`∂Yσ`, the smaller member is the preimage `Y_{Λ_i}` of the horn. -/
def fibreHornPair : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (fibreHorn_le_fibreBoundary f σ i))

end HornDef

section Excision

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate (d + 1))
  (τ : Y.nonDegenerate d) (i : Fin (d + 2)) (hτ : τ.1 = Y.δ i σ.1)

/-- The face map `Yτ ⟶ Yσ` lands in the boundary `∂Yσ`: it lies over `δ i`, which factors through
`∂Δ[d + 1]`.  This is the corestriction of `fibreFaceMap` to `∂Yσ`. -/
def fibreExcisionRight : fibre f τ ⟶ ((fibreBoundary f σ : (fibre f σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift (fibreFaceMap f σ τ i hτ)
    (range_le_preimage (sndMap f σ) ∂Δ[d + 1] _ (sndMap f τ ≫ SSet.boundary.ι i) (by
      rw [fibreFaceMap_comp_snd, Category.assoc, SSet.boundary.ι_ι]))

/-- The corestriction `fibreExcisionRight` followed by the inclusion `∂Yσ ⊆ Yσ` is the face map
`fibreFaceMap : Yτ ⟶ Yσ`. -/
theorem fibreExcisionRight_ι :
    fibreExcisionRight f σ τ i hτ ≫ (fibreBoundary f σ).ι = fibreFaceMap f σ τ i hτ :=
  SSet.Subcomplex.lift_ι _ _

/-- The restriction of the face map `Yτ ⟶ Yσ` to the boundary `∂Yτ` has range in `Y_{Λ_i}`: the
face `δ i` sends `∂Δ[d]` into `Λ[d + 1, i]`. -/
theorem range_fibreBoundary_ι_comp_fibreFaceMap_le :
    SSet.Subcomplex.range ((fibreBoundary f τ).ι ≫ fibreFaceMap f σ τ i hτ) ≤ fibreHorn f σ i := by
  rintro n _ ⟨⟨x, hx⟩, rfl⟩
  have h1 : (sndMap f σ).app n ((fibreFaceMap f σ τ i hτ).app n x) =
      (SSet.stdSimplex.δ i).app n ((sndMap f τ).app n x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibreFaceMap_comp_snd f σ τ i hτ) n) x
  show (sndMap f σ).app n ((fibreFaceMap f σ τ i hτ).app n x) ∈
    (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).obj n
  rw [h1]
  exact Kunneth.range_boundary_ι_δ_le_horn d i n ⟨⟨(sndMap f τ).app n x, hx⟩, rfl⟩

/-- The restriction of the face map `Yτ ⟶ Yσ` to the boundary `∂Yτ`, with values in `Y_{Λ_i}`. -/
def fibreExcisionLeft : ((fibreBoundary f τ : (fibre f τ).Subcomplex) : SSet.{u}) ⟶
    ((fibreHorn f σ i : (fibre f σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreBoundary f τ).ι ≫ fibreFaceMap f σ τ i hτ)
    (range_fibreBoundary_ι_comp_fibreFaceMap_le f σ τ i hτ)

/-- The restriction `fibreExcisionLeft` followed by the inclusion `Y_{Λ_i} ⊆ Yσ` is the inclusion
`∂Yτ ⊆ Yτ` followed by `fibreFaceMap`. -/
theorem fibreExcisionLeft_ι :
    fibreExcisionLeft f σ τ i hτ ≫ (fibreHorn f σ i).ι =
      (fibreBoundary f τ).ι ≫ fibreFaceMap f σ τ i hτ :=
  SSet.Subcomplex.lift_ι _ _

/-- The morphism of pairs `(∂Yτ ⊆ Yτ) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)` induced by the face map `Yτ ⟶ Yσ` of
`τ = d_i σ` (for the face `δ i : Δ[d] ⟶ Δ[d + 1]`, which maps `∂Δ[d]` into `Λ[d + 1, i]` and `Δ[d]`
into `∂Δ[d + 1]`): the Y-side analogue of `kunnethExcisionMap`.  Its right component is the
corestriction of `fibreFaceMap` to `∂Yσ`, its left component the restriction of `fibreFaceMap` to
`∂Yτ → Y_{Λ_i}`. -/
def fibreExcisionPair : cellPair f τ ⟶ fibreHornPair f σ i :=
  SSetPair.homMk (fibreExcisionLeft f σ τ i hτ) (fibreExcisionRight f σ τ i hτ) (by
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    change (fibreExcisionLeft f σ τ i hτ ≫
        SSet.Subcomplex.homOfLE (fibreHorn_le_fibreBoundary f σ i)) ≫ (fibreBoundary f σ).ι =
      ((fibreBoundary f τ).ι ≫ fibreExcisionRight f σ τ i hτ) ≫ (fibreBoundary f σ).ι
    rw [Category.assoc, Category.assoc, SSet.Subcomplex.homOfLE_ι, fibreExcisionRight_ι,
      fibreExcisionLeft_ι])

/-- The left component of `fibreExcisionPair` is the restriction of the face map to the
boundaries, `fibreExcisionLeft`. -/
@[simp] theorem fibreExcisionPair_left :
    (fibreExcisionPair f σ τ i hτ).left = fibreExcisionLeft f σ τ i hτ :=
  rfl

/-- The right component of `fibreExcisionPair` is the corestriction `fibreExcisionRight` of the
face map. -/
@[simp] theorem fibreExcisionPair_right :
    (fibreExcisionPair f σ τ i hτ).right = fibreExcisionRight f σ τ i hτ :=
  rfl

end Excision

section ExcisionIso

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate (d + 1))
  (τ : Y.nonDegenerate d) (i : Fin (d + 2)) (hτ : τ.1 = Y.δ i σ.1)

/-- The first component of the image of a simplex under the face map `fibreFaceMap` is unchanged:
`(x, α) ↦ (x, δ i ∘ α)`. -/
theorem FiberTriv.fibreFst_fibreFaceMap {m : ℕ} (z : (fibre f τ) _⦋m⦌) :
    fibreFst f σ ((fibreFaceMap f σ τ i hτ).app (op ⦋m⦌) z) = fibreFst f τ z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fibreFaceMap_comp_fst f σ τ i hτ) (op ⦋m⦌)) z

/-- The second component of the image of a simplex under the face map `fibreFaceMap` is
composed with the face `δ i`: `(x, α) ↦ (x, δ i ∘ α)`. -/
theorem FiberTriv.fibreSnd_fibreFaceMap {m : ℕ} (z : (fibre f τ) _⦋m⦌) :
    fibreSnd f σ ((fibreFaceMap f σ τ i hτ).app (op ⦋m⦌) z) =
      (SSet.stdSimplex.δ i).app (op ⦋m⦌) (fibreSnd f τ z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fibreFaceMap_comp_snd f σ τ i hτ) (op ⦋m⦌)) z

/-- The monotone map underlying `δ i ∘ α` is `i.succAbove ∘ α`. -/
theorem FiberTriv.asOrderHom_stdSimplex_δ {m : ℕ} (α : (Δ[d] : SSet.{u}) _⦋m⦌) (j : Fin (m + 1)) :
    SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ i).app (op ⦋m⦌) α) j =
      i.succAbove (SSet.stdSimplex.asOrderHom α j) :=
  rfl

/-- A simplex `z = (x, α)` of `Yτ` lies outside `∂Yτ` iff the monotone map underlying `α` is
surjective. -/
theorem FiberTriv.mem_compl_range_cellPair_hom_iff {m : ℕ} (z : (fibre f τ) _⦋m⦌) :
    z ∈ (Set.range ((cellPair f τ).hom.app (op ⦋m⦌)))ᶜ ↔
      Function.Surjective (SSet.stdSimplex.asOrderHom (fibreSnd f τ z)) := by
  exact (not_congr (cellPair_mem_range_iff f z)).trans
    (not_not.trans SimplexCategory.epi_iff_surjective)

/-- A simplex `w = (x, β)` of `∂Yσ` lies outside `Y_{Λ_i}` iff the range of the monotone map
underlying `β` together with `i` is all of `Fin (d + 2)`. -/
theorem FiberTriv.mem_compl_range_fibreHornPair_hom_iff {m : ℕ}
    (w : ((fibreBoundary f σ : (fibre f σ).Subcomplex) : SSet.{u}) _⦋m⦌) :
    w ∈ (Set.range ((fibreHornPair f σ i).hom.app (op ⦋m⦌)))ᶜ ↔
      Set.range (SSet.stdSimplex.asOrderHom (fibreSnd f σ w.1)) ∪ {i} = Set.univ := by
  have key : w ∈ Set.range ((fibreHornPair f σ i).hom.app (op ⦋m⦌)) ↔
      w.1 ∈ (fibreHorn f σ i).obj (op ⦋m⦌) := by
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact hy
    · intro hw
      exact ⟨⟨w.1, hw⟩, rfl⟩
  have key' : w.1 ∈ (fibreHorn f σ i).obj (op ⦋m⦌) ↔
      Set.range (SSet.stdSimplex.asOrderHom (fibreSnd f σ w.1)) ∪ {i} ≠ Set.univ :=
    (mem_fibreHorn_iff f σ i w.1).trans (SSet.mem_horn_iff i _)
  exact (not_congr (key.trans key')).trans not_not

/-- **Excision for the `i`-th face.**  The face map `Yτ ⟶ ∂Yσ` (for `τ = d_i σ`) is, in every
simplicial degree `k`, a bijection from the `k`-simplices of `Yτ` not in `∂Yτ` onto the
`k`-simplices of `∂Yσ` not in `Y_{Λ_i}`: both sets consist of the pairs `(x, β)` with
`β : ⦋k⦌ ⟶ ⦋d⦌` surjective and `f x = β^* τ`, resp. `(x, δ i ∘ β)`. -/
theorem fibreExcisionPair_bijOn (k : ℕ) :
    Set.BijOn ((fibreExcisionPair f σ τ i hτ).right.app (op ⦋k⦌))
      (Set.range ((cellPair f τ).hom.app (op ⦋k⦌)))ᶜ
      (Set.range ((fibreHornPair f σ i).hom.app (op ⦋k⦌)))ᶜ := by
  -- the underlying simplex of the image of `z` under the right component is its image under
  -- `fibreFaceMap`
  have hval : ∀ z : (fibre f τ) _⦋k⦌,
      ((fibreExcisionPair f σ τ i hτ).right.app (op ⦋k⦌) z).1 =
        (fibreFaceMap f σ τ i hτ).app (op ⦋k⦌) z := fun z => rfl
  refine ⟨?_, ?_, ?_⟩
  · -- maps to: `δ i ∘ α` has range `{i}ᶜ` when `α` is surjective
    intro (z : (fibre f τ) _⦋k⦌) hz
    have hz' := (mem_compl_range_cellPair_hom_iff f τ z).1 hz
    refine (mem_compl_range_fibreHornPair_hom_iff f σ i _).2 ?_
    show Set.range (SSet.stdSimplex.asOrderHom
      (fibreSnd f σ ((fibreFaceMap f σ τ i hτ).app (op ⦋k⦌) z))) ∪ {i} = Set.univ
    rw [fibreSnd_fibreFaceMap, Set.eq_univ_iff_forall]
    intro j
    by_cases hj : j = i
    · exact Or.inr hj
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      obtain ⟨l, hl⟩ := hz' j'
      exact Or.inl ⟨l, by rw [asOrderHom_stdSimplex_δ, hl]⟩
  · -- injective: `x` is kept and `i.succAbove` is injective
    intro (z : (fibre f τ) _⦋k⦌) _ (z' : (fibre f τ) _⦋k⦌) _ h
    have h1 : (fibreFaceMap f σ τ i hτ).app (op ⦋k⦌) z =
        (fibreFaceMap f σ τ i hτ).app (op ⦋k⦌) z' := congrArg Subtype.val h
    apply fibre_simplex_ext
    · rw [← fibreFst_fibreFaceMap f σ τ i hτ z, ← fibreFst_fibreFaceMap f σ τ i hτ z', h1]
    · have h2 := congrArg (fibreSnd f σ) h1
      rw [fibreSnd_fibreFaceMap, fibreSnd_fibreFaceMap] at h2
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact Fin.succAbove_right_injective (congrFun (congrArg DFunLike.coe h2) l)
  · -- surjective: a simplex of `∂Yσ` not in `Y_{Λ_i}` has `Δ[d + 1]`-component missing exactly `i`
    intro w hw
    have hw' := (mem_compl_range_fibreHornPair_hom_iff f σ i w).1 hw
    rw [Set.eq_univ_iff_forall] at hw'
    have hnsurj : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom (fibreSnd f σ w.1)) := w.2
    have h0 : ∀ j, SSet.stdSimplex.asOrderHom (fibreSnd f σ w.1) j ≠ i := by
      intro j hj
      apply hnsurj
      intro l
      rcases hw' l with hl | hl
      · exact hl
      · exact ⟨j, hj.trans hl.symm⟩
    obtain ⟨θ', hθ'⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
      (SSet.stdSimplex.objEquiv (fibreSnd f σ w.1)) i h0
    have hαβ : (SSet.stdSimplex.δ i).app (op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm θ') =
        fibreSnd f σ w.1 := by
      show SSet.stdSimplex.objEquiv.symm (θ' ≫ SimplexCategory.δ i) = _
      rw [← hθ']
      exact Equiv.symm_apply_apply _ _
    have hαsurj : Function.Surjective (SSet.stdSimplex.asOrderHom
        (SSet.stdSimplex.objEquiv.symm θ' : (Δ[d] : SSet.{u}) _⦋k⦌)) := by
      intro l
      rcases hw' (i.succAbove l) with ⟨j, hj⟩ | hl
      · refine ⟨j, Fin.succAbove_right_injective (p := i) ?_⟩
        rw [← hj, ← hαβ]
        rfl
      · exact absurd (Set.mem_singleton_iff.1 hl) (Fin.succAbove_ne i l)
    have hcond : f.app (op ⦋k⦌) (fibreFst f σ w.1) =
        (cellMap τ).app (op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm θ') := by
      rw [fibre_simplex_condition f w.1, ← hαβ, cellMap_face σ τ i hτ]
      rfl
    obtain ⟨z, hz₁, hz₂⟩ := fibre_simplex_exists f (σ := τ) (fibreFst f σ w.1)
      (SSet.stdSimplex.objEquiv.symm θ') hcond
    refine ⟨z, (mem_compl_range_cellPair_hom_iff f τ z).2 (hz₂ ▸ hαsurj), ?_⟩
    apply Subtype.ext
    rw [hval]
    apply fibre_simplex_ext
    · rw [fibreFst_fibreFaceMap, hz₁]
    · rw [fibreSnd_fibreFaceMap, hz₂, hαβ]

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- The excision morphism of pairs `(∂Yτ ⊆ Yτ) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)` induces isomorphisms on relative
homology (excision, from `fibreExcisionPair_bijOn`). -/
instance isIso_homologyMap_fibreExcisionPair (n : ℕ) :
    IsIso (SSetPair.homologyMap (fibreExcisionPair f σ τ i hτ) R n) :=
  Kunneth.isIso_homologyMap_of_bijOn R _ (fun k => fibreExcisionPair_bijOn f σ τ i hτ k) n

end ExcisionIso

section Aux

variable (d : ℕ) (i : Fin (d + 2))

/-- The restriction `∂Δ[d] ⟶ Λ[d + 1, i]` of the face map `δ i` followed by the inclusion of the
horn is the inclusion of `∂Δ[d]` followed by `δ i`. -/
theorem FiberTriv.boundaryToHorn_comp_ι :
    Kunneth.boundaryToHorn.{u} d i ≫ (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι =
      (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ SSet.stdSimplex.δ i :=
  SSet.Subcomplex.lift_ι _ _

/-- The inclusion `Λ[d + 1, i] ⟶ ∂Δ[d + 1]` followed by the inclusion of the boundary is the
inclusion of the horn. -/
theorem FiberTriv.hornToBoundary_comp_ι :
    Kunneth.hornToBoundary.{u} d i ≫ (∂Δ[d + 1] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι =
      (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι :=
  SSet.Subcomplex.homOfLE_ι (Kunneth.horn_le_boundary d i)

end Aux

section OverPair

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (i : Fin (d + 2))
  {K : SSet.{u}} (g : (Δ[d] : SSet.{u}) ⊗ K ⟶ fibre f σ)
  (hg : g ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i)

/-- The corestriction of `g : Δ[d] ⊗ K ⟶ Yσ`, a map over `δ i`, to `∂Yσ`: it lies over `δ i`, which
factors through `∂Δ[d + 1]`. -/
def overPairRight :
    (Δ[d] : SSet.{u}) ⊗ K ⟶ ((fibreBoundary f σ : (fibre f σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift g
    (range_le_preimage (sndMap f σ) ∂Δ[d + 1] g (fst _ _ ≫ SSet.boundary.ι i) (by
      rw [hg, Category.assoc, SSet.boundary.ι_ι]))

/-- The corestriction `overPairRight` followed by the inclusion `∂Yσ ⊆ Yσ` is `g`. -/
theorem overPairRight_ι : overPairRight f σ i g hg ≫ (fibreBoundary f σ).ι = g :=
  SSet.Subcomplex.lift_ι _ _

/-- The restriction of `g : Δ[d] ⊗ K ⟶ Yσ`, a map over `δ i`, to `∂Δ[d] ⊗ K ⟶ Y_{Λ_i}`: the face
`δ i` sends `∂Δ[d]` into `Λ[d + 1, i]`. -/
def overPairLeft :
    ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ K ⟶
      ((fibreHorn f σ i : (fibre f σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ K ≫ g)
    (range_le_preimage (sndMap f σ) Λ[d + 1, i] _ (fst _ _ ≫ Kunneth.boundaryToHorn d i) (by
      rw [Category.assoc, hg, ← Category.assoc, whiskerRight_fst, Category.assoc, Category.assoc,
        boundaryToHorn_comp_ι]))

/-- The restriction `overPairLeft` followed by the inclusion `Y_{Λ_i} ⊆ Yσ` is `g` precomposed with
the inclusion `∂Δ[d] ⊗ K ⊆ Δ[d] ⊗ K`. -/
theorem overPairLeft_ι :
    overPairLeft f σ i g hg ≫ (fibreHorn f σ i).ι =
      (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ K ≫ g :=
  SSet.Subcomplex.lift_ι _ _

/-- The morphism of pairs `(∂Δ[d] ⊗ K ⊆ Δ[d] ⊗ K) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)` induced by a map
`g : Δ[d] ⊗ K ⟶ Yσ` lying over the face `δ i : Δ[d] ⟶ Δ[d + 1]` (that is,
`g ≫ sndMap f σ = fst ≫ δ i`): its right component is the corestriction of `g` to `∂Yσ`, its left
component the restriction of `g` to `∂Δ[d] ⊗ K ⟶ Y_{Λ_i}`. -/
def overPair : kunnethPair d K ⟶ fibreHornPair f σ i :=
  SSetPair.homMk (overPairLeft f σ i g hg) (overPairRight f σ i g hg) (by
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    change (overPairLeft f σ i g hg ≫
        SSet.Subcomplex.homOfLE (fibreHorn_le_fibreBoundary f σ i)) ≫ (fibreBoundary f σ).ι =
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ K ≫ overPairRight f σ i g hg) ≫
        (fibreBoundary f σ).ι
    rw [Category.assoc, Category.assoc, SSet.Subcomplex.homOfLE_ι, overPairRight_ι,
      overPairLeft_ι])

/-- The left component of `overPair` is the restriction `overPairLeft` of `g` to `∂Δ[d] ⊗ K`. -/
@[simp] theorem overPair_left : (overPair f σ i g hg).left = overPairLeft f σ i g hg := rfl

/-- The right component of `overPair` is the corestriction `overPairRight` of `g` to `∂Yσ`. -/
@[simp] theorem overPair_right : (overPair f σ i g hg).right = overPairRight f σ i g hg := rfl

end OverPair

section Homotopy

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (i : Fin (d + 2))
  {K : SSet.{u}} (h : ((Δ[d] : SSet.{u}) ⊗ K) ⊗ (Δ[1] : SSet.{u}) ⟶ fibre f σ)
  (hh : h ≫ sndMap f σ = fst _ _ ≫ fst _ _ ≫ SSet.stdSimplex.δ i)

/-- The corestriction of a homotopy `h : (Δ[d] ⊗ K) ⊗ Δ[1] ⟶ Yσ`, all of whose stages lie over the
face `δ i`, to `∂Yσ`. -/
def overHomotopyRight :
    ((Δ[d] : SSet.{u}) ⊗ K) ⊗ (Δ[1] : SSet.{u}) ⟶
      ((fibreBoundary f σ : (fibre f σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift h
    (range_le_preimage (sndMap f σ) ∂Δ[d + 1] h (fst _ _ ≫ fst _ _ ≫ SSet.boundary.ι i) (by
      rw [hh, Category.assoc, Category.assoc, SSet.boundary.ι_ι]))

/-- The corestriction `overHomotopyRight` followed by the inclusion `∂Yσ ⊆ Yσ` is `h`. -/
theorem overHomotopyRight_ι : overHomotopyRight f σ i h hh ≫ (fibreBoundary f σ).ι = h :=
  SSet.Subcomplex.lift_ι _ _

/-- The restriction of a homotopy `h : (Δ[d] ⊗ K) ⊗ Δ[1] ⟶ Yσ`, all of whose stages lie over the
face `δ i`, to `(∂Δ[d] ⊗ K) ⊗ Δ[1] ⟶ Y_{Λ_i}`: the face `δ i` sends `∂Δ[d]` into `Λ[d + 1, i]`. -/
def overHomotopyLeft :
    (((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ K) ⊗ (Δ[1] : SSet.{u}) ⟶
      ((fibreHorn f σ i : (fibre f σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift
    (((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ K) ▷ (Δ[1] : SSet.{u}) ≫ h)
    (range_le_preimage (sndMap f σ) Λ[d + 1, i] _
      (fst _ _ ≫ fst _ _ ≫ Kunneth.boundaryToHorn d i) (by
        rw [Category.assoc, hh, ← Category.assoc, whiskerRight_fst, Category.assoc,
          whiskerRight_fst_assoc, Category.assoc, Category.assoc, boundaryToHorn_comp_ι]))

/-- The restriction `overHomotopyLeft` followed by the inclusion `Y_{Λ_i} ⊆ Yσ` is `h`
precomposed with the inclusion of `(∂Δ[d] ⊗ K) ⊗ Δ[1]`. -/
theorem overHomotopyLeft_ι :
    overHomotopyLeft f σ i h hh ≫ (fibreHorn f σ i).ι =
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ K) ▷ (Δ[1] : SSet.{u}) ≫ h :=
  SSet.Subcomplex.lift_ι _ _

/-- **Homotopy invariance for maps over a face.**  Two maps `g₀, g₁ : Δ[d] ⊗ K ⟶ Yσ` lying over the
face `δ i : Δ[d] ⟶ Δ[d + 1]` which are simplicially homotopic through maps over `δ i` induce the
same map on relative homology, as morphisms of pairs
`(∂Δ[d] ⊗ K ⊆ Δ[d] ⊗ K) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)`.
This is homotopy invariance of relative homology for the morphism of pairs formed by the
corestriction of the homotopy to `∂Yσ` and its restriction to `(∂Δ[d] ⊗ K) ⊗ Δ[1] ⟶ Y_{Λ_i}`. -/
theorem homologyMap_overPair_eq_of_overHomotopy {C : Type*} [Category* C] [Abelian C]
    [HasCoproducts.{u} C] (R : C) {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ}
    (σ : Y.nonDegenerate (d + 1)) (i : Fin (d + 2)) {K : SSet.{u}}
    (g₀ g₁ : (Δ[d] : SSet.{u}) ⊗ K ⟶ fibre f σ)
    (hg₀ : g₀ ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i)
    (hg₁ : g₁ ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i)
    (H : OverHomotopy (sndMap f σ) (fst _ _ ≫ SSet.stdSimplex.δ i) g₀ g₁) (n : ℕ) :
    SSetPair.homologyMap (overPair f σ i g₀ hg₀) R n =
      SSetPair.homologyMap (overPair f σ i g₁ hg₁) R n := by
  have h₀ : SSet.ι₀ ≫ overHomotopyRight f σ i H.homotopy.h H.over =
      (overPair f σ i g₀ hg₀).right := by
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    rw [Category.assoc, overHomotopyRight_ι, H.homotopy.h₀]
    exact (overPairRight_ι f σ i g₀ hg₀).symm
  have h₁ : SSet.ι₁ ≫ overHomotopyRight f σ i H.homotopy.h H.over =
      (overPair f σ i g₁ hg₁).right := by
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    rw [Category.assoc, overHomotopyRight_ι, H.homotopy.h₁]
    exact (overPairRight_ι f σ i g₁ hg₁).symm
  have hH : (kunnethPair d K).hom ▷ (Δ[1] : SSet.{u}) ≫
        overHomotopyRight f σ i H.homotopy.h H.over =
      overHomotopyLeft f σ i H.homotopy.h H.over ≫ (fibreHornPair f σ i).hom := by
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    change (∂Δ[d].ι ▷ K) ▷ (Δ[1] : SSet.{u}) ≫ overHomotopyRight f σ i H.homotopy.h H.over ≫
        (fibreBoundary f σ).ι =
      (overHomotopyLeft f σ i H.homotopy.h H.over ≫
        SSet.Subcomplex.homOfLE (fibreHorn_le_fibreBoundary f σ i)) ≫ (fibreBoundary f σ).ι
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, overHomotopyRight_ι, overHomotopyLeft_ι]
  exact homologyMap_pair_eq_of_homotopy (φ := overPair f σ i g₀ hg₀) (ψ := overPair f σ i g₁ hg₁)
    R (overHomotopyRight f σ i H.homotopy.h H.over) (overHomotopyLeft f σ i H.homotopy.h H.over)
    h₀ h₁ hH n

end Homotopy



section Compat

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (i : Fin (d + 2))

/-- Two maps `g, g' : Δ[d] ⊗ K ⟶ Yσ` over `δ i` which are equal induce equal morphisms of pairs
`overPair` (the proofs that they lie over `δ i` being irrelevant). -/
theorem overPair_congr {K : SSet.{u}} {g g' : (Δ[d] : SSet.{u}) ⊗ K ⟶ fibre f σ}
    (hg : g ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i)
    (hg' : g' ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i) (h : g = g') :
    overPair f σ i g hg = overPair f σ i g' hg' := by
  subst h
  rfl

/-- If `g : Δ[d] ⊗ L ⟶ Yσ` lies over `δ i`, so does `(Δ[d] ◁ T) ≫ g` for any `T : K ⟶ L`. -/
theorem whiskerLeft_comp_sndMap {K L : SSet.{u}} (T : K ⟶ L)
    (g : (Δ[d] : SSet.{u}) ⊗ L ⟶ fibre f σ)
    (hg : g ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i) :
    ((Δ[d] : SSet.{u}) ◁ T ≫ g) ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i := by
  rw [Category.assoc, hg, ← Category.assoc, whiskerLeft_fst]

/-- Naturality of `overPair` in `K`: precomposing `overPair f σ i g hg` with the morphism of pairs
`kunnethPairMap d T` induced by `T : K ⟶ L` gives `overPair` of `(Δ[d] ◁ T) ≫ g`. -/
theorem kunnethPairMap_comp_overPair {K L : SSet.{u}} (T : K ⟶ L)
    (g : (Δ[d] : SSet.{u}) ⊗ L ⟶ fibre f σ)
    (hg : g ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i) :
    kunnethPairMap d T ≫ overPair f σ i g hg =
      overPair f σ i ((Δ[d] : SSet.{u}) ◁ T ≫ g) (whiskerLeft_comp_sndMap f σ i T g hg) := by
  apply MorphismProperty.Arrow.Hom.ext
  · show ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ◁ T ≫ overPairLeft f σ i g hg =
      overPairLeft f σ i ((Δ[d] : SSet.{u}) ◁ T ≫ g) (whiskerLeft_comp_sndMap f σ i T g hg)
    refine (cancel_mono (fibreHorn f σ i).ι).1 ?_
    rw [Category.assoc, overPairLeft_ι, overPairLeft_ι, ← Category.assoc, ← Category.assoc,
      whisker_exchange]
  · show (Δ[d] : SSet.{u}) ◁ T ≫ overPairRight f σ i g hg =
      overPairRight f σ i ((Δ[d] : SSet.{u}) ◁ T ≫ g) (whiskerLeft_comp_sndMap f σ i T g hg)
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    rw [Category.assoc, overPairRight_ι, overPairRight_ι]

end Compat

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
