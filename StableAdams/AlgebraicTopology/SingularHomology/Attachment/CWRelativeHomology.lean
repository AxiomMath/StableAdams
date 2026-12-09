module

public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.CWStretchHomotopy
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Additivity
import all TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import all Mathlib.CategoryTheory.Iso
import all TauCeti.AlgebraicTopology.Singular.Additivity
import all TauCeti.Topology.Category.TopPair
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative homology of a CW attachment

Let `j_i : A_i → B_i` be categorical relative CW pairs (`TopCat.RelativeCWComplex (j i)`), and let
`Y = X ∪_A B` (`CatAttach`) be the actual ordinary pushout attaching them to `X` along maps
`a_i : A_i → X` (the disjoint-union model of the retained attachment interface,
`StableAdams.ArithmeticFractureSquare.CWCat`). For every abelian coefficient category with exact coproducts indexed by
`ι` (in particular modules over any commutative ring `R`) and every `n`, the actual attached pair
maps `(B_i, A_i) → (Y, X)` (`cellMap`) exhibit `H_n(Y, X; R)` as the coproduct
`⊕_i H_n(B_i, A_i; R)` (`isColimit_attach`).

Proof, on the actual spaces: with `M` the double mapping cylinder and `N = X ∪ A × I ⊂ M`,
* the collapse `q : (M, N) → (Y, X)` induces isomorphisms by the five lemma, since `q` and
  `q|_N` are homotopy equivalences (`isIso_collapseMap`);
* excision of `M ∖ W` for the open `W = B ∪ A × (1/2, 1]` (`isIso_excision`), and the
  stretch deformation of `(W, W ∩ N)` onto `(B, A)` (`isIso_cellWMap`), show that the actual
  inclusion `(B, A) → (M, N)` induces isomorphisms (`isIso_cellCylMap`);
* composing gives the disjoint-union attached map (`isIso_sigmaMap`), and Tau Ceti's disjoint-pair
  additivity gives the direct sum.

No finiteness, basedness, compact generation or separation hypothesis is used.
No assertion that `(Y, X)` is a prechosen absolute CW pair is made.
-/

open CategoryTheory Limits Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.AttachRelHom

/-! ### The pairs and the pair maps -/

section Pairs

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

local notation "hj" => isEmbedding_of_relCW c

/-- The relative CW pair `(B_i, A_i)`. -/
abbrev cellPair (i : ι) : TopPair.{u} := TopPair.of (j i) (hj i)

/-- The attached pair `(Y, X)`, `Y = X ∪_A B`. -/
abbrev attachPair : TopPair.{u} :=
  TopPair.of (TopCat.ofHom (catInBase hj a)) (catInBase_isClosedHEP.{u, 0} c a).1.isEmbedding

/-- **The attached pair map** `(B_i, A_i) → (Y, X)`. -/
def cellMap (i : ι) : cellPair c i ⟶ attachPair c a :=
  TopPair.ofHom (TopCat.ofHom (catInCell hj a i)) (TopCat.ofHom (a i)) (by
    ext z
    exact (catInCell_j hj a i z).symm)

/-- The disjoint union of the attached pair maps, `(Σ B_i, Σ A_i) → (Y, X)`. -/
def sigmaMap : TopPair.sigma (cellPair c) ⟶ attachPair c a :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun b => catInCell hj a b.1 b.2,
      continuous_sigma fun i => (catInCell hj a i).continuous⟩)
    (TopCat.ofHom ⟨fun p => a p.1 p.2, continuous_sigma fun i => (a i).continuous⟩) (by
      ext ⟨i, z⟩
      exact (catInCell_j hj a i z).symm)

theorem sigmaι_sigmaMap (i : ι) :
    TopPair.sigmaι (cellPair c) i ≫ sigmaMap c a = cellMap c a i :=
  TopPair.hom_ext_of_fst _ (by ext b; rfl)

/-- The cylinder pair `(M, N)`. -/
abbrev cylPair : TopPair.{u} :=
  TopPair.of (TopCat.ofHom (dcInN c a)) (dcInN_isClosedHEP.{u, 0} c a).1.isEmbedding

/-- **The collapse of pairs** `q : (M, N) → (Y, X)`. -/
def collapseMap : cylPair c a ⟶ attachPair c a :=
  TopPair.ofHom (TopCat.ofHom (dcCollapse c a)) (TopCat.ofHom (cylRetr a)) (by ext n; rfl)

/-- **The actual inclusion** `(Σ B_i, Σ A_i) → (M, N)`. -/
def cellCylMap : TopPair.sigma (cellPair c) ⟶ cylPair c a :=
  TopPair.ofHom (TopCat.ofHom (Pushout.inB (catSigmaAttach hj (cylTop a))))
    (TopCat.ofHom ⟨fun p => cylTop a p.1 p.2, continuous_sigma fun i => (cylTop a i).continuous⟩)
    (by
      ext ⟨i, z⟩
      exact (catInCell_j hj (cylTop a) i z).symm)

/-- The inclusion composed with the collapse is the attached map. -/
theorem cellCylMap_collapseMap : cellCylMap c a ≫ collapseMap c a = sigmaMap c a :=
  TopPair.hom_ext_of_fst _ (by ext ⟨i, b⟩; rfl)

end Pairs

/-! ### Homology isomorphisms -/

section Homology

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]

/-- Isomorphisms of pairs induce isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_of_isIso {P P' : TopPair.{u}} (f : P ⟶ P') [IsIso f] (R : C)
    (n : ℕ) : IsIso (TopPair.singularHomologyMap f R n) :=
  ⟨⟨TopPair.singularHomologyMap (inv f) R n, by
      rw [← TopPair.singularHomologyMap_comp, IsIso.hom_inv_id, TopPair.singularHomologyMap_id],
    by rw [← TopPair.singularHomologyMap_comp, IsIso.inv_hom_id,
      TopPair.singularHomologyMap_id]⟩⟩

/-- A homotopy equivalence induces isomorphisms on singular homology. -/
theorem isIso_homologyMap_of_homotopyEquiv {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Y Z) (R : C) (m : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) R m) :=
  (e.singularHomologyIso R m).isIso_hom

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

local notation "hj" => isEmbedding_of_relCW c

/-- `N ≃ X`: the cylinder deformation retracts onto `X`, with retraction `q|_N`. -/
def cylHomotopyEquiv : ContinuousMap.HomotopyEquiv (Cyl a) X where
  toFun := cylRetr a
  invFun := (cylDR a).incl
  left_inv := ⟨(ContinuousMap.HomotopyWith.toHomotopy (cylDR a).defo).symm⟩
  right_inv := by
    have h : (cylRetr a).comp (cylDR a).incl = ContinuousMap.id X := by
      ext x
      exact (cylDR a).retr_incl x
    rw [h]

/-- **Stage 1: the exact pair comparison** `q_* : H_n(M, N) ≅ H_n(Y, X)`, by the five lemma. -/
theorem isIso_collapseMap (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (collapseMap c a) R n) := by
  have h₁ : ∀ m, IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopPair.Hom.fst (collapseMap c a))) R m) :=
    fun m => isIso_homologyMap_of_homotopyEquiv (dcHomotopyEquiv c a) R m
  have h₂ : ∀ m, IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopPair.Hom.snd (collapseMap c a))) R m) :=
    fun m => isIso_homologyMap_of_homotopyEquiv (cylHomotopyEquiv a) R m
  exact TopPair.isIso_singularHomologyMap_of_isIso R _ n (h₁ n) (h₂ n) (fun m _ => h₁ m)
    (fun m _ => h₂ m)

/-- The excision pair `(W, W ∩ N)`. -/
abbrev wPair : TopPair.{u} :=
  TopPair.interPair (X := TopCat.of (DoubleCyl c a)) (dcW c a) (dcN c a)

/-- **Stage 2: excision** `H_n(W, W ∩ N) ≅ H_n(M, N)`. -/
theorem isIso_excision (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of (DoubleCyl c a)) (dcW c a) (dcN c a)) R n) := by
  have := dc_interior_union c a
  exact TopPair.isIso_singularHomologyMap_excisionMap R (X := TopCat.of (DoubleCyl c a))
    (dcW c a) (dcN c a) this n

theorem cellW_mem (p : Σ i, A i) :
    ((dcCellW c a ⟨p.1, j p.1 p.2⟩ : dcW c a) : DoubleCyl c a) ∈ dcN c a :=
  ⟨cylTop a p.1 p.2, (catInCell_j hj (cylTop a) p.1 p.2).symm⟩

/-- The inclusion of pairs `(Σ B_i, Σ A_i) → (W, W ∩ N)`. -/
def cellWMap : TopPair.sigma (cellPair c) ⟶ wPair c a :=
  TopPair.ofHom (TopCat.ofHom (dcCellW c a))
    (TopCat.ofHom ⟨fun p => ⟨dcCellW c a ⟨p.1, j p.1 p.2⟩, cellW_mem c a p⟩,
      ((dcCellW c a).continuous.comp (continuous_sigma fun i =>
        (@continuous_sigmaMk ι (fun k => B k) _ i).comp (j i).hom.continuous :
          Continuous (fun q : Σ i, A i => (⟨q.1, j q.1 q.2⟩ : Σ i, B i)))).subtype_mk _⟩)
    (by ext p; rfl)

/-- The retraction of pairs `(W, W ∩ N) → (Σ B_i, Σ A_i)`. -/
def wCellMap : wPair c a ⟶ TopPair.sigma (cellPair c) :=
  TopPair.ofHom (TopCat.ofHom (dcRetr c a))
    (TopCat.ofHom ((TopPair.sigma (cellPair c)).liftSnd
      ((dcRetr c a).comp ⟨Subtype.val, continuous_subtype_val⟩)
      (fun x => dcRetr_mem_range c a x.2)))
    (by
      ext x
      exact TopPair.map_liftSnd (X := TopPair.sigma (cellPair c)) _ _ x)

/-- The homotopy `1_W ≃ (B → W) ∘ ρ`, the stretch run backwards. -/
def wHomotopy : (TopCat.Hom.hom (TopCat.ofHom ((dcCellW c a).comp (dcRetr c a)) :
      TopCat.of (dcW c a) ⟶ TopCat.of (dcW c a))).Homotopy
    (TopCat.Hom.hom (𝟙 (TopCat.of (dcW c a)))) where
  toFun q := ⟨dcStretch c a (q.2.1, σ q.1), dcStretch_mem_dcW c a q.2.2 _⟩
  continuous_toFun := ((dcStretch c a).continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_symm.comp continuous_fst))).subtype_mk _
  map_zero_left w := Subtype.ext (by
    change dcStretch c a (w.1, σ 0) = _
    rw [symm_zero]
    exact dcStretch_one c a w.2)
  map_one_left w := Subtype.ext (by
    change dcStretch c a (w.1, σ 1) = w.1
    rw [symm_one]
    exact dcStretch_zero c a w.1)

/-- **Stage 3: the deformation** of `(W, W ∩ N)` onto `(Σ B_i, Σ A_i)`: the inclusion induces
isomorphisms on relative homology. -/
theorem isIso_cellWMap (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (cellWMap c a) R n) := by
  have H₁ : TopPair.Homotopy (cellWMap c a ≫ wCellMap c a) (𝟙 _) := by
    rw [show cellWMap c a ≫ wCellMap c a = 𝟙 _ from TopPair.hom_ext_of_fst _ (by ext b; rfl)]
    exact TopPair.Homotopy.refl _
  have H₂ : TopPair.Homotopy (wCellMap c a ≫ cellWMap c a) (𝟙 _) := by
    have e : wCellMap c a ≫ cellWMap c a = TopPair.ofSubsetMap
        (TopCat.ofHom ((dcCellW c a).comp (dcRetr c a)) :
          TopCat.of (dcW c a) ⟶ TopCat.of (dcW c a))
        (B := Subtype.val ⁻¹' dcN c a) (B' := Subtype.val ⁻¹' dcN c a)
        (fun x hx => by
          obtain ⟨p, hp⟩ := dcRetr_mem_range c a (w := x) hx
          change ((dcCellW c a (dcRetr c a x)) : DoubleCyl c a) ∈ dcN c a
          rw [← hp]
          exact cellW_mem c a p) :=
      TopPair.hom_ext_of_fst _ (by ext w; rfl)
    rw [e, ← TopPair.ofSubsetMap_id (fun _ hx => hx)]
    exact TopPair.ofSubsetHomotopy (wHomotopy c a) fun τ x hx => dcStretch_mem_dcN c a hx _
  exact TopPair.isIso_singularHomologyMap _ _ H₁ H₂ R n

/-- The comparison `(M, N) → (M, range N)` of the embedded and subset presentations. -/
def cylSubsetMap : cylPair c a ⟶ TopPair.ofSubset (X := TopCat.of (DoubleCyl c a)) (dcN c a) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨rangeFactorization (dcInN c a),
    (dcInN c a).continuous.rangeFactorization⟩) (by ext n; rfl)

instance : IsIso (cylSubsetMap c a) := by
  have : IsIso (TopPair.Hom.fst (cylSubsetMap c a)) := by
    change IsIso (𝟙 _)
    infer_instance
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd _ rangeFactorization_surjective

theorem cellWMap_excisionMap :
    cellWMap c a ≫ TopPair.excisionMap (X := TopCat.of (DoubleCyl c a)) (dcW c a) (dcN c a) =
      cellCylMap c a ≫ cylSubsetMap c a :=
  TopPair.hom_ext_of_fst _ (by ext b; rfl)

/-- **Stages 2 + 3: the actual inclusion** `(Σ B_i, Σ A_i) → (M, N)` induces isomorphisms. -/
theorem isIso_cellCylMap (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (cellCylMap c a) R n) := by
  have := isIso_cellWMap c a R n
  have := isIso_excision c a R n
  have := isIso_singularHomologyMap_of_isIso (cylSubsetMap c a) R n
  have h : IsIso (TopPair.singularHomologyMap (cellCylMap c a) R n ≫
      TopPair.singularHomologyMap (cylSubsetMap c a) R n) := by
    rw [← TopPair.singularHomologyMap_comp, ← cellWMap_excisionMap,
      TopPair.singularHomologyMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (TopPair.singularHomologyMap (cylSubsetMap c a) R n)

/-- **The disjoint-union attached pair map** `(Σ B_i, Σ A_i) → (Y, X)` induces isomorphisms. -/
theorem isIso_sigmaMap (R : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (sigmaMap c a) R n) := by
  have := isIso_cellCylMap c a R n
  have := isIso_collapseMap c a R n
  rw [← cellCylMap_collapseMap, TopPair.singularHomologyMap_comp]
  infer_instance

variable [HasExactColimitsOfShape (Discrete ι) C]

/-- **The relative homology of the attachment**: `H_n(Y, X; R)` is the coproduct of the
`H_n(B_i, A_i; R)`, with the maps induced by the actual attached pair maps as the cofan legs. -/
def isColimit_attach (R : C) (n : ℕ) :
    IsColimit (Cofan.mk ((attachPair c a).singularHomology R n)
      fun i => TopPair.singularHomologyMap (cellMap c a i) R n) :=
  have := isIso_sigmaMap c a R n
  IsColimit.ofIsoColimit (TopPair.isColimitCofanSingularHomology (cellPair c) C R n)
    (Cofan.ext (asIso (TopPair.singularHomologyMap (sigmaMap c a) R n)) fun i => by
      change TopPair.singularHomologyMap _ R n ≫ TopPair.singularHomologyMap _ R n = _
      rw [← TopPair.singularHomologyMap_comp, sigmaι_sigmaMap]
      rfl)

end Homology

end StableAdams.ArithmeticFractureSquare.AttachRelHom
