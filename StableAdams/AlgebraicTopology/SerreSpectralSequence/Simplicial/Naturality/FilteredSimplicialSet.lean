module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.ExactCoupleHom
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Basic

import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style

/-!
# Functoriality of the exact couple of a filtered simplicial set

A simplicial map `φ : X ⟶ X'` carrying the filtration `fil` of `X` into the filtration `fil'` of
`X'` (`hφ : ∀ d, fil d ≤ (fil' d).preimage φ`) induces a morphism of exact couples
`ExactCouple.ofSSetHom A φ hmono hmono' hφ` between `ExactCouple.ofSSet A fil hmono` and
`ExactCouple.ofSSet A fil' hmono'`, with `fD p N`, `fE p N`, `fH N` the maps induced on
`H_N(fil p)`, `H_N(fil (p+1), fil p)` and `H_N(X)`.  The four commutation conditions are the
naturality of the long exact homology sequence of a pair (`pair_homologyδ_naturality`,
`pair_homologyπ_naturality`) together with the functoriality of simplicial homology.

## Main definitions and results

* `filMap`, `stagePairMap`: the restriction `fil d ⟶ fil' d` of `φ` and the morphism of pairs
  `(fil p ⊆ fil (p+1)) ⟶ (fil' p ⊆ fil' (p+1))`.
* `ExactCouple.ofSSetHom`, `FilteredCouple.ofSSetHom`: the induced morphism of (filtered) exact
  couples.
* `skeleton_le_preimage_skeleton`: simplicial maps preserve skeleta.
* `fil_le_preimage_fil`: for a commutative square `φ ≫ g = f ≫ ψ`, the map `φ` carries the
  filtration `fil f` into `fil g`.
* `ExactCouple.ofSSetHomSquare`, `FilteredCouple.ofSSetHomSquare`: the resulting morphism of couples
  for the skeletal filtrations over the bases.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits Simplicial Opposite

variable {R : Type u} [Ring R]

/-! ### Restriction of a simplicial map to a pair of filtrations -/

section FilMap

variable {X X' : SSet.{u}} (φ : X ⟶ X') {fil : ℕ → X.Subcomplex} {fil' : ℕ → X'.Subcomplex}
  (hφ : ∀ d, fil d ≤ (fil' d).preimage φ)

/-- The restriction `fil d ⟶ fil' d` of a simplicial map `φ` which carries `fil d` into `fil' d`. -/
def filMap (d : ℕ) : (fil d : SSet.{u}) ⟶ (fil' d : SSet.{u}) :=
  SSet.Subcomplex.lift ((fil d).ι ≫ φ) (by
    rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff]
    exact hφ d)

/-- The restrictions `filMap` are compatible with the inclusions of the subcomplexes into `X` and
`X'`. -/
@[reassoc (attr := simp)]
theorem filMap_ι (d : ℕ) : filMap φ hφ d ≫ (fil' d).ι = (fil d).ι ≫ φ := rfl

/-- `filMap_ι` with the two sides exchanged: the composite `(fil d).ι ≫ φ` factors through
`fil' d` via `filMap φ hφ d`. -/
theorem ι_comp_eq_filMap_ι (d : ℕ) : (fil d).ι ≫ φ = filMap φ hφ d ≫ (fil' d).ι := rfl

/-- The restrictions `filMap` are compatible with the transition maps between the stages of the
filtrations. -/
@[reassoc]
theorem homOfLE_filMap_comm {s t : ℕ} (hmono : Monotone fil) (hmono' : Monotone fil')
    (h : s ≤ t) :
    SSet.Subcomplex.homOfLE (hmono h) ≫ filMap φ hφ t =
      filMap φ hφ s ≫ SSet.Subcomplex.homOfLE (hmono' h) := by
  rw [← cancel_mono (fil' t).ι]
  simp only [Category.assoc, filMap_ι, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.homOfLE_ι_assoc]

/-- The morphism of pairs `(fil p ⊆ fil (p+1)) ⟶ (fil' p ⊆ fil' (p+1))` induced by a simplicial map
carrying `fil` into `fil'`. -/
noncomputable def stagePairMap {hmono : Monotone fil} {hmono' : Monotone fil'} (p : ℕ) :
    stagePair fil hmono p ⟶ stagePair fil' hmono' p :=
  SSetPair.homMk (filMap φ hφ p) (filMap φ hφ (p + 1))
    (homOfLE_filMap_comm φ hφ hmono hmono' (Nat.le_succ p)).symm

/-- The left component of `stagePairMap` is `filMap φ hφ p`. -/
@[simp]
theorem stagePairMap_left {hmono : Monotone fil} {hmono' : Monotone fil'} (p : ℕ) :
    (stagePairMap (hmono := hmono) (hmono' := hmono') φ hφ p).left = filMap φ hφ p := rfl

/-- The right component of `stagePairMap` is `filMap φ hφ (p + 1)`. -/
@[simp]
theorem stagePairMap_right {hmono : Monotone fil} {hmono' : Monotone fil'} (p : ℕ) :
    (stagePairMap (hmono := hmono) (hmono' := hmono') φ hφ p).right = filMap φ hφ (p + 1) := rfl

end FilMap

/-! ### The morphism of exact couples induced by a filtered simplicial map -/

section Hom

variable (A : ModuleCat.{u} R) {X X' : SSet.{u}} (φ : X ⟶ X') {fil : ℕ → X.Subcomplex}
  {fil' : ℕ → X'.Subcomplex} (hmono : Monotone fil) (hmono' : Monotone fil')
  (hφ : ∀ d, fil d ≤ (fil' d).preimage φ)

/-- The morphism of exact couples
`ExactCouple.ofSSet A fil hmono ⟶ ExactCouple.ofSSet A fil' hmono'` induced by a simplicial map
`φ : X ⟶ X'` carrying the filtration `fil` into `fil'`.  On `D`, `E`, `H` it is given by the
homology maps of the restrictions `filMap`, of the morphisms of pairs `stagePairMap` and of `φ`. -/
noncomputable def ExactCouple.ofSSetHom :
    ExactCouple.Hom (ExactCouple.ofSSet A fil hmono) (ExactCouple.ofSSet A fil' hmono') where
  fD p N := SSet.homologyMap (filMap φ hφ p) A N
  fE p N := SSetPair.homologyMap (stagePairMap φ hφ p) A N
  fH N := SSet.homologyMap φ A N
  tr_comm {s t} h N := by
    show SSet.homologyMap (SSet.Subcomplex.homOfLE (hmono h)) A N ≫
        SSet.homologyMap (filMap φ hφ t) A N =
      SSet.homologyMap (filMap φ hφ s) A N ≫
        SSet.homologyMap (SSet.Subcomplex.homOfLE (hmono' h)) A N
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, homOfLE_filMap_comm φ hφ hmono hmono' h]
  j_comm p N :=
    (pair_homologyπ_naturality A (stagePairMap (hmono := hmono) (hmono' := hmono') φ hφ p) N).symm
  k_comm p N M h :=
    pair_homologyδ_naturality A (stagePairMap (hmono := hmono) (hmono' := hmono') φ hφ p) N M h
  ι_comm p N := by
    show SSet.homologyMap (fil p).ι A N ≫ SSet.homologyMap φ A N =
      SSet.homologyMap (filMap φ hφ p) A N ≫ SSet.homologyMap (fil' p).ι A N
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, filMap_ι]

/-- The map `fD p N` of `ExactCouple.ofSSetHom` is the homology map of `filMap φ hφ p`. -/
@[simp]
theorem ExactCouple.ofSSetHom_fD (p N : ℕ) :
    (ExactCouple.ofSSetHom A φ hmono hmono' hφ).fD p N =
      SSet.homologyMap (filMap φ hφ p) A N := rfl

/-- The map `fE p N` of `ExactCouple.ofSSetHom` is the relative homology map of
`stagePairMap φ hφ p`. -/
@[simp]
theorem ExactCouple.ofSSetHom_fE (p N : ℕ) :
    (ExactCouple.ofSSetHom A φ hmono hmono' hφ).fE p N =
      SSetPair.homologyMap (stagePairMap φ hφ p) A N := rfl

/-- The map `fH N` of `ExactCouple.ofSSetHom` is the homology map of `φ`. -/
@[simp]
theorem ExactCouple.ofSSetHom_fH (N : ℕ) :
    (ExactCouple.ofSSetHom A φ hmono hmono' hφ).fH N = SSet.homologyMap φ A N := rfl

variable (hbot : fil 0 = ⊥) (hbot' : fil' 0 = ⊥)
  (hfil : ∀ N : ℕ, ∀ x : X _⦋N⦌, x ∈ (fil (N + 1)).obj (op ⦋N⦌))
  (hfil' : ∀ N : ℕ, ∀ x : X' _⦋N⦌, x ∈ (fil' (N + 1)).obj (op ⦋N⦌))

/-- The morphism of filtered couples `FilteredCouple.ofSSet A fil hmono hbot hfil ⟶
FilteredCouple.ofSSet A fil' hmono' hbot' hfil'` induced by a simplicial map carrying `fil` into
`fil'`: it is `ExactCouple.ofSSetHom` on the underlying exact couples. -/
noncomputable abbrev FilteredCouple.ofSSetHom :
    FilteredCouple.Hom (FilteredCouple.ofSSet A fil hmono hbot hfil)
      (FilteredCouple.ofSSet A fil' hmono' hbot' hfil') :=
  ExactCouple.ofSSetHom A φ hmono hmono' hφ

end Hom

/-! ### Skeleta and the skeletal filtrations over a commutative square -/

section Skeleton

variable {Y Y' : SSet.{u}} (ψ : Y ⟶ Y')

/-- A simplicial map `ψ : Y ⟶ Y'` carries the `d`-skeleton of `Y` into the `d`-skeleton of `Y'`. -/
theorem skeleton_le_preimage_skeleton (d : ℕ) : Y.skeleton d ≤ (Y'.skeleton d).preimage ψ := by
  rintro ⟨⟨m⟩⟩ y hy
  obtain ⟨e, he, s, τ, rfl⟩ := (mem_skeleton_obj_iff_exists y).1 hy
  refine (mem_skeleton_obj_iff_exists _).2 ⟨e, he, s, ψ.app _ τ, ?_⟩
  exact (NatTrans.naturality_apply ψ s.op τ).symm

end Skeleton

section Square

variable (A : ModuleCat.{u} R) {X X' Y Y' : SSet.{u}} (f : X ⟶ Y) (g : X' ⟶ Y') (φ : X ⟶ X')
  (ψ : Y ⟶ Y') (hsq : φ ≫ g = f ≫ ψ)

include hsq in
/-- For a commutative square `φ ≫ g = f ≫ ψ`, the map `φ` carries the filtration `fil f` of `X`
into the filtration `fil g` of `X'`. -/
theorem fil_le_preimage_fil (d : ℕ) : fil f d ≤ (fil g d).preimage φ := by
  show (Y.skeleton d).preimage f ≤ ((Y'.skeleton d).preimage g).preimage φ
  rw [← SSet.Subcomplex.preimage_comp, hsq, SSet.Subcomplex.preimage_comp]
  exact SSet.Subcomplex.preimage_monotone f (skeleton_le_preimage_skeleton ψ d)

include hsq in
/-- The morphism of exact couples of the skeletal filtrations over a commutative square
`φ ≫ g = f ≫ ψ`. -/
noncomputable def ExactCouple.ofSSetHomSquare :
    ExactCouple.Hom (ExactCouple.ofSSet A (fil f) (fil_mono f))
      (ExactCouple.ofSSet A (fil g) (fil_mono g)) :=
  ExactCouple.ofSSetHom A φ (fil_mono f) (fil_mono g) (fil_le_preimage_fil f g φ ψ hsq)

/-- The map `fD p N` of `ExactCouple.ofSSetHomSquare` is the homology map of the restriction of
`φ` to the stages of the filtrations. -/
@[simp]
theorem ExactCouple.ofSSetHomSquare_fD (p N : ℕ) :
    (ExactCouple.ofSSetHomSquare A f g φ ψ hsq).fD p N =
      SSet.homologyMap (filMap φ (fil_le_preimage_fil f g φ ψ hsq) p) A N := rfl

/-- The map `fE p N` of `ExactCouple.ofSSetHomSquare` is the relative homology map of the morphism
of pairs induced by `φ`. -/
@[simp]
theorem ExactCouple.ofSSetHomSquare_fE (p N : ℕ) :
    (ExactCouple.ofSSetHomSquare A f g φ ψ hsq).fE p N =
      SSetPair.homologyMap (stagePairMap φ (fil_le_preimage_fil f g φ ψ hsq) p) A N := rfl

/-- The map `fH N` of `ExactCouple.ofSSetHomSquare` is the homology map of `φ`. -/
@[simp]
theorem ExactCouple.ofSSetHomSquare_fH (N : ℕ) :
    (ExactCouple.ofSSetHomSquare A f g φ ψ hsq).fH N = SSet.homologyMap φ A N := rfl

include hsq in
/-- The morphism of filtered couples of the skeletal filtrations over a commutative square
`φ ≫ g = f ≫ ψ`. -/
noncomputable abbrev FilteredCouple.ofSSetHomSquare :
    FilteredCouple.Hom
      (FilteredCouple.ofSSet A (fil f) (fil_mono f) (fil_zero f)
        (fun N x => mem_fil_of_lt f (Nat.lt_succ_self N) x))
      (FilteredCouple.ofSSet A (fil g) (fil_mono g) (fil_zero g)
        (fun N x => mem_fil_of_lt g (Nat.lt_succ_self N) x)) :=
  ExactCouple.ofSSetHomSquare A f g φ ψ hsq

end Square

/-! ### Compatibility with identities and composition -/

section Functoriality

variable (A : ModuleCat.{u} R) {X X' X'' : SSet.{u}} {fil : ℕ → X.Subcomplex}
  {fil' : ℕ → X'.Subcomplex} {fil'' : ℕ → X''.Subcomplex}

/-- The restriction of a composite is the composite of the restrictions. -/
theorem filMap_comp (φ : X ⟶ X') (φ' : X' ⟶ X'') (hφ : ∀ d, fil d ≤ (fil' d).preimage φ)
    (hφ' : ∀ d, fil' d ≤ (fil'' d).preimage φ')
    (hφφ' : ∀ d, fil d ≤ (fil'' d).preimage (φ ≫ φ')) (d : ℕ) :
    filMap (φ ≫ φ') hφφ' d = filMap φ hφ d ≫ filMap φ' hφ' d := by
  rw [← cancel_mono (fil'' d).ι]
  simp

/-- The morphism of pairs induced by a composite is the composite of the morphisms of pairs. -/
theorem stagePairMap_comp {hmono : Monotone fil} {hmono' : Monotone fil'}
    {hmono'' : Monotone fil''} (φ : X ⟶ X') (φ' : X' ⟶ X'')
    (hφ : ∀ d, fil d ≤ (fil' d).preimage φ) (hφ' : ∀ d, fil' d ≤ (fil'' d).preimage φ')
    (hφφ' : ∀ d, fil d ≤ (fil'' d).preimage (φ ≫ φ')) (p : ℕ) :
    stagePairMap (hmono := hmono) (hmono' := hmono'') (φ ≫ φ') hφφ' p =
      stagePairMap (hmono := hmono) (hmono' := hmono') φ hφ p ≫
        stagePairMap (hmono := hmono') (hmono' := hmono'') φ' hφ' p :=
  MorphismProperty.Arrow.Hom.ext (filMap_comp φ φ' hφ hφ' hφφ' p)
    (filMap_comp φ φ' hφ hφ' hφφ' (p + 1))

/-- The morphism of exact couples induced by a composite is the composite of the morphisms of
exact couples. -/
theorem ExactCouple.ofSSetHom_comp (hmono : Monotone fil) (hmono' : Monotone fil')
    (hmono'' : Monotone fil'') (φ : X ⟶ X') (φ' : X' ⟶ X'')
    (hφ : ∀ d, fil d ≤ (fil' d).preimage φ) (hφ' : ∀ d, fil' d ≤ (fil'' d).preimage φ')
    (hφφ' : ∀ d, fil d ≤ (fil'' d).preimage (φ ≫ φ')) :
    ExactCouple.ofSSetHom A (φ ≫ φ') hmono hmono'' hφφ' =
      (ExactCouple.ofSSetHom A φ hmono hmono' hφ).comp
        (ExactCouple.ofSSetHom A φ' hmono' hmono'' hφ') := by
  refine ExactCouple.Hom.ext (fun p N => ?_) (fun p N => ?_) (fun N => ?_)
  · show SSet.homologyMap (filMap (φ ≫ φ') hφφ' p) A N =
      SSet.homologyMap (filMap φ hφ p) A N ≫ SSet.homologyMap (filMap φ' hφ' p) A N
    rw [filMap_comp φ φ' hφ hφ' hφφ', SSet.homologyMap_comp]
  · show SSetPair.homologyMap
        (stagePairMap (hmono := hmono) (hmono' := hmono'') (φ ≫ φ') hφφ' p) A N =
      SSetPair.homologyMap (stagePairMap (hmono := hmono) (hmono' := hmono') φ hφ p) A N ≫
        SSetPair.homologyMap (stagePairMap (hmono := hmono') (hmono' := hmono'') φ' hφ' p) A N
    rw [stagePairMap_comp φ φ' hφ hφ' hφφ', SSetPair.homologyMap_comp]
  · exact SSet.homologyMap_comp X X' X'' φ φ' A N

end Functoriality

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
