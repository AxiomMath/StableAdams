module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import StableAdams.AlgebraicGeometry.AffineSpace.CoordinateProduct
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.AffineSpace.ZeroSectionComplement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of coproducts, fibre powers and `𝔾_m` over a one-point scheme

For a scheme `T` with exactly one point (e.g. `Spec F` for a field `F`), morphisms out of `T`

* into a binary coproduct `X ⨿ Y` are morphisms into `X` or into `Y`;
* into a coproduct `∐ X_i` are pairs `(i, T ⟶ X_i)`;

and for `T = Spec F` the morphisms into the punctured affine line `U_1 = 𝔸^1_ℤ ∖ 0` over
`Spec ℤ` are the units `Fˣ`, naturally in ring maps `F → F'` (acting by precomposition with
`Spec` of the ring map). Over the terminal base `Spec ℤ` the complement of a smash power is the
`n`-fold power of the complement on `T`-points.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichFrob

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

/-! ### One-point test schemes -/

section OnePoint

variable {T : Scheme.{0}} [Unique T]

lemma range_sub_of_mem {X Z : Scheme.{0}} (z : T ⟶ Z) (j : X ⟶ Z)
    (h : z default ∈ Set.range j) : Set.range z ⊆ Set.range j := by
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t default]
  exact h

variable (X Y : Scheme.{0})

/-- `T`-points of `X`, `Y` give `T`-points of `X ⨿ Y`. -/
def coprodPt : (T ⟶ X) ⊕ (T ⟶ Y) → (T ⟶ X ⨿ Y) :=
  Sum.elim (· ≫ coprod.inl) (· ≫ coprod.inr)

lemma coprodPt_bijective : Function.Bijective (coprodPt (T := T) X Y) := by
  have hd := (AlgebraicGeometry.isCompl_range_inl_inr X Y).disjoint
  refine ⟨?_, fun z => ?_⟩
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl ((cancel_mono _).mp h)
    · have := congrArg (fun z : T ⟶ X ⨿ Y => z default) h
      exact absurd this (Set.disjoint_iff_forall_ne.mp hd ⟨x default, rfl⟩ ⟨y default, rfl⟩)
    · have := congrArg (fun z : T ⟶ X ⨿ Y => z default) h
      exact absurd this.symm (Set.disjoint_iff_forall_ne.mp hd ⟨y default, rfl⟩ ⟨x default, rfl⟩)
    · exact congrArg Sum.inr ((cancel_mono _).mp h)
  · have hc := (AlgebraicGeometry.isCompl_range_inl_inr X Y).codisjoint.eq_top
    have hx : z default ∈ Set.range (coprod.inl : X ⟶ X ⨿ Y) ∪
        Set.range (coprod.inr : Y ⟶ X ⨿ Y) := by
      have : z default ∈ (⊤ : Set (X ⨿ Y : Scheme.{0})) := trivial
      rw [← hc] at this; exact this
    rcases hx with hx | hx
    · exact ⟨Sum.inl (IsOpenImmersion.lift _ z (range_sub_of_mem z _ hx)),
        IsOpenImmersion.lift_fac _ _ _⟩
    · exact ⟨Sum.inr (IsOpenImmersion.lift _ z (range_sub_of_mem z _ hx)),
        IsOpenImmersion.lift_fac _ _ _⟩

/-- `T ⟶ X ⨿ Y` is `(T ⟶ X) ⊕ (T ⟶ Y)`. -/
def coprodPtEquiv : (T ⟶ X) ⊕ (T ⟶ Y) ≃ (T ⟶ X ⨿ Y) :=
  Equiv.ofBijective _ (coprodPt_bijective X Y)

@[simp] lemma coprodPtEquiv_inl (x : T ⟶ X) : coprodPtEquiv X Y (.inl x) = x ≫ coprod.inl := rfl
@[simp] lemma coprodPtEquiv_inr (y : T ⟶ Y) : coprodPtEquiv X Y (.inr y) = y ≫ coprod.inr := rfl

variable {ι : Type} [Small.{0} ι] (Z : ι → Scheme.{0})

/-- `T`-points of the summands give `T`-points of `∐ Z_i`. -/
def sigmaPt (p : Σ i, (T ⟶ Z i)) : T ⟶ ∐ Z := p.2 ≫ Sigma.ι Z p.1

lemma sigmaPt_bijective : Function.Bijective (sigmaPt (T := T) Z) := by
  refine ⟨?_, fun z => ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hpt := congrArg (fun z : T ⟶ ∐ Z => z default) h
    change (Sigma.ι Z i) (x default) = (Sigma.ι Z j) (y default) at hpt
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp ((sigmaι_eq_iff Z i j _ _).mp hpt)
    have : x ≫ Sigma.ι Z i = y ≫ Sigma.ι Z i := h
    rw [(cancel_mono _).mp this]
  · obtain ⟨⟨i, w⟩, hw⟩ := (sigmaMk Z).surjective (z default)
    have hx : z default ∈ Set.range (Sigma.ι Z i) := ⟨w, by rw [← hw, sigmaMk_mk]⟩
    exact ⟨⟨i, IsOpenImmersion.lift _ z (range_sub_of_mem z _ hx)⟩, IsOpenImmersion.lift_fac _ _ _⟩

/-- `T ⟶ ∐ Z_i` is `Σ i, (T ⟶ Z_i)`. -/
def sigmaPtEquiv : (Σ i, (T ⟶ Z i)) ≃ (T ⟶ ∐ Z) := Equiv.ofBijective _ (sigmaPt_bijective Z)

@[simp] lemma sigmaPtEquiv_apply (i : ι) (x : T ⟶ Z i) :
    sigmaPtEquiv Z ⟨i, x⟩ = x ≫ Sigma.ι Z i := rfl

end OnePoint

/-! ### The integral base `Spec ℤ` -/

/-- The integral base `Spec ℤ`. -/
abbrev ZB : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The structure map to `Spec ℤ`. -/
abbrev toZB (T : Scheme.{0}) : T ⟶ ZB := specZIsTerminal.from T

/-- Every scheme maps uniquely to `Spec ℤ`. -/
instance (T : Scheme.{0}) : Unique (T ⟶ ZB) where
  default := toZB T
  uniq _ := specZIsTerminal.hom_ext _ _

lemma toZB_eq {T : Scheme.{0}} (f g : T ⟶ ZB) : f = g := Subsingleton.elim f g

/-! ### Fields -/

section Field

variable (F : Type) [Field F]

/-- The one-point scheme `Spec F`. -/
abbrev SpecF : Scheme.{0} := Spec (CommRingCat.of F)

instance : Unique (SpecF F) := inferInstanceAs (Unique (PrimeSpectrum F))

/-- The ring isomorphism `Γ(Spec F) ≃ F`. -/
def gammaEquiv : Γ(SpecF F, ⊤) ≃+* F := (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv

/-- Units of `Γ(Spec F)` are units of `F`. -/
def gammaUnits : Γ(SpecF F, ⊤)ˣ ≃* Fˣ := Units.mapEquiv (gammaEquiv F).toMulEquiv

lemma basicOpen_eq_top_iff (s : Γ(SpecF F, ⊤)) :
    (SpecF F).basicOpen s = ⊤ ↔ IsUnit s := by
  refine ⟨fun h => ?_, fun h => Scheme.basicOpen_of_isUnit _ h⟩
  refine isUnit_of_ne_zero_Γ_Spec F fun h0 => ?_
  rw [h0, Scheme.basicOpen_zero] at h
  have : (default : SpecF F) ∈ (⊤ : (SpecF F).Opens) := trivial
  rw [← h] at this
  exact this

/-- The coordinate of a point `Spec F ⟶ 𝔸^1_ℤ`. -/
def coord1 (x : SpecF F ⟶ AffA ZB 1) : Γ(SpecF F, ⊤) := x.appTop (AffineSpace.coord ZB 0)

lemma coord1_isUnit (u : SpecF F ⟶ AffU ZB 1) : IsUnit (coord1 F (u ≫ (puncturedOpens ZB 1).ι)) := by
  have h := (factors_through_punctured_iff (B := ZB) (u ≫ (puncturedOpens ZB 1).ι)).mp ⟨u, rfl⟩
  have : (⨆ r : Fin 1, (SpecF F).basicOpen ((u ≫ (puncturedOpens ZB 1).ι).appTop
      (AffineSpace.coord ZB r))) = (SpecF F).basicOpen (coord1 F (u ≫ (puncturedOpens ZB 1).ι)) :=
    le_antisymm (iSup_le fun r => by rw [Subsingleton.elim r 0]; rfl) (le_iSup_of_le 0 le_rfl)
  rw [this] at h
  exact (basicOpen_eq_top_iff F _).mp h

/-- The point of `U_1 = 𝔾_m` over `Spec ℤ` with a given unit coordinate. -/
def unitPt (a : Fˣ) : SpecF F ⟶ AffU ZB 1 :=
  IsOpenImmersion.lift (puncturedOpens ZB 1).ι
    (AffineSpace.homOfVector (toZB _) fun _ => (gammaEquiv F).symm a) (by
      rw [Scheme.Opens.range_ι]
      have := (factors_through_punctured_iff (B := ZB)
        (AffineSpace.homOfVector (toZB (SpecF F)) fun _ => (gammaEquiv F).symm a)).mpr (by
          refine eq_top_iff.mpr (le_iSup_of_le (0 : Fin 1) ?_)
          rw [AffineSpace.homOfVector_appTop_coord, (basicOpen_eq_top_iff F _).mpr]
          exact ((gammaUnits F).symm a).isUnit)
      obtain ⟨g, hg⟩ := this
      rw [← hg]
      rintro _ ⟨t, rfl⟩
      exact (g t).2)

lemma unitPt_ι (a : Fˣ) : unitPt F a ≫ (puncturedOpens ZB 1).ι =
    AffineSpace.homOfVector (toZB _) fun _ => (gammaEquiv F).symm a :=
  IsOpenImmersion.lift_fac _ _ _

lemma coord1_unitPt (a : Fˣ) : gammaEquiv F (coord1 F (unitPt F a ≫ (puncturedOpens ZB 1).ι)) = a := by
  rw [coord1, unitPt_ι, AffineSpace.homOfVector_appTop_coord, RingEquiv.apply_symm_apply]

lemma pt_ext_affA {x y : SpecF F ⟶ AffA ZB 1} (h : coord1 F x = coord1 F y) : x = y := by
  apply AffineSpace.hom_ext
  · exact toZB_eq _ _
  · intro i; rw [Subsingleton.elim i 0]; exact h

lemma unitPt_surjective (u : SpecF F ⟶ AffU ZB 1) :
    unitPt F (gammaUnits F (coord1_isUnit F u).unit) = u := by
  refine (cancel_mono (puncturedOpens ZB 1).ι).mp (pt_ext_affA F ?_)
  apply (gammaEquiv F).injective
  rw [coord1_unitPt]
  rfl

lemma unitPt_injective : Function.Injective (unitPt F) := by
  intro a b h
  have := congrArg (fun u => gammaEquiv F (coord1 F (u ≫ (puncturedOpens ZB 1).ι))) h
  simp only [coord1_unitPt] at this
  exact Units.ext this

/-- `Spec F ⟶ 𝔾_m` over `Spec ℤ` is `Fˣ`. -/
def unitPtEquiv : Fˣ ≃ (SpecF F ⟶ AffU ZB 1) :=
  Equiv.ofBijective _ ⟨unitPt_injective F, fun u => ⟨_, unitPt_surjective F u⟩⟩

variable {F} {F' : Type} [Field F']

/-- The map `Spec F' ⟶ Spec F` of a ring map `F → F'`. -/
abbrev specMap (φ : F →+* F') : SpecF F' ⟶ SpecF F := Spec.map (CommRingCat.ofHom φ)

lemma gammaEquiv_specMap (φ : F →+* F') (s : Γ(SpecF F, ⊤)) :
    gammaEquiv F' ((specMap φ).appTop s) = φ (gammaEquiv F s) := by
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  exact congrArg (fun f => f.hom s) this

/-- Naturality of the unit coordinate in ring maps. -/
lemma specMap_unitPt (φ : F →+* F') (a : Fˣ) :
    specMap φ ≫ unitPt F a = unitPt F' (Units.map φ.toMonoidHom a) := by
  refine (cancel_mono (puncturedOpens ZB 1).ι).mp (pt_ext_affA F' ?_)
  apply (gammaEquiv F').injective
  rw [coord1_unitPt, Category.assoc, coord1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    gammaEquiv_specMap, ← coord1, coord1_unitPt]
  rfl

end Field

end StableAdams.ArithmeticFractureSquare.TeichFrob

end
