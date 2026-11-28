module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LevelZeroLaxMonoidal
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality

@[expose] public section

/-!
# The free spectrum `F₀`: degree-zero generators and `F₀(*) = 0`

Model: the Tau Ceti
`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere` (universe zero).

* `F₀A = 𝕊 ⊙ A[0]` (`freeZero_eq_freeModule`), `A[0]_0 ≅ A`, `A[0]_{n+1}` initial;
  `genZero_natural`, `freeZeroLevelIso_natural`: `(F₀A)_n ≅ C^{∧n} ∧ A` naturally in `A`.
* `freeZero_isInitial`, `freeZero_isTerminal`: `F₀(*)` is the zero spectrum
  (`freeZero_level_isTerminal`: each of its levels is the point).
-/

open CategoryTheory MonoidalCategory Limits BraidedCategory MonoidalClosed Simplicial

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-! ### `F₀A = 𝕊 ⊙ A[0]` with `A[0]` concentrated in degree zero -/

instance : Unique (𝔪 0 ⟶ 𝔪 0) := ⟨⟨𝟙 _⟩, fun f => finBij_zero_hom_eq_id f⟩

/-- `F₀A` is the free module `𝕊 ⊙ A[0]` on `A[0] = seqFree 0 A`. -/
lemma freeZero_eq_freeModule (A : PointedSSet.{0}) :
    (freeSpectrum 0).obj A = freeModule 𝕊 ((seqFree 0).obj A) := rfl

/-- The generators `C^{∧n} ∧ A ⟶ (F₀A)_n` are natural in `A`. -/
lemma genZero_natural (n : ℕ) {A B : PointedSSet.{0}} (f : A ⟶ B) :
    genZero n A ≫ ((freeSpectrum 0).map f).hom.natTrans.app (𝔪 n) = Sph n ◁ f ≫ genZero n B := by
  rw [genZero_eq_unit, genZero_eq_unit]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Sph n ◁ Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => A) (𝟙 _) ≫ ·)
    (DayFunctor.η_app_comp_whiskerLeft_natTrans_app 𝕊 ((seqFree 0).map f) (𝔪 n) (𝔪 0))).trans ?_
  refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
  rw [ι_seqFree_map]
  exact MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _

/-- `(F₀A)_n ≅ C^{∧n} ∧ A` is natural in `A`. -/
lemma freeZeroLevelIso_natural (n : ℕ) {A B : PointedSSet.{0}} (f : A ⟶ B) :
    ((freeSpectrum 0).map f).hom.natTrans.app (𝔪 n) ≫ (freeZeroLevelIso n B).hom =
      (freeZeroLevelIso n A).hom ≫ Sph n ◁ f := by
  rw [← cancel_epi (freeZeroLevelIso n A).inv, Iso.inv_hom_id_assoc, ← genZero_eq,
    reassoc_of% genZero_natural, genZero_eq, Iso.inv_hom_id, Category.comp_id]

/-- Generic support (marked for consolidation): the hom-equivalence of an adjunction transported along an isomorphism of left
adjoints. -/
lemma ofNatIsoLeft_homEquiv_symm' {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} {H : D ⥤ C} (adj : F ⊣ H) (iso : F ≅ G) (X : C) (Y : D) (g : X ⟶ H.obj Y) :
    ((adj.ofNatIsoLeft iso).homEquiv X Y).symm g = iso.inv.app X ≫ (adj.homEquiv X Y).symm g := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  simp [Adjunction.ofNatIsoLeft]

/-! ### The point is sent to the zero spectrum -/

/-- In pointed simplicial sets an initial object is terminal (the point is a zero object). -/
noncomputable def pointedSSet_isTerminalOfIsInitial {K : PointedSSet.{0}} (h : IsInitial K) :
    IsTerminal K := by
  have hT : IsTerminal (Under.mk (𝟙 (Δ[0] : SSet.{0}))) :=
    IsTerminal.ofUniqueHom
      (fun Y => Under.homMk (U := Y) (V := Under.mk (𝟙 (Δ[0] : SSet.{0}))) (SSet.stdSimplex.isTerminalObj₀.from Y.right)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
      (fun Y m => Under.UnderMorphism.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact hT.ofIso (h.uniqueUpToIso Under.mkIdInitial).symm

/-- `F₀` of the point is initial. -/
noncomputable def freeZero_isInitial {K : PointedSSet.{0}} (h : IsInitial K) :
    IsInitial ((freeSpectrum 0).obj K) :=
  haveI := (freeSpectrumAdj 0).leftAdjoint_preservesColimits
  IsInitial.isInitialObj _ _ h

/-- Every level of `F₀` of the point is the point. -/
noncomputable def freeZero_level_isTerminal {K : PointedSSet.{0}} (h : IsInitial K) (n : ℕ) :
    IsTerminal ((evSpectrum n).obj ((freeSpectrum 0).obj K)) :=
  pointedSSet_isTerminalOfIsInitial
    ((isInitialTensorLeft (Sph n) h).ofIso (freeZeroLevelIso n K).symm)

/-- `F₀` of the point is terminal. -/
noncomputable def freeZero_isTerminal {K : PointedSSet.{0}} (h : IsInitial K) :
    IsTerminal ((freeSpectrum 0).obj K) := by
  have := (isLimit_iff_levelwise (asEmptyCone ((freeSpectrum 0).obj K))).2 fun n =>
    ⟨isLimitEmptyConeEquiv _ (asEmptyCone _) ((evSpectrum n).mapCone _) (Iso.refl _)
      (freeZero_level_isTerminal h n)⟩
  exact this.some

end StableAdams.SectionedFibrationClassification.SymSp
