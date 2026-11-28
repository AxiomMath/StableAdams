module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.EnrichedAdjunction
public import StableAdams.CategoryTheory.Monoidal.Closed.InternalHomTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import Mathlib.Tactic.Lemma
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.Stable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The internal Hom of cofibrant/fibrant representatives

For the actual internal Hom `[A, Z] = F_𝕊(A, Z)` of symmetric spectra (Topology `MonoidalClosed`
instance) and the Matrix comparison `φ : [X, [A, Z]] ≅ [A ∧ X, Z]`:

* `IsFib`: `J`-fibrant symmetric spectra (equivalently level-Kan `Ω`-spectra);
* `levelIso`: the level `n` is `Map(F_n S⁰, −)`, naturally; `levelW_iff_free`: level
  equivalences are detected by `Map(F_n S⁰, −)`;
* `weak_phi`: `φ` induces a weak equivalence `Map(X, [A, Z]) → Map(A ∧ X, Z)`, natural in `A`
  (`mapPhi_pre`);
* **`pre_levelW`**: for `J`-fibrant `Z`, `[−, Z]` carries stable equivalences between cofibrant
  spectra to level equivalences.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty MonoidalClosed Opposite

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
  StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

/-- `J`-fibrant symmetric spectra (equivalently level-Kan `Ω`-spectra). -/
def IsFib : ObjectProperty SymmetricSpectrum := fun Z => J.rlp (terminal.from Z)

/-! ### Transport of weakness along natural isomorphisms -/

/-- Weakness of the underlying map is invariant under a commutative square whose horizontal maps
are weak. -/
lemma weak_iff_of_sq {X Y X' Y' : PointedSSet.{0}} (f : X ⟶ Y) (g : X' ⟶ Y') (eX : X ⟶ X')
    (eY : Y ⟶ Y') (hX : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence eX.right)
    (hY : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence eY.right) (sq : f ≫ eY = eX ≫ g) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right ↔ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g.right := by
  have e : f.right ≫ eY.right = eX.right ≫ g.right := by
    rw [← Under.comp_right, ← Under.comp_right, sq]
  constructor
  · intro hf
    have h1 := hf.comp hY
    rw [e] at h1
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right hX h1
  · intro hg
    have h1 := hX.comp hg
    rw [← e] at h1
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hY h1

lemma weak_iso_right {X Y : PointedSSet.{0}} (e : X ⟶ Y) [IsIso e] :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence e.right :=
  StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso ((CategoryTheory.Under.forget _).map e)

/-- Weakness of the underlying map is invariant under a commutative square of isomorphisms. -/
lemma weak_iff_of_square {X Y X' Y' : PointedSSet.{0}} (f : X ⟶ Y) (g : X' ⟶ Y') (eX : X ≅ X')
    (eY : Y ≅ Y') (sq : f ≫ eY.hom = eX.hom ≫ g) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right ↔ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g.right :=
  weak_iff_of_sq f g eX.hom eY.hom (weak_iso_right _) (weak_iso_right _) sq

/-- The unit isomorphism `Z ≅ [S⁰, Z]` of pointed simplicial sets. -/
def unitIso : 𝟭 PointedSSet.{0} ≅ ihom (𝟙_ PointedSSet.{0}) :=
  NatIso.ofComponents (fun Z => ⟨IhomComp.unitHom Z, IhomComp.unitHomInv Z, IhomComp.unitHom_inv Z,
    IhomComp.inv_unitHom Z⟩) (fun f => IhomComp.unitHom_natural f)

/-- `F_n S⁰`. -/
abbrev Fn (n : ℕ) : SymmetricSpectrum := (freeSpectrum n).obj (𝟙_ PointedSSet.{0})

/-- The mapping functor `Map(X, −) = ev₀ [X, −]` on maps. -/
lemma spMap_map (X : SymmetricSpectrum) {Y Y' : SymmetricSpectrum} (k : Y ⟶ Y') :
    (spMap X).map k = (evSpectrum 0).map ((ihom X).map k) := rfl

lemma MapG_map (X : SymmetricSpectrum) {Y Y' : SymmetricSpectrum} (k : Y ⟶ Y') :
    (MapG.obj (op X)).map k = (evSpectrum 0).map ((ihom X).map k) := rfl

lemma lev_eq (n : ℕ) {Y Y' : SymmetricSpectrum} (k : Y ⟶ Y') : lev n k = ((evSpectrum n).map k).right :=
  rfl

/-- **The level `n` is `Map(F_n S⁰, −)`**, naturally. -/
def levelIso (n : ℕ) : spMap (Fn n) ≅ evSpectrum n :=
  freeMapIso n (𝟙_ PointedSSet.{0}) ≪≫ Functor.isoWhiskerLeft (evSpectrum n) unitIso.symm ≪≫
    Functor.rightUnitor _

/-- **Level equivalences are detected by `Map(F_n S⁰, −)`.** -/
theorem levelW_iff_free {Y Y' : SymmetricSpectrum} (h : Y ⟶ Y') :
    levelW h ↔ ∀ n, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((evSpectrum 0).map ((ihom (Fn n)).map h)).right := by
  refine forall_congr' fun n => ?_
  rw [lev_eq, ← spMap_map]
  exact (weak_iff_of_square _ _ ((levelIso n).app Y) ((levelIso n).app Y')
    ((levelIso n).hom.naturality h)).symm

/-! ### The literal enriched adjunction -/

lemma weak_phi (A X Z : SymmetricSpectrum) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((evSpectrum 0).map (IhomComp.phi A X Z)).right :=
  weak_iso_right _

/-- Naturality of the enriched adjunction in `A`. -/
theorem mapPhi_pre {A A' : SymmetricSpectrum} (f : A' ⟶ A) (X Z : SymmetricSpectrum) :
    (evSpectrum 0).map ((ihom X).map ((pre f).app Z)) ≫ (evSpectrum 0).map (IhomComp.phi A' X Z) =
      (evSpectrum 0).map (IhomComp.phi A X Z) ≫ (evSpectrum 0).map ((pre (f ▷ X)).app Z) := by
  rw [← Functor.map_comp, ← Functor.map_comp, IhomComp.phi_pre]

/-! ### Homotopical behaviour of `[−, −]` on cofibrant/fibrant representatives -/

lemma isCof_Fn (n : ℕ) : IsCof (Fn n) := StableAdams.SymmetricMonoidalLocalization.StableMonoid.free_genI_cof n _

/-- **For `J`-fibrant `Z`, `[−, Z]` carries stable equivalences between cofibrant spectra to level
equivalences.** -/
theorem pre_levelW {A A' : SymmetricSpectrum} (hA : IsCof A) (hA' : IsCof A') (f : A' ⟶ A)
    (hf : WOmega f) {Z : SymmetricSpectrum} (hZ : IsFib Z) : levelW ((pre f).app Z) := by
  rw [levelW_iff_free]
  intro n
  have hw : WOmega (f ▷ Fn n) :=
    whiskerRight_WOmega_of_cof (isCof_Fn n) f hA' hA hf
  have h := weak_pre_of_mapPre ((WOmega_iff_of_cof (f ▷ Fn n) (isCof_tensor hA' (isCof_Fn n))
    (isCof_tensor hA (isCof_Fn n))).1 hw Z hZ)
  exact (weak_iff_of_sq _ _ _ _ (weak_phi A (Fn n) Z) (weak_phi A' (Fn n) Z)
    (mapPhi_pre f (Fn n) Z)).2 h

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
