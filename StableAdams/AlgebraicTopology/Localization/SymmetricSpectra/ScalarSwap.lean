module

public import StableAdams.CategoryTheory.Monoidal.Closed.InternalHomTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductGenerators
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantDegreeMapLocal
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.LevelComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.AllDegrees
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.StableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.DegreeCast
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J_p`-fibrancy as levelwise invertibility of `[F₁d_s, -]`

Write `F₁K = F_1 K` and `[F₁d_s, Z] : [F₁C, Z] ⟶ [F₁C_s, Z]` for the precomposition with the free
degree-`s` polygon map `F₁d_s`.

* `coev_swap` (generic monoidal closed): dinaturality of the coevaluation `Y ⟶ [B, B ⊗ Y]` followed by any
  natural replacement of `B ⊗ Y`;
* `pre_lev_iff`: level `n` of `[g, W]` is weak iff `Map(g ▷ F_nS⁰, W)` is;
* **`rlp_Jp_iff_pre_levelW`**: a `J`-fibrant `V` is `J_p`-fibrant iff `[F₁d_s, V]` is a level weak equivalence for
  every `s > 0` prime to `p`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

noncomputable section

namespace StableAdams.SmashingLocalization

section Gen

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

/-- **Dinaturality of the coevaluation, through a natural replacement.** For `g : B ⟶ B'`, maps
`u : B ⊗ Y ⟶ W`, `u' : B' ⊗ Y ⟶ W'` and `m : W ⟶ W'` with `u ≫ m = g ▷ Y ≫ u'`:
`(coev ≫ [B', u']) ≫ [g, W'] = (coev ≫ [B, u]) ≫ [B, m]`. -/
theorem coev_swap {B B' : C} (g : B ⟶ B') (Y : C) {W W' : C} (u : B ⊗ Y ⟶ W) (u' : B' ⊗ Y ⟶ W')
    (m : W ⟶ W') (hm : u ≫ m = g ▷ Y ≫ u') :
    ((ihom.coev B').app Y ≫ (ihom B').map u') ≫ (pre g).app W' =
      ((ihom.coev B).app Y ≫ (ihom B).map u) ≫ (ihom B).map m := by
  rw [Category.assoc, (pre g).naturality u', ← Category.assoc, coev_app_comp_pre_app]
  simp only [Category.assoc, ← Functor.map_comp, hm]

/-- The coevaluation at the unit is `unitHom` up to the left unitor. -/
lemma coev_unit_eq (Y : C) :
    (ihom.coev (𝟙_ C)).app Y = StableAdams.ConnectiveComplexKTheory.SymStab.IhomComp.unitHom Y ≫ (ihom (𝟙_ C)).map (λ_ Y).inv := by
  rw [StableAdams.ConnectiveComplexKTheory.SymStab.IhomComp.unitHom, curry_eq, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

end Gen

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.SSetW

/-! ### Levels of mapping objects -/

/-- Weakness of the underlying map is invariant under a natural isomorphism (generic). -/
theorem weak_map_iff_of_iso {D : Type*} [Category D] {P Q : D ⥤ PointedSSet.{0}} (α : P ≅ Q) {E F : D}
    (h : E ⟶ F) : IsWeakEquivalence (P.map h).right ↔ IsWeakEquivalence (Q.map h).right := by
  have e : (P.map h).right ≫ (α.hom.app F).right = (α.hom.app E).right ≫ (Q.map h).right := by
    rw [← Under.comp_right, ← Under.comp_right]
    exact congrArg Under.Hom.right (α.hom.naturality h)
  exact weak_iff_of_square e (weak_iso_right (α.app F)) (weak_iso_right (α.app E))

/-- `[𝟙, g]` is weak iff `g` is (generic, pointed simplicial sets). -/
theorem weak_ihom_unit_iff {X Y : PointedSSet.{0}} (g : X ⟶ Y) :
    IsWeakEquivalence ((ihom (𝟙_ PointedSSet.{0})).map g).right ↔ IsWeakEquivalence g.right := by
  have e : g.right ≫ (IhomComp.unitHom Y).right =
      (IhomComp.unitHom X).right ≫ ((ihom (𝟙_ PointedSSet.{0})).map g).right := by
    rw [← Under.comp_right, ← Under.comp_right]
    exact congrArg Under.Hom.right (IhomComp.unitHom_natural g)
  exact (weak_iff_of_square e (weak_iso_right (asIso (IhomComp.unitHom Y)))
    (weak_iso_right (asIso (IhomComp.unitHom X)))).symm

/-- `Map(F_nS⁰, h)` is weak iff level `n` of `h` is. -/
theorem ev_weak_iff (n : ℕ) {E F : SymmetricSpectrum} (h : E ⟶ F) :
    IsWeakEquivalence ((spMap (Wa n)).map h).right ↔ IsWeakEquivalence ((evSpectrum n).map h).right :=
  (weak_map_iff_of_iso (freeMapIso n (𝟙_ PointedSSet.{0})) h).trans (weak_ihom_unit_iff _)

/-- `[X, pre g] ≫ φ = φ ≫ pre (g ▷ X)` transports weakness (generic, after any functor to pointed sets). -/
theorem weak_phi_pre_iff {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    (R : C ⥤ PointedSSet.{0}) {B B' : C} (g : B ⟶ B') (X W : C) :
    IsWeakEquivalence ((ihom X ⋙ R).map ((pre g).app W)).right ↔
      IsWeakEquivalence (R.map ((pre (g ▷ X)).app W)).right := by
  have e : ((ihom X ⋙ R).map ((pre g).app W)).right ≫ (R.map (IhomComp.phi B X W)).right =
      (R.map (IhomComp.phi B' X W)).right ≫ (R.map ((pre (g ▷ X)).app W)).right := by
    rw [← Under.comp_right, ← Under.comp_right, Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun φ => (R.map φ).right) (IhomComp.phi_pre g X W)
  exact weak_iff_of_square e (weak_iso_right (R.mapIso (asIso (IhomComp.phi B X W))))
    (weak_iso_right (R.mapIso (asIso (IhomComp.phi B' X W))))

/-- **Level `n` of `[g, W]` is weak iff `Map(g ▷ F_nS⁰, W)` is.** -/
theorem pre_lev_iff {B B' : SymmetricSpectrum} (g : B ⟶ B') (W : SymmetricSpectrum) (n : ℕ) :
    IsWeakEquivalence ((evSpectrum n).map ((pre g).app W)).right ↔
      IsWeakEquivalence (mapPre (g ▷ Wa n) W).right := by
  have h1 : IsWeakEquivalence ((evSpectrum n).map ((pre g).app W)).right ↔
      IsWeakEquivalence ((spMap (Wa n)).map ((pre g).app W)).right := (ev_weak_iff n _).symm
  have h2 : IsWeakEquivalence ((ihom (Wa n) ⋙ evSpectrum 0).map ((pre g).app W)).right ↔
      IsWeakEquivalence ((evSpectrum 0).map ((pre (g ▷ Wa n)).app W)).right :=
    weak_phi_pre_iff (evSpectrum 0) g (Wa n) W
  exact h1.trans (h2.trans ⟨mapPre_weak_of_pre, weak_pre_of_mapPre⟩)

/-- The `Map(f, Z)` spelling and the category-quiver `MapG` spelling of the `J_p` statements
(generic in `f`; the quiver identification is `mapG_op_quiver`). -/
theorem mapPre_iff_mapGq {A B : SymmetricSpectrum} (f : A ⟶ B) (Z : SymmetricSpectrum) :
    IsWeakEquivalence (mapPre f Z).right ↔ IsWeakEquivalence
      ((MapG.map (@Quiver.Hom.op SymmetricSpectrum CategoryStruct.toQuiver A B f)).app Z).right := by
  constructor
  · exact weak_mapG_of_mapPre f Z
  · intro h
    rw [← mapG_op_quiver] at h
    exact h

/-- Weakness of a bifunctor's contravariant action is invariant under isomorphism of arrows (generic). -/
theorem weak_bif_iff_of_sq {D : Type*} [Category D] (M : Dᵒᵖ ⥤ D ⥤ PointedSSet.{0}) {A B A' B' : D}
    (f : A ⟶ B) (f' : A' ⟶ B') (i : A ≅ A') (j : B ≅ B') (h : f ≫ j.hom = i.hom ≫ f') (Z : D) :
    IsWeakEquivalence ((M.map f.op).app Z).right ↔ IsWeakEquivalence ((M.map f'.op).app Z).right := by
  have e : ((M.map f'.op).app Z).right ≫ ((M.mapIso i.op).app Z).hom.right =
      ((M.mapIso j.op).app Z).hom.right ≫ ((M.map f.op).app Z).right := by
    rw [← Under.comp_right, ← Under.comp_right]
    change ((M.map f'.op ≫ M.map i.hom.op).app Z).right = ((M.map j.hom.op ≫ M.map f.op).app Z).right
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h]
  exact (weak_iff_of_square e (weak_iso_right ((M.mapIso i.op).app Z))
    (weak_iso_right ((M.mapIso j.op).app Z))).symm

/-- `Map(-, Z)` weakness is invariant under isomorphism of arrows. -/
theorem mapPre_weak_iff_of_sq {A B A' B' : SymmetricSpectrum} (f : A ⟶ B) (f' : A' ⟶ B') (i : A ≅ A')
    (j : B ≅ B') (h : f ≫ j.hom = i.hom ≫ f') (Z : SymmetricSpectrum) :
    IsWeakEquivalence (mapPre f Z).right ↔ IsWeakEquivalence (mapPre f' Z).right :=
  weak_bif_iff_of_sq MapG f f' i j h Z

/-! ### Free shifts -/

/-- `F_1K ⊗ F_nS⁰ ≅ F_{1+n}K`. -/
def freeShiftIso (n : ℕ) (K : PointedSSet.{0}) : (freeSpectrum 1).obj K ⊗ Wa n ≅ (freeSpectrum (1 + n)).obj K :=
  freeFreeIso 1 n K (𝟙_ PointedSSet.{0}) ≪≫ (freeSpectrum (1 + n)).mapIso (ρ_ K)

lemma freeShiftIso_natural (n : ℕ) {K K' : PointedSSet.{0}} (v : K ⟶ K') :
    ((freeSpectrum 1).map v ▷ Wa n) ≫ (freeShiftIso n K').hom =
      (freeShiftIso n K).hom ≫ (freeSpectrum (1 + n)).map v := by
  have h := freeFreeIso_natural 1 n v (𝟙 (𝟙_ PointedSSet.{0}))
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id] at h
  simp only [freeShiftIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    MonoidalCategory.tensorHom_id, rightUnitor_naturality]

theorem mapPre_shift_iff (n : ℕ) {K K' : PointedSSet.{0}} (v : K ⟶ K') (Z : SymmetricSpectrum) :
    IsWeakEquivalence (mapPre ((freeSpectrum 1).map v ▷ Wa n) Z).right ↔
      IsWeakEquivalence (mapPre ((freeSpectrum (1 + n)).map v) Z).right :=
  mapPre_weak_iff_of_sq _ _ (freeShiftIso n K) (freeShiftIso n K') (freeShiftIso_natural n v) Z

/-! ### `J_p`-fibrancy as levelwise invertibility of the contravariant scalar -/

lemma weak_lev_iff (n : ℕ) {E F : SymmetricSpectrum} (f : E ⟶ F) :
    IsWeakEquivalence (lev n f) ↔ IsWeakEquivalence ((evSpectrum n).map f).right := Iff.rfl

/-- Level `n` of `[F₁d, V]` is weak iff `Map(F_{1+n}d, V)` is (any pointed `d`). -/
theorem pre_free_lev_iff {K L : PointedSSet.{0}} (d : K ⟶ L) (V : SymmetricSpectrum) (n : ℕ) :
    IsWeakEquivalence ((evSpectrum n).map ((pre ((freeSpectrum 1).map d)).app V)).right ↔
      IsWeakEquivalence (mapPre ((freeSpectrum (1 + n)).map d) V).right :=
  (pre_lev_iff _ V n).trans (mapPre_shift_iff n d V)

/-- Forward half: on a `J_p`-fibrant `V`, `[F₁d_s, V]` is weak at every level. -/
theorem pre_lev_of_rlp_Jp (p : ℕ) {V : SymmetricSpectrum} (hp : (Jp p).rlp (terminal.from V))
    (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}) (n : ℕ) :
    IsWeakEquivalence ((evSpectrum n).map ((pre ((freeSpectrum 1).map (dPoly s.1 s.2.1))).app V)).right := by
  exact (pre_free_lev_iff _ V n).2
    ((mapPre_iff_mapGq _ V).2 (((rlp_genJp_terminal_iff_local p V).1 hp).2 (1 + n) s))

/-- Backward half, one scalar and one degree. -/
theorem smul_bijective_of_pre_lev {V : SymmetricSpectrum} (hK : IsLevelKan V) (hΩ : IsOmegaSpectrum V)
    (s : ℕ) (hs : 0 < s)
    (h : ∀ n : ℕ, IsWeakEquivalence ((evSpectrum n).map ((pre ((freeSpectrum 1).map (dPoly s hs))).app V)).right)
    (q : ℤ) : Function.Bijective (fun x : (forgetSeq.obj V).stableHomotopyGroup q => s • x) := by
  have hw : ∀ n : ℕ, IsWeakEquivalence (mapPre ((freeSpectrum (1 + n)).map (dPoly s hs)) V).right :=
    fun n => (pre_free_lev_iff _ V n).1 (h n)
  have hq : StableAdams.LevelToStableHomotopyGroup.orderedDegree (1 + (-q).toNat + 1) ((q + (-q).toNat).toNat + 2) = q := by
    simp only [StableAdams.LevelToStableHomotopyGroup.orderedDegree]; omega
  have hb := (dPoly_pre_weak_iff (1 + (-q).toNat) s hs hK hΩ).1
    ((mapPre_freeMap_weak_iff _ V (1 + (-q).toNat)).1 ((mapPre_iff_mapGq _ V).1 (hw _))) ((q + (-q).toNat).toNat)
  exact (smul_bijective_iff (StableAdams.LevelToStableHomotopyGroup.degreeEquiv (forgetSeq.obj V) hq) s).1 hb

/-- **`J_p`-fibrant = `[F₁d_s, -]` levelwise weak.** For a `J`-fibrant `V`, `V` is `J_p`-fibrant iff for every
`s > 0` prime to `p` the precomposition `[F₁d_s, V] : [F₁C, V] ⟶ [F₁C_s, V]` is a level weak equivalence. -/
theorem rlp_Jp_iff_pre_levelW (p : ℕ) {V : SymmetricSpectrum} (hV : J.rlp (terminal.from V)) :
    (Jp p).rlp (terminal.from V) ↔ ∀ s : {s : ℕ // 0 < s ∧ Nat.Coprime s p},
      levelW ((pre ((freeSpectrum 1).map (dPoly s.1 s.2.1))).app V) := by
  obtain ⟨hK, hΩ⟩ := (rlp_genJ_terminal_iff_omega V).1 hV
  constructor
  · intro hp s n
    exact (weak_lev_iff n _).2 (pre_lev_of_rlp_Jp p hp s n)
  · intro h
    rw [rlp_genJp_terminal_iff_smul]
    exact ⟨⟨hK, hΩ⟩, fun s q => smul_bijective_of_pre_lev hK hΩ s.1 s.2.1
      (fun n => (weak_lev_iff n _).1 (h s n)) q⟩

end StableAdams.SmashingLocalization
