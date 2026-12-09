module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeSequence
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.CompositeZero
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of the actual homology long exact sequence of a map

For `f : E ⟶ E'`, the literal replacement maps `Qf`, `incl = attachedBase (Qf) : QE' ⟶ C(Qf)` and the actual
boundary `hcofBdry`, under the hypothesis `CofiberExactH`:

* **`les_exact_target`**: `H_i(QE; K) →(Qf)_* H_i(QE'; K) →incl_* H_i(C(Qf); K)` is exact;
* **`les_exact_cone`**: `H_{i+1}(QE'; K) →incl_* H_{i+1}(C(Qf); K) →∂ H_i(E; K)` is exact;
* **`les_exact_source`**: `H_{i+1}(C(Qf); K) →∂ H_i(E; K) →f_* H_i(E'; K)` is exact.

The transfer uses `hat`, the replacement comparisons `q : Q(QX) ⟶ QX` (`q_WOmega`) and
`tensor_exact`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone

/-- Exactness along a ladder of bijections pointing to the known exact row. -/
theorem exact_transfer' {X Y Z X' Y' Z' : Type*} [Zero Z] [Zero Z'] {f : X → Y} {g : Y → Z} {f' : X' → Y'}
    {g' : Y' → Z'} (ex : X' → X) (ey : Y' → Y) (ez : Z' → Z) (hx : Function.Surjective ex)
    (hy : Function.Bijective ey) (hz : Function.Injective ez) (hz0 : ez 0 = 0) (s1 : ∀ x, f (ex x) = ey (f' x))
    (s2 : ∀ y, g (ey y) = ez (g' y)) (h : Function.Exact f g) : Function.Exact f' g' := by
  intro y'
  constructor
  · intro h0
    have h1 : g (ey y') = 0 := by rw [s2, h0, hz0]
    obtain ⟨x, hx'⟩ := (h _).1 h1
    obtain ⟨x', rfl⟩ := hx x
    exact ⟨x', hy.1 (by rw [← s1, hx'])⟩
  · rintro ⟨x', rfl⟩
    apply hz
    rw [← s2, ← s1, hz0]
    exact (h _).2 ⟨_, rfl⟩

variable (K : SymmetricSpectrum) [MonObj K]

omit [MonObj K] in
theorem pmapW_bij (r : ℤ) {X Y : CofSp} (u : X.obj ⟶ Y.obj) (hu : WOmega u) :
    Function.Bijective (pmap r (ob (Hom.Kq K) ◁ cofibrantToMonoidalHo.map (cofHom (X := X) (Y := Y) u))) :=
  pmap_iso_bijective r (whiskerLeftIso (ob (Hom.Kq K)) (isoOfW u hu))

/-- `H_i(X; K) → π_i([QK] ⊗ [Y])` along a replacement comparison `u : QX ⟶ Y`. -/
def hatW (r : ℤ) {X : SymmetricSpectrum} {Y : CofSp} (u : cofRep.obj X ⟶ Y.obj) (x : Hom.hom K r X) :
    piH r (ob (Hom.Kq K) ⊗ ob Y) :=
  pmap r (ob (Hom.Kq K) ◁ cofibrantToMonoidalHo.map (cofHom (X := Hom.Kq X) (Y := Y) u)) (Hom.hat K r x)

theorem hatW_bij (r : ℤ) {X : SymmetricSpectrum} {Y : CofSp} (u : cofRep.obj X ⟶ Y.obj) (hu : WOmega u) :
    Function.Bijective (hatW K r (Y := Y) u) := by
  have h := (pmapW_bij K r (X := Hom.Kq X) (Y := Y) u hu).comp (Hom.hat_bijective K r X)
  exact h

theorem hat_zero (r : ℤ) (X : SymmetricSpectrum) : Hom.hat K r (0 : Hom.hom K r X) = 0 := by
  unfold Hom.hat Hom.toH
  rw [map_zero, map_zero, map_zero]

/-- The ladder square for a map `v : X ⟶ X'` covering `w : Y ⟶ Y'`. -/
theorem hatW_square (r : ℤ) {X X' : SymmetricSpectrum} {Y Y' : CofSp} (v : X ⟶ X') (u : cofRep.obj X ⟶ Y.obj)
    (u' : cofRep.obj X' ⟶ Y'.obj) (w : Y.obj ⟶ Y'.obj) (sq : cofRep.map v ≫ u' = u ≫ w) (x : Hom.hom K r X) :
    pmap r (ob (Hom.Kq K) ◁ cofibrantToMonoidalHo.map (cofHom (X := Y) (Y := Y') w)) (hatW K r (Y := Y) u x) =
      hatW K r (Y := Y') u' (Hom.hmapAdd K r v x) := by
  unfold hatW
  rw [Hom.hat_natural, ← pmap_comp, ← pmap_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← Functor.map_comp, Hom.qmap, Hom.cofHom_comp,
    Hom.cofHom_comp, sq]

/-- The boundary ladder square. -/
theorem hatW_bdry (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (x : Hom.hom K (i + 1) (qcof f)) :
    bdryM i (ob (Hom.Kq K)) (cofBdry (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f))
        (hatW K (i + 1) (Y := cofC (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f)) (cofRepπ.app (qcof f)) x) =
      Hom.hat K i (hcofBdry K i f x) := by
  unfold hatW hcofBdry
  rw [Hom.hat_hbdry, δH, isoOfW, asIso_hom, bdryM_pre]

theorem q_square {X Y : SymmetricSpectrum} (v : X ⟶ Y) :
    cofRep.map (cofRep.map v) ≫ cofRepπ.app (cofRep.obj Y) = cofRepπ.app (cofRep.obj X) ≫ cofRep.map v :=
  cofRepπ.naturality (cofRep.map v)

/-- **Exactness at `H_i(QE'; K)`.** -/
theorem les_exact_target (hE : CofiberExactH) (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (Hom.hmapAdd K i (cofRep.map f)) (Hom.hmapAdd K i (incl f)) := by
  have hX := (tensor_exact (Hom.Kq K) hE (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f) i).1
  refine exact_transfer' (hatW K i (Y := Hom.Kq E) (cofRepπ.app (cofRep.obj E)))
    (hatW K i (Y := Hom.Kq E') (cofRepπ.app (cofRep.obj E')))
    (hatW K i (Y := cofC (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f)) (cofRepπ.app (qcof f)))
    (hatW_bij K i _ (q_WOmega _)).2 (hatW_bij K i _ (q_WOmega _)) (hatW_bij K i _ (q_WOmega _)).1 ?_ ?_ ?_ hX
  · unfold hatW
    rw [hat_zero, map_zero]
  · intro x
    exact hatW_square K i _ _ _ _ (q_square f) x
  · intro y
    exact hatW_square K i _ _ _ _ (cofRepπ.naturality (incl f)) y

/-- **Exactness at `H_{i+1}(C(Qf); K)`.** -/
theorem les_exact_cone (hE : CofiberExactH) (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (Hom.hmapAdd K (i + 1) (incl f)) (hcofBdry K i f) := by
  have hX := (tensor_exact (Hom.Kq K) hE (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f) i).2.1
  refine exact_transfer' (hatW K (i + 1) (Y := Hom.Kq E') (cofRepπ.app (cofRep.obj E')))
    (hatW K (i + 1) (Y := cofC (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f)) (cofRepπ.app (qcof f)))
    (Hom.hat K i) (hatW_bij K (i + 1) _ (q_WOmega _)).2 (hatW_bij K (i + 1) _ (q_WOmega _))
    (Hom.hat_bijective K i E).1 (hat_zero K i E) ?_ ?_ hX
  · intro y
    exact hatW_square K (i + 1) _ _ _ _ (cofRepπ.naturality (incl f)) y
  · intro x
    exact hatW_bdry K i f x

/-- **Exactness at `H_i(E; K)`.** -/
theorem les_exact_source (hE : CofiberExactH) (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (hcofBdry K i f) (Hom.hmapAdd K i f) := by
  have hX := (tensor_exact (Hom.Kq K) hE (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f) i).2.2
  refine exact_transfer' (hatW K (i + 1) (Y := cofC (A := Hom.Kq E) (B := Hom.Kq E') (cofRep.map f))
      (cofRepπ.app (qcof f))) (Hom.hat K i) (Hom.hat K i)
    (hatW_bij K (i + 1) _ (q_WOmega _)).2 (Hom.hat_bijective K i E) (Hom.hat_bijective K i E').1 (hat_zero K i E')
    ?_ ?_ hX
  · intro x
    exact hatW_bdry K i f x
  · intro y
    exact (Hom.hat_natural K i f y).symm

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
