module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.PowerMap
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.PermutativeFunctorSectionMaps
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.SectionFactors
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionReduction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The analytic Adams operation is the singular complex of a continuous map acting by `z ↦ z^k`

For the integral Adams operation `psiSNHom k` and every actual rigid nerve `D_J^S`:

* `psiC k J S`: the induced map of the `ℂ`-form rigid nerve (`bcNerveIso` transport of the base change);
* **`psiAnTop k J S`**: the induced **continuous** self-map of the analytic nerve space `topDiag (anAct J S)`
  (transport along `anRigTopIso`);
* **`psiAnTop_sec`**: in the analytic coordinates (`E0anRigIso`, `anRigTopIso`), the rigid-section map
  `E0an.map (homRCC (psiSNHom k))` is `diagSingMap (psiAnTop k J S)`: the analytic Adams
  operation is the singular complex of a continuous map of simplicial spaces;
* `secPt_psiAnTop`, **`psiAnTop_coord`**: under the model coordinates `Θ` of the analytic point action,
  `psiAnTop k J S` acts by the model Adams operation `uCoord (·)^k` (`z ↦ z^k` on labels, `normalizerMap (·)^k` on
  normalizers), from `rigPtsIso_psi` and `secPt_Θ`;
* generic: `sec_conj`, `coord_transfer`, `diag_conj`, `whiskerRight_conj`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

section generic

/-- A natural transformation conjugates a transported endomorphism (generic). -/
lemma sec_conj {𝒞 : Type*} [Category 𝒞] {𝒟 : Type*} [Category 𝒟] {E E' : 𝒞 ⥤ 𝒟} (β : E ⟶ E') {X : 𝒞}
    (g : X ⟶ X) {R T : 𝒟} (d : E'.obj X ≅ R) (a : R ≅ T) (c : R ⟶ R) (hc : c = d.inv ≫ E'.map g ≫ d.hom) :
    (β.app X ≫ d.hom ≫ a.hom) ≫ (a.inv ≫ c ≫ a.hom) = E.map g ≫ β.app X ≫ d.hom ≫ a.hom := by
  subst hc
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (β.naturality_assoc g _).symm

/-- Transfer of a square along an epimorphism (generic). -/
lemma coord_transfer {𝒞 : Type*} [Category 𝒞] {A B C' : 𝒞} (s : A ⟶ B) [Epi s] {f : B ⟶ B} {w : A ⟶ A}
    {θ : B ⟶ C'} {r : A ⟶ C'} {u : C' ⟶ C'} (h1 : s ≫ f = w ≫ s) (h2 : s ≫ θ = r) (h3 : w ≫ r = r ≫ u) :
    f ≫ θ = θ ≫ u := by
  rw [← cancel_epi s, ← Category.assoc, h1, Category.assoc, h2, h3, ← h2, Category.assoc]

/-- Functoriality of a transported endomorphism (generic). -/
lemma diag_conj {𝒜 ℬ 𝒮 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒮] (Ψ : 𝒜 ⥤ ℬ) (Φ : ℬ ⥤ 𝒮) {X' Y : 𝒜}
    {T : ℬ} (e : X' ≅ Y) (a : Ψ.obj X' ≅ T) (m : Y ⟶ Y) :
    Φ.map (Ψ.map m) ≫ Φ.map (Ψ.map e.inv) ≫ Φ.map a.hom =
      (Φ.map (Ψ.map e.inv) ≫ Φ.map a.hom) ≫ Φ.map (a.inv ≫ Ψ.map (e.hom ≫ m ≫ e.inv) ≫ a.hom) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← Φ.map_comp_assoc a.hom a.inv, Iso.hom_inv_id, Φ.map_id, Category.id_comp,
    ← Φ.map_comp_assoc (Ψ.map e.inv) (Ψ.map e.hom), ← Ψ.map_comp, Iso.inv_hom_id, Ψ.map_id, Φ.map_id,
    Category.id_comp]

/-- Whiskering a conjugate (generic). -/
lemma whiskerRight_conj {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ] {P Q : 𝒞 ⥤ 𝒟} (a : P ≅ Q)
    (W : P ⟶ P) (F : 𝒟 ⥤ ℰ) :
    Functor.whiskerRight (a.inv ≫ W ≫ a.hom) F =
      (Functor.isoWhiskerRight a F).inv ≫ Functor.whiskerRight W F ≫ (Functor.isoWhiskerRight a F).hom := by
  ext s
  simp

/-- The conjugate of a map by an isomorphism, under a functor (generic). -/
lemma map_conj {𝒜 𝒮 : Type*} [Category 𝒜] [Category 𝒮] (D : 𝒜 ⥤ 𝒮) {X' Y : 𝒜} (e : X' ≅ Y) (m : Y ⟶ Y) :
    D.map (e.hom ≫ m ≫ e.inv) = (D.mapIso e.symm).inv ≫ D.map m ≫ (D.mapIso e.symm).hom := by
  simp

end generic

variable (k : ℕ) (hk : 0 < k) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The integral Adams operation on the `ℂ`-form rigid nerve.** -/
def psiC : rigN fixedSN J S ⟶ rigN fixedSN J S :=
  (bcNerveIso J S).hom ≫ bcC.map (homDiag (psiSNHom k hk) (I := J) S) ≫ (bcNerveIso J S).inv

/-- **The analytic Adams operation as a continuous self-map of the analytic nerve space.** -/
def psiAnTop : topDiag (anAct J S) ⟶ topDiag (anAct J S) :=
  (anRigTopIso J S).inv ≫ Functor.whiskerRight (psiC k hk J S) ptFunctor ≫ (anRigTopIso J S).hom

/-- **The rigid-section map of the analytic Adams operation is the singular complex of `psiAnTop`.** -/
theorem psiAnTop_sec :
    E0an.map (homRCC CT hRT hRT (psiSNHom k hk) J S) ≫ (E0anRigIso J S).hom ≫ diagSingMap (anRigTopIso J S).hom =
      ((E0anRigIso J S).hom ≫ diagSingMap (anRigTopIso J S).hom) ≫ diagSingMap (psiAnTop k hk J S) :=
  diag_conj ((Functor.whiskeringRight _ _ _).obj ptFunctor)
    ((Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ bisimplicialDiag) (bcNerveIso J S) (anRigTopIso J S)
    (bcC.map (homDiag (psiSNHom k hk) (I := J) S))

lemma ptDisc_psiC :
    ptDiscFunctor.map (psiC k hk J S) =
      (ptDiscFunctor.mapIso (bcNerveIso J S).symm).inv ≫
        E0disc.map (homRCC CT hRT hRT (psiSNHom k hk) J S) ≫ (ptDiscFunctor.mapIso (bcNerveIso J S).symm).hom :=
  map_conj ptDiscFunctor (bcNerveIso J S) (bcC.map (homDiag (psiSNHom k hk) (I := J) S))

lemma whiskerRight_psiAnTop :
    Functor.whiskerRight (psiAnTop k hk J S) (forget TopCat) =
      (Functor.isoWhiskerRight (anRigTopIso J S) (forget TopCat)).inv ≫ ptDiscFunctor.map (psiC k hk J S) ≫
        (Functor.isoWhiskerRight (anRigTopIso J S) (forget TopCat)).hom :=
  whiskerRight_conj (anRigTopIso J S) (Functor.whiskerRight (psiC k hk J S) ptFunctor) (forget TopCat)

/-- The `ℂ`-points section bijection conjugates `ψ^k` on `ℂ`-points to the analytic Adams operation. -/
theorem secPt_psiAnTop :
    secPt J S ≫ Functor.whiskerRight (psiAnTop k hk J S) (forget TopCat) =
      (E0F ℂ).map (homRCC CT hRT hRT (psiSNHom k hk) J S) ≫ secPt J S := by
  rw [whiskerRight_psiAnTop]
  exact sec_conj bcNat (homRCC CT hRT hRT (psiSNHom k hk) J S) (ptDiscFunctor.mapIso (bcNerveIso J S).symm)
    (Functor.isoWhiskerRight (anRigTopIso J S) (forget TopCat)) (ptDiscFunctor.map (psiC k hk J S))
    (ptDisc_psiC k hk J S)

/-- **In the model coordinates `Θ` of the analytic point action, the analytic Adams operation is `z ↦ z^k`.** -/
theorem psiAnTop_coord :
    Functor.whiskerRight (psiAnTop k hk J S) (forget TopCat) ≫ (Θ J S).ptDiagHom =
      (Θ J S).ptDiagHom ≫ (uCoord (powMonoidHom k) J S).ptDiagHom :=
  coord_transfer (secPt J S) (secPt_psiAnTop k hk J S) (secPt_Θ J S) (rigPtsIso_psi J S k hk)

end StableAdams.ArithmeticFractureSquare.PointNerve
