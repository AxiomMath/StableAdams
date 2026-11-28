module

public import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.Step
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Iterated
import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.PrincipalFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unit ladder of a principal fibration over a prime field `ℤ ↠ R`

For a commutative ring `R`, `unitAff R X : X ⟶ Tot (C^•_{A_R} X)` is the completion unit
(`unitAff_naturality`, `unitAff_pt`; over `𝔽_p` it is `Totalization.completionUnit p`). For a principal
Kan fibration `q : E ⟶ B` with fibre `(Ω, ω₀)` (`PrincipalAct`), surjective in every degree, with
connected `Ω` and connected Kan `E`, over a prime field `ℤ ↠ R`:

* `resQTot q e₀ = Tot C^•(q)` is a Kan fibration, and `ψ = fibreMap` of the unit square
  `unitAff E ≫ resQTot = q ≫ unitAff B` is the induced map of fibres;
* **`fibComp`**: the explicit weak equivalence `W' : Tot C^• Ω ⟶ fibre (resQTot) (resQTot (unitAff E e₀))`
  (`isWeakEquivalence_fibComp`), the composite of `(Tot C^•(⊤ ⊆ C^•Ω))⁻¹`, the principal
  fibration lemma `Tot C^•(fibInclAct)` and the identification `Tot (ker C^•q) ≅ fibre`;
* **`unitAff_fibComp`**: `unitAff Ω ≫ W' = fibInclLift P ≫ ψ` — the unit of the fibre and the fibre
  map of the unit square agree under the principal fibration lemma.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution SSet
  SSet.modelCategoryQuillen

/-! ### The unit over any coefficient ring -/

section Unit

variable (R : Type u) [CommRing R]

/-- The completion unit `X ⟶ Tot (C^•_{A_R} X)`. -/
def unitAff (X : SSet.{u}) : X ⟶ Tot.obj (resolution (simplicialMonad R) X) :=
  totLift (augmentedResolution (simplicialMonad R) X).hom

theorem unitAff_naturality {X Y : SSet.{u}} (φ : X ⟶ Y) :
    φ ≫ unitAff R Y = unitAff R X ≫ Tot.map (resolutionMap (simplicialMonad R) φ) := by
  refine (comp_totLift φ _).trans (Eq.trans ?_ (totLift_comp _ (resolutionMap _ φ)).symm)
  congr 1
  refine NatTrans.ext (funext fun n => ?_)
  change 𝟙 _ ≫ φ ≫ coaug (simplicialMonad R) Y n =
    𝟙 _ ≫ coaug (simplicialMonad R) X n ≫ pwMap _ (n.len + 1) φ
  rw [Category.id_comp, Category.id_comp]
  exact (wordMap_natural (simplicialMonad R) X φ (Fin.elim0 : Fin 0 → Fin (n.len + 1))
    (monotone_elim0 _)).symm

/-- **The unit sends the base point to the zero vertex.** -/
theorem unitAff_pt (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    (unitAff R X).app _ x₀ = (resPt (R := R) X x₀).totZero := by
  have h : (SSet.yonedaEquiv.symm x₀ ≫ unitAff R X :
      (Δ[0] : SSet.{u}) ⟶ Tot.obj (resPt (R := R) X x₀).Z) =
      (resPt (R := R) X x₀).totZeroMap := by
    refine (comp_totLift _ _).trans ?_
    rw [PtLin.totZeroMap]
    congr 1
    ext n p pt
    have hz := PtLin.zeroSection_app_app (resPt (R := R) X x₀) n.len p pt
    rw [E_zero] at hz
    refine Eq.trans ?_ hz.symm
    change (coaug (simplicialMonad R) X n).app p ((SSet.yonedaEquiv.symm x₀).app p pt) = _
    rw [x0p_eq]
    rfl
  exact ((congrArg ((unitAff R X).app _) (Equiv.apply_symm_apply SSet.yonedaEquiv x₀)).symm.trans
    (SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm x₀) (unitAff R X)).symm).trans
      (congrArg SSet.yonedaEquiv h)

lemma completionUnit_eq_unitAff (p : ℕ) [Fact p.Prime] (X : SSet.{u}) :
    completionUnit p X = unitAff (Fp.{u} p) X := rfl

end Unit

/-! ### Fibres over equal subcomplexes and points -/

section FibreIso

lemma subIsoOfEq_hom_ι {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B)
    (h' : (A : SSet.{u}) = (B : SSet.{u})) : eqToHom h' ≫ B.ι = A.ι := by
  subst h
  rfl

lemma fibreIsoOfEq_hom_ι {E B : SSet.{u}} (p : E ⟶ B) {y y' : B _⦋0⦌} (h : y = y') :
    (fibreIsoOfEq p h).hom ≫ (fibre p y').ι = (fibre p y).ι := by
  subst h
  rfl

lemma fibreIsoOfIsPullback_hom_ι {P E B C : SSet.{u}} {t : P ⟶ E} {p : P ⟶ B} {r : E ⟶ C}
    {b : B ⟶ C} (h : IsPullback t p r b) (e : P _⦋0⦌) :
    (fibreIsoOfIsPullback h e).hom ≫ (fibre r (r.app _ (t.app _ e))).ι =
      (fibre p (p.app _ e)).ι ≫ t := rfl

variable {R : Type u} [CommRing R] {A B : PtLin R}

/-- `Tot (ker g) ≅ fibre (Tot g) 0`, with its composite to `Tot A` (`kerFibIso_hom_ι`). -/
def kerFibIso (g : PtLin.Hom A B) :
    (Tot.obj (PtLin.sub g.kerFam).Z) ≅ (fibre (Tot.map g.φ) B.totZero : SSet.{u}) := by
  have hP := (PtLin.isPullback_ker g).map Tot
  let e₀ : (Tot.obj (PtLin.sub g.kerFam).Z) _⦋0⦌ := (PtLin.sub g.kerFam).totZero
  have h1 : (Tot.map (PtLin.subInc g.kerFam)).app _ e₀ = A.totZero :=
    PtLin.totZero_map ⟨PtLin.subInc g.kerFam, PtLin.subIncHom g.kerFam⟩
  have h2 : (Tot.map g.φ).app _ A.totZero = B.totZero := PtLin.totZero_map g
  have htop : (⊤ : (Tot.obj (PtLin.sub g.kerFam).Z).Subcomplex) =
      fibre (Tot.map (PtLin.subToPt g.kerFam)) ((Tot.map (PtLin.subToPt g.kerFam)).app _ e₀) := by
    ext r x
    rw [mem_fibre_iff]
    exact iff_of_true trivial (PtLin.tot_const_pt_eq _ _)
  exact (Subcomplex.topIso _).symm ≪≫ eqToIso (by rw [htop]) ≪≫
    fibreIsoOfIsPullback hP e₀ ≪≫ fibreIsoOfEq _ (h1.symm ▸ h2 :
      (Tot.map g.φ).app _ ((Tot.map (PtLin.subInc g.kerFam)).app _ e₀) = B.totZero)

lemma kerFibIso_hom_ι (g : PtLin.Hom A B) :
    (kerFibIso g).hom ≫ (fibre (Tot.map g.φ) B.totZero).ι = Tot.map (PtLin.subInc g.kerFam) := by
  have hP := (PtLin.isPullback_ker g).map Tot
  let e₀ : (Tot.obj (PtLin.sub g.kerFam).Z) _⦋0⦌ := (PtLin.sub g.kerFam).totZero
  have htop : (⊤ : (Tot.obj (PtLin.sub g.kerFam).Z).Subcomplex) =
      fibre (Tot.map (PtLin.subToPt g.kerFam)) ((Tot.map (PtLin.subToPt g.kerFam)).app _ e₀) := by
    ext r x
    rw [mem_fibre_iff]
    exact iff_of_true trivial (PtLin.tot_const_pt_eq _ _)
  dsimp only [kerFibIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  simp only [Category.assoc]
  rw [fibreIsoOfEq_hom_ι, fibreIsoOfIsPullback_hom_ι,
    reassoc_of% (subIsoOfEq_hom_ι htop (by rw [htop])), ← Category.assoc,
    Subcomplex.topIso_inv_ι, Category.id_comp]

end FibreIso

/-! ### The ladder -/

instance isIso_tot_subIncTop {R : Type u} [CommRing R] (A : PtLin R) :
    IsIso (Tot.map (subIncLin (PtLin.topSubFam A)).φ) := by
  have := isIso_subInc_top A
  infer_instance

section Ladder

variable {F : Type u} [Field F] (hZ : ∀ c : F, ∃ n : ℤ, (n : F) = c)
  {E B : SSet.{u}} [KanComplex E] [KanComplex B] (q : E ⟶ B) [Fibration q] (e₀ : E _⦋0⦌)
  (hq : ∀ p, Function.Surjective (q.app p))
  {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌} (P : PrincipalAct q e₀ Ω ω₀)

/-- `Tot C^•(q)`. -/
abbrev resQTot : Tot.obj (RCech F 0 (Eov q e₀)).Z ⟶ Tot.obj (resPt (R := F) B (q.app _ e₀)).Z :=
  Tot.map (resQ F q e₀).φ

omit [KanComplex E] [KanComplex B] [Fibration q] in
include hq in
lemma fibration_resQTot : Fibration (resQTot (F := F) q e₀) :=
  fibration_tot_resHom (R := F) q rfl hq

omit [KanComplex E] [KanComplex B] [Fibration q] in
/-- The unit square `unitAff E ≫ Tot C^•(q) = q ≫ unitAff B`. -/
lemma unitAff_square :
    (unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z) ≫ resQTot (F := F) q e₀ =
      q ≫ (unitAff F B : B ⟶ Tot.obj (resPt (R := F) B (q.app _ e₀)).Z) :=
  (unitAff_naturality F q).symm

omit [KanComplex E] [KanComplex B] [Fibration q] in
lemma resQTot_unit_pt : (resPt (R := F) B (q.app _ e₀)).totZero =
    (resQTot (F := F) q e₀).app _ ((unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z).app _ e₀) := by
  rw [unitAff_pt]
  exact (PtLin.totZero_map _).symm

/-- **The fibre comparison** `Tot C^• Ω ⟶ fibre (Tot C^•(q)) (unit e₀)`. -/
def fibComp : Tot.obj (resPt (R := F) Ω ω₀).Z ⟶
    (fibre (resQTot (F := F) q e₀) ((resQTot (F := F) q e₀).app _ ((unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z).app _ e₀)) : SSet.{u}) :=
  inv (Tot.map (subIncLin (PtLin.topSubFam (resPt (R := F) Ω ω₀))).φ) ≫
    Tot.map (fibInclRes (R := F) P).φ ≫ (kerFibIso (resQ F q e₀)).hom ≫
      (fibreIsoOfEq _ (resQTot_unit_pt q e₀)).hom

omit [KanComplex B] in
include hZ hq in
/-- **The fibre comparison is a weak equivalence** (the principal fibration lemma). -/
theorem isWeakEquivalence_fibComp (hΩ : Subsingleton Ω.π₀) (hE : Subsingleton E.π₀) :
    SSetW.IsWeakEquivalence (fibComp (F := F) q e₀ P) := by
  have h1 := isWeakEquivalence_tot_fibIncl_int hZ P hq hΩ hE
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (h1.comp
    ((@SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)).comp
      (@SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _))))

/-- The fibre map of the unit square. -/
abbrev unitFibreMap : (fibre q (q.app _ e₀) : SSet.{u}) ⟶
    (fibre (resQTot (F := F) q e₀) ((resQTot (F := F) q e₀).app _ ((unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z).app _ e₀)) : SSet.{u}) :=
  fibreMap q e₀ (resQTot (F := F) q e₀) (unitAff_square q e₀)

omit [KanComplex E] [KanComplex B] [Fibration q] in
/-- The fibre comparison followed by the fibre inclusion. -/
theorem fibComp_ι :
    fibComp (F := F) q e₀ P ≫ (fibre (resQTot (F := F) q e₀) ((resQTot (F := F) q e₀).app _
      ((unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z).app _ e₀))).ι =
      inv (Tot.map (subIncLin (PtLin.topSubFam (resPt (R := F) Ω ω₀))).φ) ≫
        Tot.map (fibInclRes (R := F) P).φ ≫ Tot.map (PtLin.subInc (resQ F q e₀).kerFam) := by
  have e1 : (kerFibIso (resQ F q e₀)).hom ≫ (fibreIsoOfEq _ (resQTot_unit_pt (F := F) q e₀)).hom ≫
      (fibre (resQTot (F := F) q e₀) ((resQTot (F := F) q e₀).app _
        ((unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z).app _ e₀))).ι =
        Tot.map (PtLin.subInc (resQ F q e₀).kerFam) := by
    rw [fibreIsoOfEq_hom_ι, kerFibIso_hom_ι]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans e1))))

omit [KanComplex E] [KanComplex B] [Fibration q] in
/-- **The ladder**: `unitAff Ω ≫ W' = fibInclLift P ≫ ψ`. -/
theorem unitAff_fibComp :
    (unitAff F Ω : Ω ⟶ Tot.obj (resPt (R := F) Ω ω₀).Z) ≫ fibComp (F := F) q e₀ P =
      fibInclLift P ≫ unitFibreMap (F := F) q e₀ := by
  apply (cancel_mono (fibre (resQTot (F := F) q e₀) ((resQTot (F := F) q e₀).app _
    ((unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z).app _ e₀))).ι).1
  have h2 : Tot.map (fibInclRes (R := F) P).φ ≫ Tot.map (PtLin.subInc (resQ F q e₀).kerFam) =
      Tot.map (subIncLin (PtLin.topSubFam (resPt (R := F) Ω ω₀))).φ ≫
        Tot.map (resHom (R := F) (y₀ := e₀) (fibInclAct P) (fibIncl_pt P)).φ :=
    (Tot.map_comp _ _).symm.trans ((congrArg Tot.map (fibInclRes_inc (R := F) P)).trans
      (Tot.map_comp _ _))
  have hL : ((unitAff F Ω : Ω ⟶ Tot.obj (resPt (R := F) Ω ω₀).Z) ≫ fibComp (F := F) q e₀ P) ≫
      (fibre (resQTot (F := F) q e₀) ((resQTot (F := F) q e₀).app _
        ((unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z).app _ e₀))).ι =
      (unitAff F Ω : Ω ⟶ Tot.obj (resPt (R := F) Ω ω₀).Z) ≫
        Tot.map (resHom (R := F) (y₀ := e₀) (fibInclAct P) (fibIncl_pt P)).φ := by
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((fibComp_ι q e₀ P).trans ?_))
    exact (congrArg (_ ≫ ·) h2).trans (IsIso.inv_hom_id_assoc _ _)
  refine hL.trans ((unitAff_naturality F (fibInclAct P)).symm.trans ?_)
  rfl

end Ladder

end StableAdams.ArithmeticFractureSquare.ModP
