module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SimplicialCategory
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.CGWHAdjunction
public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.Special.MultiplicationCoherence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived model of reduced special Γ-spaces

* `SpecialGamma`: reduced special functors `A : FinPt ⥤ PtSSet` (the full subcategory of
  `GammaSpace` on `IsSpecial`); `FinPt` is the skeleton of the paper's finite pointed sets.
* `W`: objectwise Kan–Quillen weak equivalences, `SSetW.IsWeakEquivalence` of the underlying map
  of simplicial sets at every `S`; multiplicative, with two-out-of-three.
* `C := HammockColumnNormalization.Hammock.HCat W`, the Dwyer–Kan hammock simplicial localization.
* `underlying A := |A(𝟏)|` (Mathlib's realization `SSet.toTop`, the convention of
  `RealizationPiZero`), and `underlyingCGWH A` its CGWH version (`Conventions.realization`).
* the commutative monoid `π₀|A(𝟏)|` with multiplication induced by the fold `𝟐 → 𝟏` through the
  Segal bijection `π₀ A(𝟐) ≃ π₀ A(𝟏) × π₀ A(𝟏)`, and `IsGrouplike`.

No strict commutative topological monoid is substituted for the model: the monoid lives only on
`π₀`, and is derived from the strict Γ-identities and the Segal bijections.
-/

open CategoryTheory Opposite Simplicial Limits

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

open GammaSpace

/-! ### The relative category -/

/-- Reduced special functors `FinPt ⥤ PtSSet`: the full subcategory of Γ-spaces on `IsSpecial`. -/
abbrev SpecialGamma := (GammaSpace.specialProperty.{u}).FullSubcategory

/-- The underlying simplicial set of `A(𝐧)`. -/
abbrev lev (A : SpecialGamma.{u}) (n : ℕ) : SSet.{u} :=
  PtSSet.toSSet.obj (A.obj.obj.obj (FinPt.of n))

/-- The underlying natural transformation of a map of special Γ-spaces. -/
abbrev nt {A P : SpecialGamma.{u}} (f : A ⟶ P) : A.obj.obj ⟶ P.obj.obj := f.hom.hom

/-- Objectwise Kan–Quillen weak equivalences. -/
def W : MorphismProperty SpecialGamma.{u} := fun _ _ f =>
  ∀ S : FinPt, SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((nt f).app S))

lemma W_iff {A P : SpecialGamma.{u}} (f : A ⟶ P) :
    W f ↔ ∀ S : FinPt, SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((nt f).app S)) := Iff.rfl

@[simp] lemma nt_id (A : SpecialGamma.{u}) : nt (𝟙 A) = 𝟙 _ := rfl

@[simp] lemma nt_comp {A P Q : SpecialGamma.{u}} (f : A ⟶ P) (g : P ⟶ Q) :
    nt (f ≫ g) = nt f ≫ nt g := rfl

lemma W_id (A : SpecialGamma.{u}) : W (𝟙 A) := fun S => by
  rw [nt_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact SSetW.isWeakEquivalence_id _

lemma W_comp {A P Q : SpecialGamma.{u}} {f : A ⟶ P} {g : P ⟶ Q} (hf : W f) (hg : W g) :
    W (f ≫ g) := fun S => by
  rw [nt_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp]
  exact (hf S).comp (hg S)

instance : (W.{u}).IsMultiplicative where
  id_mem A := W_id A
  comp_mem _ _ hf hg := W_comp hf hg

instance : (W.{u}).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := W_comp hf hg
  of_postcomp f g hg hfg := fun S => by
    have h := hfg S
    rw [nt_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp] at h
    exact SSetW.IsWeakEquivalence.of_comp_left (hg S) h
  of_precomp f g hf hfg := fun S => by
    have h := hfg S
    rw [nt_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp] at h
    exact SSetW.IsWeakEquivalence.of_comp_right (hf S) h

/-! ### The simplicial localization -/

/-- The simplicial localization: the Dwyer–Kan hammock simplicial category `H(SpecialGamma, W)`. -/
abbrev C : Type (u + 1) := HammockColumnNormalization.Hammock.HCat W.{u}

/-! ### The underlying space -/

/-- The underlying space `|A(𝟏)|` (Mathlib's realization). -/
noncomputable abbrev underlying (A : SpecialGamma.{u}) : TopCat.{u} := |lev A 1|

/-- The underlying space in CGWH, `Conventions.realization (A(𝟏))`. -/
noncomputable abbrev underlyingCGWH (A : SpecialGamma.{u}) : SimplicialModelFunctionComplex.CGWH.{u} :=
  Conventions.realization.obj (lev A 1)

/-! ### The commutative monoid `π₀ A(𝟏)` -/

section Monoid

variable (A : SpecialGamma.{u})

/-- The Segal map `A(𝐧) → A(𝟏)ⁿ`. -/
abbrev seg (n : ℕ) : lev A n ⟶ SSetPow (lev A 1) n := A.obj.segalMap n

/-- The multiplication `μ = A(fold) : A(𝟐) → A(𝟏)` on underlying simplicial sets. -/
abbrev mulMap : lev A 2 ⟶ lev A 1 := PtSSet.toSSet.map A.obj.mul

/-- The projection `A(pᵢ) : A(𝟐) → A(𝟏)` on underlying simplicial sets. -/
abbrev projMap (i : Fin 2) : lev A 2 ⟶ lev A 1 := PtSSet.toSSet.map (A.obj.obj.map (FinPt.proj 2 i))

/-- The ternary Segal bijection `π₀ A(𝟑) ≃ (Fin 3 → π₀ A(𝟏))`. -/
noncomputable def seg₃ : (lev A 3).π₀ ≃ (Fin 3 → (lev A 1).π₀) :=
  (Equiv.ofBijective _ (SSetW.IsWeakEquivalence.bijective_mapπ₀ (A.property 3))).trans
    (piZeroPowEquiv (lev A 1) 3)

/-- The Segal bijection `π₀ A(𝟐) ≃ π₀ A(𝟏) × π₀ A(𝟏)` from specialness. -/
noncomputable def segπ₀ : (lev A 2).π₀ ≃ (lev A 1).π₀ × (lev A 1).π₀ :=
  ((Equiv.ofBijective _ (SSetW.IsWeakEquivalence.bijective_mapπ₀ (A.property 2))).trans
    (piZeroPowEquiv (lev A 1) 2)).trans (finTwoArrowEquiv _)

lemma segπ₀_mk (x : (lev A 2) _⦋0⦌) :
    (segπ₀ A) (SSet.π₀.mk x) =
      (SSet.π₀.mk (A.obj.act (FinPt.proj 2 0) _ x), SSet.π₀.mk (A.obj.act (FinPt.proj 2 1) _ x)) :=
  rfl

lemma segπ₀_apply (c : (lev A 2).π₀) :
    (segπ₀ A) c = (SSet.mapπ₀ (projMap A 0) c, SSet.mapπ₀ (projMap A 1) c) := by
  induction c with | mk x => rfl

lemma seg₃_mk (x : (lev A 3) _⦋0⦌) (i : Fin 3) :
    (seg₃ A) (SSet.π₀.mk x) i = SSet.π₀.mk (A.obj.act (FinPt.proj 3 i) _ x) := rfl

/-- The basepoint vertex of `A(𝟏)`. -/
abbrev basepoint : (lev A 1) _⦋0⦌ := ((A.obj.obj.obj (FinPt.of 1)).obj (op ⦋0⦌)).point

/-- The multiplication on `π₀ A(𝟏)`: `a · b = π₀(fold)(s⁻¹(a, b))`. -/
noncomputable def pMul (a b : (lev A 1).π₀) : (lev A 1).π₀ :=
  SSet.mapπ₀ (mulMap A) ((segπ₀ A).symm (a, b))

lemma pMul_spec {c : (lev A 2).π₀} {a b : (lev A 1).π₀} (h : (segπ₀ A) c = (a, b)) :
    (pMul A) a b = SSet.mapπ₀ (mulMap A) c := by
  rw [pMul, ← h, Equiv.symm_apply_apply]

lemma pMul_mk (x : (lev A 2) _⦋0⦌) :
    (pMul A) (SSet.π₀.mk (A.obj.act (FinPt.proj 2 0) _ x))
        (SSet.π₀.mk (A.obj.act (FinPt.proj 2 1) _ x)) =
      SSet.π₀.mk (A.obj.act (FinPt.fold 2) _ x) :=
  (pMul_spec A) ((segπ₀_mk A) x)

lemma pMul_comm (a b : (lev A 1).π₀) : pMul A a b = pMul A b a := by
  obtain ⟨c, hc⟩ := (segπ₀ A).surjective (a, b)
  induction c with | mk x => ?_
  have hc' := (segπ₀_mk A x).symm.trans hc
  obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
  have e0 := A.obj.segalMap_twist _ x 0
  have e1 := A.obj.segalMap_twist _ x 1
  simp only [segalMap_app] at e0 e1
  have hτ : segπ₀ A (SSet.π₀.mk (A.obj.act twist _ x)) = (b, a) :=
    (segπ₀_mk A _).trans (Prod.ext ((congrArg SSet.π₀.mk e0).trans h2)
      ((congrArg SSet.π₀.mk e1).trans h1))
  have ht : A.obj.act (FinPt.fold 2) _ x = A.obj.act (FinPt.fold 2) _ (A.obj.act twist _ x) :=
    (congrArg (fun f => A.obj.act f _ x) twist_fold).symm.trans (A.obj.act_comp _ _ _ x)
  calc pMul A a b = SSet.mapπ₀ (mulMap A) (SSet.π₀.mk x) := pMul_spec A hc
    _ = SSet.mapπ₀ (mulMap A) (SSet.π₀.mk (A.obj.act twist _ x)) := congrArg SSet.π₀.mk ht
    _ = pMul A b a := (pMul_spec A hτ).symm

lemma pMul_one (a : (lev A 1).π₀) : pMul A a (SSet.π₀.mk (basepoint A)) = a := by
  induction a with | mk y => ?_
  obtain ⟨h0, h1⟩ := segal_unit A.obj _ y
  simp only [segalMap_app] at h0 h1
  have hs : segπ₀ A (SSet.π₀.mk (A.obj.act unitIncl _ y)) =
      (SSet.π₀.mk y, SSet.π₀.mk (basepoint A)) :=
    (segπ₀_mk A _).trans (Prod.ext (congrArg SSet.π₀.mk h0) (congrArg SSet.π₀.mk h1))
  have hu : A.obj.act (FinPt.fold 2) _ (A.obj.act unitIncl _ y) = y :=
    (A.obj.act_comp _ _ _ y).symm.trans
      ((congrArg (fun f => A.obj.act f _ y) unitIncl_fold).trans (A.obj.act_id _ y))
  exact (pMul_spec A hs).trans (congrArg SSet.π₀.mk hu)

lemma pMul_assoc (a b c : (lev A 1).π₀) :
    pMul A (pMul A a b) c = pMul A a (pMul A b c) := by
  obtain ⟨z, hz⟩ := (seg₃ A).surjective ![a, b, c]
  induction z with | mk x => ?_
  have h0 : SSet.π₀.mk (A.obj.act (FinPt.proj 3 0) _ x) = a := (seg₃_mk A x 0).symm.trans
    (congrFun hz 0)
  have h1 : SSet.π₀.mk (A.obj.act (FinPt.proj 3 1) _ x) = b := (seg₃_mk A x 1).symm.trans
    (congrFun hz 1)
  have h2 : SSet.π₀.mk (A.obj.act (FinPt.proj 3 2) _ x) = c := (seg₃_mk A x 2).symm.trans
    (congrFun hz 2)
  obtain ⟨l0, l1, lf⟩ := segal_assoc_left A.obj _ x
  obtain ⟨r0, r1, rf⟩ := segal_assoc_right A.obj _ x
  have lf0 := lf 0
  have lf1 := lf 1
  have rf0 := rf 0
  have rf1 := rf 1
  simp only [segalMap_app] at l0 l1 r0 r1 lf0 lf1 rf0 rf1
  -- the inner products
  have hab : pMul A a b =
      SSet.π₀.mk (A.obj.act (FinPt.fold 2) _ (A.obj.act firstTwo _ x)) :=
    pMul_spec A ((segπ₀_mk A _).trans (Prod.ext ((congrArg SSet.π₀.mk lf0).trans h0)
      ((congrArg SSet.π₀.mk lf1).trans h1)))
  have hbc : pMul A b c =
      SSet.π₀.mk (A.obj.act (FinPt.fold 2) _ (A.obj.act lastTwo _ x)) :=
    pMul_spec A ((segπ₀_mk A _).trans (Prod.ext ((congrArg SSet.π₀.mk rf0).trans h1)
      ((congrArg SSet.π₀.mk rf1).trans h2)))
  -- the outer products
  have hL : pMul A (pMul A a b) c = SSet.π₀.mk (A.obj.act (FinPt.fold 3) _ x) := by
    refine (pMul_spec A ((segπ₀_mk A _).trans (Prod.ext ((congrArg SSet.π₀.mk l0).trans
      hab.symm) ((congrArg SSet.π₀.mk l1).trans h2)))).trans (congrArg SSet.π₀.mk ?_)
    exact (A.obj.act_comp _ _ _ x).symm.trans
      (congrArg (fun f => A.obj.act f _ x) assocLeft_fold)
  have hR : pMul A a (pMul A b c) = SSet.π₀.mk (A.obj.act (FinPt.fold 3) _ x) := by
    refine (pMul_spec A ((segπ₀_mk A _).trans (Prod.ext ((congrArg SSet.π₀.mk r0).trans h0)
      ((congrArg SSet.π₀.mk r1).trans hbc.symm)))).trans (congrArg SSet.π₀.mk ?_)
    exact (A.obj.act_comp _ _ _ x).symm.trans
      (congrArg (fun f => A.obj.act f _ x) assocRight_fold)
  rw [hL, hR]

/-- The commutative monoid structure on the simplicial components `π₀ A(𝟏)`. -/
noncomputable instance commMonoidπ₀ : CommMonoid (lev A 1).π₀ where
  mul := (pMul A)
  one := SSet.π₀.mk (basepoint A)
  mul_assoc := (pMul_assoc A)
  mul_one := (pMul_one A)
  one_mul a := (pMul_comm A _ _).trans (pMul_one A a)
  mul_comm := (pMul_comm A)

lemma π₀_mul_def (a b : (lev A 1).π₀) : a * b = (pMul A) a b := rfl

lemma π₀_one_def : (1 : (lev A 1).π₀) = SSet.π₀.mk (basepoint A) := rfl

/-- The component monoid `π₀|A(𝟏)|` of the underlying space. -/
abbrev PiZero : Type u := ZerothHomotopy (underlying A)

/-- `π₀|A(𝟏)| ≃ π₀ A(𝟏)`. -/
noncomputable abbrev piZeroEquiv : (PiZero A) ≃ (lev A 1).π₀ := piZeroRealizationEquiv (lev A 1)

/-- **The commutative monoid `π₀|A(𝟏)|`**, multiplication induced by the fold `𝟐 → 𝟏`. -/
noncomputable instance commMonoid : CommMonoid (PiZero A) := (piZeroEquiv A).commMonoid

lemma piZeroEquiv_mul (a b : (PiZero A)) :
    (piZeroEquiv A) (a * b) = (piZeroEquiv A) a * (piZeroEquiv A) b := by
  change (piZeroEquiv A) ((piZeroEquiv A).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The unit of `π₀|A(𝟏)|` is the component of the basepoint. -/
lemma one_eq : (1 : (PiZero A)) = ZerothHomotopy.mk (RealizationPiZero.vertex (basepoint A)) := rfl

/-- `mul_spec` on simplicial components. -/
theorem π₀_mul_spec {c : (lev A 2).π₀} {a b : (lev A 1).π₀} (h : (segπ₀ A) c = (a, b)) :
    a * b = SSet.mapπ₀ (mulMap A) c := (pMul_spec A) h

/-! ### Grouplike objects -/

/-- `A` is grouplike when the commutative monoid `π₀|A(𝟏)|` is a group. -/
def IsGrouplike : Prop := ∀ a : (PiZero A), IsUnit a

lemma isGrouplike_iff : (IsGrouplike A) ↔ ∀ a : (PiZero A), ∃ b, a * b = 1 :=
  forall_congr' fun _ => isUnit_iff_exists_inv

end Monoid

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
