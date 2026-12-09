/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Basic
public import StableAdams.Topology.Sheaves.ConstantSheaf.ComplexPointsComparisonPullback
public import StableAdams.Topology.Sheaves.ExtensionByZero.FiniteDirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ConnectingClass
public import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-one killing through étale-local lifting of degree-zero classes

For a short exact `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of sheaves on `ℂ^m`, a degree-one class of `X₁` whose image in `X₂`
dies is the connecting image of a degree-zero class of `X₃`. Degree-zero classes do not die in general, but the
connecting image of a class that lifts to `X₂` vanishes.

* `EtH0Lift ρ`: for every étale tower `ℂ[x] → R' → R''`, every degree-zero class on `AffPt R''` with coefficients in
  the pullback of `X₃` lifts along `ρ : X₂ ⟶ X₃`, after a further étale `R'' → R'''` with a prime over any given
  prime;
* **`etKill_one_of_lift`**: `EtKill X₂ 1` and `EtH0Lift S.g` give `EtKill X₁ 1`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry TensorProduct StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.SheafCech StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
 StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ}

/-- **Étale-local lifting of degree-zero classes along `ρ`.** -/
def EtH0Lift {A₂ A₃ : OSh (TopCat.of (Fin m → ℂ))} (ρ : A₂ ⟶ A₃) : Prop :=
  ∀ (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'],
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (R'' : Type) [CommRing R''] [Algebra R' R''] [Algebra.Etale R' R''],
    letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
    haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (b : Ext.{0} (topFree (TopCat.of (AffPt R'')))
        ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R' R''))).obj ((oPull (etPt (m := m) (R' := R'))).obj A₃)) 0)
      (𝔮 : Ideal R'') [𝔮.IsPrime],
      ∃ (R''' : Type) (_ : CommRing R''') (_ : Algebra R'' R''') (_ : Algebra.Etale R'' R''') (Q : Ideal R''')
        (_ : Q.IsPrime), Q.comap (algebraMap R'' R''') = 𝔮 ∧
        (letI : Algebra ℂ R''' := ((algebraMap R'' R''').comp (algebraMap ℂ R'')).toAlgebra
        haveI : IsScalarTower ℂ R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        ∃ a : Ext.{0} (topFree (TopCat.of (AffPt R''')))
            ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R'' R'''))).obj ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R' R''))).obj
              ((oPull (etPt (m := m) (R' := R'))).obj A₂))) 0,
          a.comp (Ext.mk₀ ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R'' R'''))).map
            ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R' R''))).map ((oPull (etPt (m := m) (R' := R'))).map ρ))))
            (add_zero 0) = pullTop (ptHom (IsScalarTower.toAlgHom ℂ R'' R''')) b)

/-- The chase behind `etKill_one_of_lift`, over arbitrary spaces. -/
private lemma pullTop_eq_zero_of_lift {X Y Y' : TopCat.{0}} (f : Y ⟶ X) {S : ShortComplex (OSh X)}
    (hS : S.ShortExact) (z : Ext.{0} (topFree Y) ((oPull f).obj S.X₁) 1) (g : Y' ⟶ Y)
    (hk : pullTop g (z.comp (Ext.mk₀ ((oPull f).map S.f)) (add_zero _)) = 0) :
    ∃ b : Ext.{0} (topFree Y') ((oPull g).obj ((oPull f).obj S.X₃)) 0, ∀ {Y'' : TopCat.{0}} (h : Y'' ⟶ Y')
      (a : Ext.{0} (topFree Y'') ((oPull h).obj ((oPull g).obj ((oPull f).obj S.X₂))) 0),
      a.comp (Ext.mk₀ ((oPull h).map ((oPull g).map ((oPull f).map S.g)))) (add_zero 0) = pullTop h b →
      pullTop (h ≫ g) z = 0 := by
  have hT : (S.map (oPull f)).ShortExact := hS.map_of_exact _
  obtain ⟨b, hb⟩ := pullTop_remainder hT z g hk
  refine ⟨b, fun {Y''} h a ha => ?_⟩
  rw [← pullTop_comp_eq_zero_iff, ← hb, pullTop_comp_extClass _ (hT.map_of_exact (oPull g)), ← ha,
    Ext.comp_assoc_of_second_deg_zero]
  rw [show (Ext.mk₀ ((oPull h).map ((oPull g).map ((oPull f).map S.g)))).comp
        ((hT.map_of_exact (oPull g)).map_of_exact (oPull h)).extClass (zero_add 1) = 0 from
      ((hT.map_of_exact (oPull g)).map_of_exact (oPull h)).comp_extClass, Ext.comp_zero]

/-- `etKill_one_of_lift` over arbitrary spaces indexed by the étale neighbourhoods. -/
private lemma exists_pullTop_eq_zero_of_lift {X Y : TopCat.{0}} (f : Y ⟶ X) {S : ShortComplex (OSh X)}
    (hS : S.ShortExact) (z : Ext.{0} (topFree Y) ((oPull f).obj S.X₁) 1) {R : Type} [CommRing R] {𝔮 : Ideal R}
    {U : ∀ (R' : Type) [CommRing R'] [Algebra R R'], TopCat.{0}}
    {g : ∀ (R' : Type) [CommRing R'] [Algebra R R'], U R' ⟶ Y}
    {V : ∀ (R' : Type) [CommRing R'] [Algebra R R'] (R'' : Type) [CommRing R''] [Algebra R' R''], TopCat.{0}}
    {h : ∀ (R' : Type) [CommRing R'] [Algebra R R'] (R'' : Type) [CommRing R''] [Algebra R' R''], V R' R'' ⟶ U R'}
    {W : ∀ (R' : Type) [CommRing R'] [Algebra R R'], TopCat.{0}}
    {k : ∀ (R' : Type) [CommRing R'] [Algebra R R'], W R' ⟶ Y}
    (h2 : ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R')
      (_ : Q.IsPrime), Q.comap (algebraMap R R') = 𝔮 ∧
      pullTop (g R') (z.comp (Ext.mk₀ ((oPull f).map S.f)) (add_zero _)) = 0)
    (hl : ∀ (R' : Type) [CommRing R'] [Algebra R R'] [Algebra.Etale R R']
      (b : Ext.{0} (topFree (U R')) ((oPull (g R')).obj ((oPull f).obj S.X₃)) 0) (Q : Ideal R') [Q.IsPrime],
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q' : Ideal R'')
        (_ : Q'.IsPrime), Q'.comap (algebraMap R' R'') = Q ∧
        ∃ a : Ext.{0} (topFree (V R' R'')) ((oPull (h R' R'')).obj ((oPull (g R')).obj ((oPull f).obj S.X₂))) 0,
          a.comp (Ext.mk₀ ((oPull (h R' R'')).map ((oPull (g R')).map ((oPull f).map S.g)))) (add_zero 0) =
            pullTop (h R' R'') b)
    (hk : ∀ (R' : Type) [CommRing R'] [Algebra R R'] (R'' : Type) [CommRing R''] [Algebra R' R''],
      pullTop (h R' R'' ≫ g R') z = 0 →
        pullTop (@k R'' _ ((algebraMap R' R'').comp (algebraMap R R')).toAlgebra) z = 0) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R')
      (_ : Q.IsPrime), Q.comap (algebraMap R R') = 𝔮 ∧ pullTop (k R') z = 0 := by
  obtain ⟨R', _, _, _, Q, _, hQc, hk1⟩ := h2
  obtain ⟨b, hb⟩ := pullTop_eq_zero_of_lift f hS z (g R') hk1
  obtain ⟨R'', _, _, _, Q', hQ', hQ'c, a, ha⟩ := hl R' b Q
  let _ : Algebra R R'' := ((algebraMap R' R'').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R R'' := Algebra.Etale.comp R R' R''
  refine ⟨R'', inferInstance, inferInstance, inferInstance, Q', hQ', ?_, hk R' R'' (hb _ a ha)⟩
  change Q'.comap ((algebraMap R' R'').comp (algebraMap R R')) = 𝔮
  rw [← Ideal.comap_comap, hQ'c, hQc]

/-- Vanishing of a pulled-back class only depends on the map. -/
private lemma pullTop_eq_zero_of_eq {Y Y' : TopCat.{0}} {G : OSh Y} {n : ℕ} (x : Ext.{0} (topFree Y) G n)
    {g g' : Y' ⟶ Y} (e : g' = g) (hx : pullTop g x = 0) : pullTop g' x = 0 := by
  subst e
  exact hx

/-- **Degree-one killing from degree-one killing of the middle term and degree-zero lifting.** -/
theorem etKill_one_of_lift {S : ShortComplex (OSh (TopCat.of (Fin m → ℂ)))} (hS : S.ShortExact)
    (h2 : EtKill S.X₂ 1) (hl : EtH0Lift S.g) : EtKill S.X₁ 1 := by
  intro R' _ _ _ z 𝔮 _
  refine exists_pullTop_eq_zero_of_lift _ hS z (h2 R' (z.comp (Ext.mk₀ ((oPull _).map S.f)) (add_zero _)) 𝔮)
    (fun R'' _ _ _ b Q _ => hl R' R'' b Q) fun R'' _ _ R''' _ _ h0 => ?_
  exact pullTop_eq_zero_of_eq z (by ext χ; rfl) h0

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
