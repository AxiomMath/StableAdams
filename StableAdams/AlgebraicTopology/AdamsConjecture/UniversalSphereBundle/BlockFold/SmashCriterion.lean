module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.SmashComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.RealizedFiber
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A generic smash criterion for weak equivalences of strict quotient fibres

**`weq_real_of_smash`**: let `Q : QF_{I,A} ⟶ QF_{J,A'}` be a map of strict quotient fibres induced
by a continuous fibre map `F` (`pushout.inl ≫ Q = Sing F ≫ pushout.inl`,
`pushout.inr ≫ Q = pushout.inr`). If, after the actual fibre smash, `F` becomes a homeomorphism `G`
of the one-point compactified positive coordinate products with `G ∞ = ∞`, then `|Q|` is a cubical
weak equivalence (both blocks with a positive-rank index).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
  StableAdams.ArithmeticFractureSquare.ReducedLocalization OnePoint

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Generic

variable {n m : ℕ} {I : Fin n → ℕ} {J : Fin m → ℕ} {A : Finset (Fin n)} {A' : Finset (Fin m)}

set_option maxHeartbeats 1000000 in
/-- **The generic smash criterion.** -/
theorem weq_real_of_smash [Nonempty (PosIdx I A)] [Nonempty (PosIdx J A')]
    (F : C(FibX n I A, FibX m J A')) (G : SmashY I A ≃ₜ SmashY J A') (hG : G ∞ = ∞)
    (hF : ∀ x, fibreSmash J A' (F x) = G (fibreSmash I A x)) (Q : quotFibre I A ⟶ quotFibre J A')
    (hl : pushout.inl (fibreW I A).ι (toPt0 I A) ≫ Q =
      TopCat.toSSet.map (TopCat.ofHom F) ≫ pushout.inl (fibreW J A').ι (toPt0 J A'))
    (hr : pushout.inr (fibreW I A).ι (toPt0 I A) ≫ Q = pushout.inr (fibreW J A').ι (toPt0 J A')) :
    IsCubicalWeakEquivalence (SSet.toTop.map Q).hom := by
  have hs : Q ≫ qfSmash J A' = qfSmash I A ≫ TopCat.toSSet.map (TopCat.ofHom (G : C(_, _))) := by
    refine pushout.hom_ext ?_ ?_
    · rw [reassoc_of% hl, inl_qfSmash, reassoc_of% (inl_qfSmash I A), ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact ConcreteCategory.hom_ext _ _ fun x => hF x
    · rw [reassoc_of% hr, inr_qfSmash, reassoc_of% (inr_qfSmash I A), SSet.const_comp]
      congr 1
      change (TopCat.toSSetObj₀Equiv (X := TopCat.of (SmashY J A'))).symm ∞ =
        (TopCat.toSSetObj₀Equiv (X := TopCat.of (SmashY J A'))).symm (G ∞)
      rw [hG]
  let ψ : CS (Fin (smashN I A)) ≃ₜ CS (Fin (smashN J A')) :=
    ((smashSphereHomeo fun t : PosIdx I A => I t.1).symm.trans G).trans
      (smashSphereHomeo fun t : PosIdx J A' => J t.1)
  have hsph : Q ≫ qfSphere J A' = qfSphere I A ≫
      TopCat.toSSet.map (TopCat.ofHom (ψ : C(CS (Fin (smashN I A)), CS (Fin (smashN J A'))))) := by
    unfold qfSphere
    rw [← Category.assoc, hs, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
    exact ConcreteCategory.hom_ext _ _ fun y => by
      change smashSphereHomeo _ (G y) = smashSphereHomeo _ (G ((smashSphereHomeo _).symm (smashSphereHomeo _ y)))
      rw [Homeomorph.symm_apply_apply]
  have hreal : (qfToSphere J A').comp (SSet.toTop.map Q).hom =
      (ψ : C(CS (Fin (smashN I A)), CS (Fin (smashN J A')))).comp (qfToSphere I A) := by
    refine ContinuousMap.ext fun z => ?_
    change (sSetTopAdj.counit.app (TopCat.of (CS (Fin (smashN J A'))))).hom
        (SSet.toTop.map (qfSphere J A') (SSet.toTop.map Q z)) =
      ψ ((sSetTopAdj.counit.app (TopCat.of (CS (Fin (smashN I A))))).hom (SSet.toTop.map (qfSphere I A) z))
    rw [StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply', hsph,
      ← StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply']
    have hn := sSetTopAdj.counit.naturality
      (TopCat.ofHom (ψ : C(CS (Fin (smashN I A)), CS (Fin (smashN J A')))))
    exact ConcreteCategory.congr_hom hn (SSet.toTop.map (qfSphere I A) z)
  refine (isCubicalWeakEquivalence_qfToSphere J A').of_comp ?_
  rw [hreal]
  exact (isCubicalWeakEquivalence_homeomorph ψ).comp (isCubicalWeakEquivalence_qfToSphere I A)

end Generic

variable (I : Fin 3 → ℕ) (h0 : 0 < I 0) (h1 : 0 < I 1) (h2 : 0 < I 2)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
