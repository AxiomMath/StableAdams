/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.BoundedDimension
public import StableAdams.Topology.Sheaves.Leray.TwoRowVanishing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.CoverVanishing

@[expose] public section

/-!
# The trivialization on a cover given by a frame lift

* **`liftPullIso`**: let `F` be a sheaf on `ℂ^m` with its isomorphism frames over `{δ ≠ 0}`, and let
  `g : W ⟶ Spec ℂ[x]_δ`. A lift `v : Pt(W) ⟶ Tot` of `Pt(g) ≫ ptAwayHom` to the total space of the
  frames gives an isomorphism from the pullback of `F|_{δ ≠ 0}` along `Pt(g) ≫ ptAwayHom` to the
  constant sheaf `G` on `Pt(W)` (`liftIsoConst`);
* `ringKrullDim_le_of_quasiFinite`: `dim S ≤ dim R` for quasi-finite (for instance étale) `R → S`,
  from the incomparability of primes in quasi-finite fibres (Mathlib
  `Algebra.QuasiFinite.eq_of_le_of_under_eq`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Quasi-finite algebras do not raise Krull dimension.** -/
theorem ringKrullDim_le_of_quasiFinite {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.QuasiFinite R S] : ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro P Q hPQ
  refine lt_of_le_of_ne (fun x hx => hPQ.le hx) fun h => hPQ.ne ?_
  apply PrimeSpectrum.ext
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) P.asIdeal Q.asIdeal hPQ.le
    (congrArg PrimeSpectrum.asIdeal h)

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) (k : Type) [Field k] (Fo : OSh (TopCat.of (complOpen δ)))
  (G : Type) [AddCommGroup G] (W : Over SpecC) (g : W ⟶ specOver (Localization.Away δ))
  (Ψ : (oPull (ptFunctor.map g)).obj ((oPull (ptAwayHom δ)).obj Fo) ≅
    (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))

variable (r : ℕ) (eG : G ≃+ (Fin r → k))

variable [IsAffine W.left] [Algebra.FiniteType ℂ (ZAlg W)]
  (θ : (oPull (ptAffTopIso W).inv).obj ((constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W))
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)) ≅ (constantSheaf (Opens.grothendieckTopology
        (TopCat.of (AffPt (ZAlg W)))) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))

variable {p : ℕ} [Fact p.Prime] [LocallyOfFiniteType W.hom]

section lift

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (Fin m → ℂ)))
  (Bs : Set (Opens (TopCat.of (Fin m → ℂ))))
  (hBs : ∀ U ∈ Bs, U ≤ complOpen δ ∧ (U : Set (Fin m → ℂ)).Nonempty)
  (hbasis : ∀ y ∈ complOpen δ, ∀ W : Opens (TopCat.of (Fin m → ℂ)), y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (S : Opens (TopCat.of (Fin m → ℂ)) → Type) [∀ U, AddCommGroup (S U)] (φ : ∀ U, S U → F.1.obj (op U))
  (res : ∀ {U U' : Opens (TopCat.of (Fin m → ℂ))}, U' ≤ U → S U → S U')
  (hnat : ∀ (U U' : Opens (TopCat.of (Fin m → ℂ))) (h : U' ≤ U) (s : S U),
    φ U' (res h s) = F.1.map (homOfLE h).op (φ U s))
  (hbij : ∀ U ∈ Bs, ∀ (y : Fin m → ℂ) (hy : y ∈ U), Function.Bijective (fun s => F.presheaf.germ U y hy (φ U s)))
  (hadd : ∀ U (a b : S U), φ U (a + b) = φ U a + φ U b)
  (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [DiscreteTopology G]
  (W : Over SpecC) (g : W ⟶ specOver (Localization.Away δ))
  (v : ptFunctor.obj W ⟶ TopCat.of (isoFrames F (complOpen δ) Bs hBs hbasis S φ res hnat hbij hadd G).Tot)

/-- **The trivialization of `Pt(g)^* (ptAwayHom^* F|_{δ ≠ 0})` given by a frame lift `v` of `Pt(g)`.** -/
def liftPullIso (hv : ptFunctor.map g ≫ ptAwayHom δ =
      v ≫ isoCov F (complOpen δ) Bs hBs hbasis S φ res hnat hbij hadd G) :
    (oPull (ptFunctor.map g)).obj ((oPull (ptAwayHom δ)).obj (traceTgt F (complOpen δ))) ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G) :=
  ((pullCompIso (ptFunctor.map g) (ptAwayHom δ)).app (traceTgt F (complOpen δ))).symm ≪≫
    eqToIso (congrArg (fun ψ => (oPull ψ).obj (traceTgt F (complOpen δ))) hv) ≪≫
    liftIsoConst F (complOpen δ) Bs hBs hbasis S φ res hnat hbij hadd G v

end lift

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
