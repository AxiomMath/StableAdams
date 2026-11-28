module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.EtaleRowGaloisAction
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Galois equivariance of `z` and `τ̃` on the étale rows

* `conj_homFC`, `preHomC_preAct`, **`zRigHom_gal`**: the map of étale Γ-spaces with rigid sections
  induced by a functor of systems commuting with the Galois structures is equivariant for the
  conjugation actions (summandwise `conj_gen`, `gDN_homFC`);
* **`rigZ_gal`**, **`rigTau_gal`**: the actual `z : (E, N) → (S, N)` and `τ̃ : (E, N) → (D, GL)`
  (`bcZ_comm`, `bcTau_comm`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (p : ℕ) [Fact p.Prime] (ρ : Gal ℂ)

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p
local notation "Kt" => etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)

/-! ### Equivariance of the maps induced by functors of systems -/

section sys

variable {P Q : GradedPermCat (Over specC)} (hP : GoodFactors P) (hQ : GoodFactors Q) (F : GradedPermCat.Hom P Q)
  {β : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P} {β' : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) Q Q}

/-- The Galois symmetries of the full nerves commute with the induced map (`diagBC_hom`). -/
theorem gDN_homFC (hc : (β ρ).CommHom (β' ρ) F F) {n : ℕ} (J : Fin n → ℕ) :
    toDom.map (homFC hP hQ F J) ≫ gDN β' ρ J Finset.univ (lft_hD Q hQ J) =
      gDN β ρ J Finset.univ (lft_hD P hP J) ≫ toDom.map (homFC hP hQ F J) :=
  InducedCategory.hom_ext (NatTrans.ext (funext fun s => by
    have h := congrArg Over.Hom.left (diagBC_hom (β ρ) J Finset.univ hc s)
    simp only [Over.comp_left, Over.map_map_left] at h
    exact h))

omit [Fact p.Prime] in
/-- Conjugation commutes with `Ét_p` of a map intertwining two symmetries of the domain (generic). -/
theorem conj_gen {X Y : LFTSimp} (f : X ⟶ Y) (gX : toDom.obj X ⟶ toDom.obj X) (gY : toDom.obj Y ⟶ toDom.obj Y)
    (hf : toDom.map f ≫ gY = gX ≫ toDom.map f) :
    (ihom (EtGamma.Kt ℂ Cp)).map (etM ℂ Cp (toDom.map f)) ≫
        ((MonoidalClosed.pre (StableAdams.EtaleHomotopyType.specH ℂ Cp ρ⁻¹)).app _ ≫
          (ihom (EtGamma.Kt ℂ Cp)).map (etM ℂ Cp gY)) =
      ((MonoidalClosed.pre (StableAdams.EtaleHomotopyType.specH ℂ Cp ρ⁻¹)).app _ ≫
          (ihom (EtGamma.Kt ℂ Cp)).map (etM ℂ Cp gX)) ≫
        (ihom (EtGamma.Kt ℂ Cp)).map (etM ℂ Cp (toDom.map f)) := by
  rw [← Category.assoc, (MonoidalClosed.pre (StableAdams.EtaleHomotopyType.specH ℂ Cp ρ⁻¹)).naturality]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, etM, StableAdams.EtaleHomotopyType.etMap_comp]
  congr 3
  exact congrArg InducedCategory.Hom.hom hf

omit [Fact p.Prime] in
/-- **Conjugation commutes with `Ét_p` of the induced map of full nerves**, in the form of the target Galois
action. -/
theorem conj_homFC (hc : (β ρ).CommHom (β' ρ) F F) {n : ℕ} (J : Fin n → ℕ) :
    (toDom ⋙ etE0 ℂ Cp).map (homFC hP hQ F J) ≫ (tgtGal β' ℂ Cp).c ρ J Finset.univ (lft_hD Q hQ J) =
      (tgtGal β ℂ Cp).c ρ J Finset.univ (lft_hD P hP J) ≫ (toDom ⋙ etE0 ℂ Cp).map (homFC hP hQ F J) :=
  conj_gen p ρ (homFC hP hQ F J) (gDN β ρ J Finset.univ (lft_hD P hP J)) (gDN β' ρ J Finset.univ (lft_hD Q hQ J))
    (gDN_homFC ρ hP hQ F hc J)

/-- The induced map of unbased Γ-diagrams intertwines any two actions which `E` of the full-nerve maps
intertwines (generic in `E`). -/
theorem preHomC_preAct_gen {E : LFTSimp ⥤ SSet.{1}} (A : GalAct β E) (A' : GalAct β' E)
    (h : ∀ {n : ℕ} (J : Fin n → ℕ), E.map (homFC hP hQ F J) ≫ A'.c ρ J Finset.univ (lft_hD Q hQ J) =
      A.c ρ J Finset.univ (lft_hD P hP J) ≫ E.map (homFC hP hQ F J)) :
    preHomC hP hQ F E ≫ Nerve.preAct (lft_hD Q hQ) (lft_hR Q hQ) A' ρ =
      Nerve.preAct (lft_hD P hP) (lft_hR P hP) A ρ ≫ preHomC hP hQ F E := by
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => ?_))
  obtain ⟨a, x⟩ := q
  exact congrArg (Sigma.mk a) (ConcreteCategory.congr_hom (NatTrans.congr_app (h (vecI a)) k) x)

omit [Fact p.Prime] in
/-- **The induced map of unbased Γ-diagrams intertwines the conjugation actions.** -/
theorem preHomC_preAct (hc : (β ρ).CommHom (β' ρ) F F) :
    preHomC hP hQ F (toDom ⋙ etE0 ℂ Cp) ≫ Nerve.preAct (lft_hD Q hQ) (lft_hR Q hQ) (tgtGal β' ℂ Cp) ρ =
      Nerve.preAct (lft_hD P hP) (lft_hR P hP) (tgtGal β ℂ Cp) ρ ≫ preHomC hP hQ F (toDom ⋙ etE0 ℂ Cp) :=
  preHomC_preAct_gen ρ hP hQ F (tgtGal β ℂ Cp) (tgtGal β' ℂ Cp) fun J => conj_homFC p ρ hP hQ F hc J

variable (hpP : P.BasepointFixed) (hpQ : Q.BasepointFixed) (hcsP : ConstSymm P) (hcsQ : ConstSymm Q)

omit [Fact p.Prime] in
/-- **The induced map of Γ-spaces with rigid sections is Galois-equivariant.** -/
theorem zRigHom_gal (hc : (β ρ).CommHom (β' ρ) F F) (e e' : Vtx (etF Cp ⋙ ihom Kt)) :
    zRigHom hP hQ F hpP hpQ (etF Cp ⋙ ihom Kt) e hcsP hcsQ e' ≫
        Nerve.normRigSAct (lft_hD Q hQ) (lft_hR Q hQ) e' hpQ hcsQ (tgtGal β' ℂ Cp) ρ =
      Nerve.normRigSAct (lft_hD P hP) (lft_hR P hP) e hpP hcsP (tgtGal β ℂ Cp) ρ ≫
        zRigHom hP hQ F hpP hpQ (etF Cp ⋙ ihom Kt) e hcsP hcsQ e' :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
    ((EtGamma.normMap_comp _ _ _ _ _).symm.trans ((congrArg (EtGamma.normMap _ _) (preHomC_preAct p ρ hP hQ F hc)).trans
      (EtGamma.normMap_comp _ _ _ _ _)))))

end sys

omit [Fact p.Prime] in
/-- **`z` is Galois-equivariant** on the étale Γ-spaces with rigid sections. -/
theorem rigZ_gal (e e' : Vtx (etF Cp ⋙ ihom Kt)) :
    rigZ (etF Cp ⋙ ihom Kt) e e' ≫ galEtS p ρ e' = galEtEN p ρ e ≫ rigZ (etF Cp ⋙ ihom Kt) e e' :=
  zRigHom_gal p ρ goodFactors_EN goodFactors_SN (sphereZHom specC) (basepointFixed_EN specC)
    (basepointFixed_SN specC) (constSymm_EN specC) (constSymm_SN specC) (bcZ_comm (galSpec ρ)) e e'

omit [Fact p.Prime] in
/-- **`τ̃` is Galois-equivariant** on the étale Γ-spaces with rigid sections. -/
theorem rigTau_gal (e e' : Vtx (etF Cp ⋙ ihom Kt)) :
    rigTau (etF Cp ⋙ ihom Kt) e e' ≫ galEtGL p ρ e' = galEtEN p ρ e ≫ rigTau (etF Cp ⋙ ihom Kt) e e' :=
  zRigHom_gal p ρ goodFactors_EN goodFactors_DGL (sphereTauHom (B := specC)) (basepointFixed_EN specC)
    (basepointFixed_DGL specC) (constSymm_EN specC) (constSymm_DGL specC) (bcTau_comm (galSpec ρ)) e e'

end StableAdams.ArithmeticFractureSquare.PointNerve
