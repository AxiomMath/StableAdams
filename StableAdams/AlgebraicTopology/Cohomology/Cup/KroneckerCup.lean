module

public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.Algebra.Homology.Monoidal.Cup
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.ChainComplex
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

theorem homologyCross_kronecker_cup
    (A B : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    {M N P : ModuleCat.{0} ℚ} (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n)
    (a : (A.linearYonedaObj ℚ M).homology p)
    (b : (B.linearYonedaObj ℚ N).homology q) :
    homologyCross A B p q n h ≫
        kronecker ℚ (HomologicalComplex.tensorObj A B) P n (cup ℚ (𝟙 (HomologicalComplex.tensorObj A B)) μ p q n h a b) =
      (kronecker ℚ A M p a ⊗ₘ kronecker ℚ B N q b) ≫ μ := by
  obtain ⟨α, rfl⟩ := moduleCat_homologyπ_surjective _ p a
  obtain ⟨β, rfl⟩ := moduleCat_homologyπ_surjective _ q b
  apply homology_tensor_homology_hom_ext A B p q
  rw [cup_homologyπ, homologyπ_tensorHom_homologyCross_assoc,
    kronecker_homologyπ, iCycles_cupCycles]
  erw [cupCochain_apply]
  simp only [id_f, Category.id_comp]
  rw [cyclesCross_iCycles_assoc]
  erw [ιTensorObj_tensorCochain]
  erw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    kronecker_homologyπ, kronecker_homologyπ]

end StableAdams.OddSphereHomotopyType.Rational
