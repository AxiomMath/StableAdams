module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LevelZeroLaxMonoidal
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# `F₀ ⊣ ev₀` and the comparison `F₀A ∧_𝕊 F₀B ≅ F₀(A ∧ B)` on generators

Model: the Tau Ceti
`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere` (universe zero).

`F₀ = freeSpectrum 0 = 𝕊 ⊙ A[0]` with `A[0] = seqFree 0 A` (concentrated in degree zero) and
`ev₀ = Mod.forget ⋙ evSeq 0` (definitionally `evSpectrum 0`, lax braided by `F0Lax`).  The
isomorphism `Φ A B = freeSmashIso 0 A B : F₀A ∧_𝕊 F₀B ≅ F₀(A ∧ B)` is identified
on the degree-zero generators: under `F₀ ⊣ ev₀` its inverse corresponds to
`(u_A ∧ u_B) ≫ μ_{ev₀}`, i.e. the generator `[a, b]` of `F₀(A ∧ B)` is sent to the class of
`[a] ∧ [b]` (`adj0_homEquiv_Φ_inv`).

Kernel note: statements are phrased with the native objects `freeModule 𝕊 (seqFree 0 A)`
where the kernel would otherwise unfold Day tensor objects.
-/

open CategoryTheory MonoidalCategory Limits BraidedCategory

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- Level-zero evaluation, as the composite `Mod.forget ⋙ evSeq 0` (definitionally
`evSpectrum 0`). -/
noncomputable abbrev ev0 : SymmetricSpectrum ⥤ PointedSSet.{0} :=
  Mod.forget (D := SymmetricSequence.{0}) 𝕊 ⋙ evSeq 0

lemma ev0_eq : ev0 = evSpectrum 0 := rfl

/-- `F₀ ⊣ ev₀`. -/
noncomputable def adj0 : freeSpectrum 0 ⊣ ev0 := freeSpectrumAdj 0

lemma ev0_μ (E D : SymmetricSpectrum) :
    Functor.LaxMonoidal.μ ev0 E D =
      (DayFunctor.η E.X D.X).app (𝔪 0, 𝔪 0) ≫ (relπ 𝕊 E D).natTrans.app (𝔪 0) := rfl

lemma ev0_ε :
    Functor.LaxMonoidal.ε ev0 = DayFunctor.ν FiniteBijection PointedSSet.{0} ≫
      (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝕊).natTrans.app (𝔪 0) := rfl

lemma seqFreeAdj_unit_app (n : ℕ) (K : PointedSSet.{0}) :
    (seqFreeAdj n).unit.app K = Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _) := by
  simp [seqFreeAdj, evSeq]
  rfl

/-- The free-module unit `Y ⟶ 𝕊 ⊙ Y`. -/
noncomputable def gU (Y : SymmetricSequence.{0}) : Y ⟶ 𝕊 ⊗ Y :=
  (λ_ Y).inv ≫ (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝕊) ▷ Y

lemma gU_def (Y : SymmetricSequence.{0}) :
    gU Y = (λ_ Y).inv ≫ (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝕊) ▷ Y := rfl

lemma adj0_unit_app (K : PointedSSet.{0}) :
    adj0.unit.app K = Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => K) (𝟙 _) ≫
      (gU ((seqFree 0).obj K)).natTrans.app (𝔪 0) :=
  freeSpectrumAdj_unit_app 0 K

lemma adj0_homEquiv (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (f : (freeSpectrum 0).obj K ⟶ E) :
    adj0.homEquiv K E f = adj0.unit.app K ≫ f.hom.natTrans.app (𝔪 0) :=
  freeSpectrumAdj_homEquiv 0 K E f

lemma gU_naturality {Y Y' : SymmetricSequence.{0}} (f : Y ⟶ Y') :
    gU Y ≫ 𝕊 ◁ f = f ≫ gU Y' := by
  simp only [gU, Category.assoc]
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]

lemma gU_tensor (P Q : SymmetricSequence.{0}) :
    gU (P ⊗ Q) ≫ (α_ 𝕊 P Q).inv ≫ (𝕊 ⊗ P) ◁ gU Q = gU P ⊗ₘ gU Q := by
  simp only [gU]
  rw [MonoidalCategory.tensorHom_def]
  monoidal

lemma ι_freeTensorIso_inv (A B : PointedSSet.{0}) :
    Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => A ⊗ B) (𝟙 _) ≫ (freeTensorIso 0 0 A B).inv.natTrans.app (𝔪 0) =
      genPair 0 0 A B ≫ (DayFunctor.η _ _).app (𝔪 0, 𝔪 0) := by
  have h := freeTensorIso_spec 0 0 A B
  rw [freeTensorHomEquiv_apply'] at h
  have h2 : (seqFreeCorep (0 + 0) (A ⊗ B)).homEquiv (𝟙 _) =
      Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => A ⊗ B) (𝟙 _) := by
    change (seqFreeAdj 0).homEquiv _ _ (𝟙 _) = _
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, seqFreeAdj_unit_app]
    exact Category.comp_id _
  rw [h2] at h
  have e := congrArg (fun φ => φ.natTrans.app (𝔪 0)) (freeTensorIso 0 0 A B).hom_inv_id
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at e
  refine (congrArg (· ≫ (freeTensorIso 0 0 A B).inv.natTrans.app (𝔪 0)) h).symm.trans ?_
  simp only [Category.assoc]
  erw [e, Category.comp_id]

/-- The comparison `F₀A ∧_𝕊 F₀B ≅ F₀(A ∧ B)`. -/
noncomputable abbrev Φ (A B : PointedSSet.{0}) :
    (freeSpectrum 0).obj A ⊗ (freeSpectrum 0).obj B ≅ (freeSpectrum 0).obj (A ⊗ B) :=
  freeSmashIso 0 A B

lemma Φ_inv_hom₀ (A B : PointedSSet.{0}) :
    (Φ A B).inv.hom = (𝕊 ◁ (freeTensorIso 0 0 A B).inv ≫
      (α_ 𝕊 ((seqFree 0).obj A) ((seqFree 0).obj B)).inv) ≫
        ((𝕊 ⊗ (seqFree 0).obj A) ◁ gU ((seqFree 0).obj B) ≫
          relπ 𝕊 ((freeSpectrum 0).obj A) ((freeSpectrum 0).obj B)) := rfl

lemma gU_freeTensor (A B : PointedSSet.{0}) : gU ((seqFree 0).obj (A ⊗ B)) ≫ 𝕊 ◁ (freeTensorIso 0 0 A B).inv ≫
        (α_ 𝕊 ((seqFree 0).obj A) ((seqFree 0).obj B)).inv ≫
          (𝕊 ⊗ (seqFree 0).obj A) ◁ gU ((seqFree 0).obj B) =
        (freeTensorIso 0 0 A B).inv ≫ (gU ((seqFree 0).obj A) ⊗ₘ gU ((seqFree 0).obj B)) := by
  rw [reassoc_of% gU_naturality]
  exact congrArg ((freeTensorIso 0 0 A B).inv ≫ ·) (gU_tensor (fX 0 A) (fY 0 B))

lemma gU_freeTensor_relπ (A B : PointedSSet.{0}) : gU ((seqFree 0).obj (A ⊗ B)) ≫ 𝕊 ◁ (freeTensorIso 0 0 A B).inv ≫
        (α_ 𝕊 ((seqFree 0).obj A) ((seqFree 0).obj B)).inv ≫
          (𝕊 ⊗ (seqFree 0).obj A) ◁ gU ((seqFree 0).obj B) ≫
            relπ 𝕊 (freeModule 𝕊 ((seqFree 0).obj A)) (freeModule 𝕊 ((seqFree 0).obj B)) =
      (freeTensorIso 0 0 A B).inv ≫ (gU ((seqFree 0).obj A) ⊗ₘ gU ((seqFree 0).obj B)) ≫
        relπ 𝕊 (freeModule 𝕊 ((seqFree 0).obj A)) (freeModule 𝕊 ((seqFree 0).obj B)) := by
  have L1 := congrArg (· ≫ relπ 𝕊 (freeModule 𝕊 ((seqFree 0).obj A))
    (freeModule 𝕊 ((seqFree 0).obj B))) (gU_freeTensor A B)
  simp only [Category.assoc] at L1
  exact L1

lemma Φ_inv_hom_n (A B : PointedSSet.{0}) :
    (Φ A B).inv.hom = 𝕊 ◁ (freeTensorIso 0 0 A B).inv ≫
      (α_ 𝕊 ((seqFree 0).obj A) ((seqFree 0).obj B)).inv ≫
        (𝕊 ⊗ (seqFree 0).obj A) ◁ gU ((seqFree 0).obj B) ≫
          relπ 𝕊 (freeModule 𝕊 ((seqFree 0).obj A)) (freeModule 𝕊 ((seqFree 0).obj B)) :=
  (Φ_inv_hom₀ A B).trans (Category.assoc _ _ _)

lemma ev0_μ_n (A B : PointedSSet.{0}) :
    Functor.LaxMonoidal.μ ev0 ((freeSpectrum 0).obj A) ((freeSpectrum 0).obj B) =
      (DayFunctor.η (𝕊 ⊗ (seqFree 0).obj A) (𝕊 ⊗ (seqFree 0).obj B)).app (𝔪 0, 𝔪 0) ≫
        (relπ 𝕊 (freeModule 𝕊 ((seqFree 0).obj A))
          (freeModule 𝕊 ((seqFree 0).obj B))).natTrans.app (𝔪 0) := rfl

lemma gU_Φ_inv (A B : PointedSSet.{0}) : gU ((seqFree 0).obj (A ⊗ B)) ≫ (Φ A B).inv.hom =
      (freeTensorIso 0 0 A B).inv ≫ (gU ((seqFree 0).obj A) ⊗ₘ gU ((seqFree 0).obj B)) ≫
        relπ 𝕊 (freeModule 𝕊 ((seqFree 0).obj A)) (freeModule 𝕊 ((seqFree 0).obj B)) := by
  rw [Φ_inv_hom_n]
  exact gU_freeTensor_relπ A B

theorem adj0_homEquiv_Φ_inv (A B : PointedSSet.{0}) :
    adj0.homEquiv _ _ (Φ A B).inv =
      (adj0.unit.app A ⊗ₘ adj0.unit.app B) ≫ Functor.LaxMonoidal.μ ev0 _ _ := by
  have L' := congrArg (fun φ => Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => A ⊗ B) (𝟙 _) ≫
    φ.natTrans.app (𝔪 0)) (gU_Φ_inv A B)
  rw [adj0_homEquiv, adj0_unit_app, adj0_unit_app, adj0_unit_app, ev0_μ_n]
  refine (Category.assoc _ _ _).trans (L'.trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (ι_freeTensorIso_inv A B)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (genPair 0 0 A B ≫ ·) (η_tensorHom_app_assoc (gU ((seqFree 0).obj A))
    (gU ((seqFree 0).obj B)) (𝔪 0) (𝔪 0) _)).trans ?_
  exact tensorHom_comp_tensorHom_assoc _ _ _ _ _

end StableAdams.SectionedFibrationClassification.SymSp
