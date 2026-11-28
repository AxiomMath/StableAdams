module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.BarConstruction
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Comparing `∇` with the bar construction; strict level classes of spectra

* The symmetry `𝐦 ∧ 𝐧 ≅ 𝐧 ∧ 𝐦` of finite pointed sets, natural in both variables.
* The first level of Segal's spectrum is the bar construction evaluated at `𝟏`:
  `∇(B)₁ = diag B(C_• ∧ S⁰) ≅ diag B(𝟏 ∧ C_•) = (BB)(𝟏)`.
* The strict level classes of spectrum maps: level weak equivalences and level Kan fibrations.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace FinPt

/-- The symmetry map `𝐦 ∧ 𝐧 → 𝐧 ∧ 𝐦`, `i ∧ j ↦ j ∧ i`. -/
def braidMap {m n : ℕ} (k : Fin (m * n + 1)) : Fin (n * m + 1) :=
  if hk : k = 0 then 0 else
    smashPair (finProdFinEquiv.symm (k.pred hk)).2.succ (finProdFinEquiv.symm (k.pred hk)).1.succ

lemma braidMap_smashPair {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    braidMap (smashPair i j) = smashPair j i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
  · simp [braidMap]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · simp [braidMap]
  rw [smashPair_succ_succ]
  simp [braidMap, Fin.succ_ne_zero]

/-- The symmetry isomorphism `X ∧ Y ≅ Y ∧ X` of finite pointed sets. -/
def braid (X Y : FinPt) : smashObj X Y ≅ smashObj Y X where
  hom := ⟨braidMap, by simp [braidMap]⟩
  inv := ⟨braidMap, by simp [braidMap]⟩
  hom_inv_id := smash_hom_ext fun i j => by
    change braidMap (braidMap (smashPair i j)) = smashPair i j
    rw [braidMap_smashPair, braidMap_smashPair]
  inv_hom_id := smash_hom_ext fun i j => by
    change braidMap (braidMap (smashPair (m := Y.n) (n := X.n) i j)) = smashPair i j
    rw [braidMap_smashPair, braidMap_smashPair]

@[simp] lemma braid_hom_smashPair (X Y : FinPt) (i : X.Elt) (j : Y.Elt) :
    (braid X Y).hom.toFun (smashPair i j) = smashPair j i := braidMap_smashPair i j

lemma braid_naturality {X Y X' Y' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y') :
    smashHom f g ≫ (braid X' Y').hom = (braid X Y).hom ≫ smashHom g f :=
  smash_hom_ext fun i j => by
    change (braid X' Y').hom.toFun ((smashHom f g).toFun (smashPair i j)) =
      (smashHom g f).toFun ((braid X Y).hom.toFun (smashPair i j))
    simp

end FinPt

/-- `C_• ∧ S⁰ ≅ 𝟏 ∧ C_•` as simplicial finite pointed sets. -/
def sphereOneIso : sphere 1 ≅ circleSmash (FinPt.of 1) :=
  NatIso.ofComponents (fun K => FinPt.braid (circle.obj K) (FinPt.of 1)) fun {K L} θ => by
    change FinPt.smashHom (circle.map θ) (𝟙 (FinPt.of 1)) ≫ _ = _ ≫ FinPt.smashHom (𝟙 _) _
    exact FinPt.braid_naturality _ _

namespace GammaSpace

variable (B : GammaSpace.{u})

/-- The first level of Segal's spectrum is the bar construction at `𝟏`:
`∇(B)₁ ≅ (BB)(𝟏)`. -/
def nablaOneIsoBar : B.nablaLevel 1 ≅ B.barObj (FinPt.of 1) where
  hom := diagonalMap (Functor.whiskerRight sphereOneIso.hom B.obj)
  inv := diagonalMap (Functor.whiskerRight sphereOneIso.inv B.obj)
  hom_inv_id := by
    refine NatTrans.ext (funext fun K => ?_)
    change (B.obj.map (sphereOneIso.hom.app K)).app K ≫ (B.obj.map (sphereOneIso.inv.app K)).app K
      = 𝟙 _
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    rfl
  inv_hom_id := by
    refine NatTrans.ext (funext fun K => ?_)
    change (B.obj.map (sphereOneIso.inv.app K)).app K ≫ (B.obj.map (sphereOneIso.hom.app K)).app K
      = 𝟙 _
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
    rfl

end GammaSpace

namespace Spectrum

open SSet.modelCategoryQuillen in
/-- Level weak equivalences `W_ℓ`: every `fₙ` is an underlying weak equivalence. -/
def IsLevelWeakEquivalence {E F : Spectrum.{u}} (f : E ⟶ F) : Prop :=
  ∀ n, SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f n))

/-- Level fibrations `Fib_ℓ`: every `fₙ` is an underlying Kan fibration. -/
def IsLevelFibration {E F : Spectrum.{u}} (f : E ⟶ F) : Prop :=
  ∀ n, SSet.modelCategoryQuillen.J.rlp (PtSSet.toSSet.map (f.f n))

lemma isLevelWeakEquivalence_id (E : Spectrum.{u}) : IsLevelWeakEquivalence (𝟙 E) := fun n => by
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map (𝟙 _))
  rw [CategoryTheory.Functor.map_id]
  exact SSetW.isWeakEquivalence_id _

lemma IsLevelWeakEquivalence.comp {E F G : Spectrum.{u}} {f : E ⟶ F} {g : F ⟶ G}
    (hf : IsLevelWeakEquivalence f) (hg : IsLevelWeakEquivalence g) :
    IsLevelWeakEquivalence (f ≫ g) := fun n => by
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f n ≫ g.f n))
  rw [CategoryTheory.Functor.map_comp]
  exact (hf n).comp (hg n)

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
