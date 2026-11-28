module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.SuspensionSmashCircle
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SequentialColimit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystemTransitions
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.FreeShift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smashing free sequential spectra with the circle

For the free sequential spectra `F̃_m K` (Topology `seqFreeSpectrum`, `F̃_0 = Σ^∞`,
`F̃_{m+1} = desusp ∘ F̃_m`) and the right smash `E ∧ S¹` (`smashR`):

* `aHom`: the associator `(A ∧ B) ∧ D ⟶ A ∧ (B ∧ D)` of pointed simplicial sets (an isomorphism);
* `suspSmashHom K : Σ^∞ K ∧ S¹ ⟶ Σ^∞ (K ∧ S¹)`, levelwise the iterated associator;
* `desuspSmashHom E : desusp E ∧ S¹ ⟶ desusp (E ∧ S¹)`;
* **`freeSmashIso m K : F̃_m K ∧ S¹ ≅ F̃_m (K ∧ S¹)`** (levelwise isomorphisms, cp-CofCmp `isIso_of_level`);
* **`suspFreeIso m K : Σ (F̃_m K) ≅ F̃_m (S¹ ∧ K)`** (`suspIso`, the braiding of `K ∧ S¹`);
* `derivedUnit_of_iso`: the derived unit of the actual `V ⊣ U` is invariant under isomorphisms (no
  cofibrancy needed);
* **`derivedUnit_susp_free`**: `DerivedUnit (F̃_n A)` implies `DerivedUnit (Σ F̃_{1+n} A)` (`derivedUnit_free_add_iff` with `suspLevel A 1 = S¹ ∧ A`).
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FreeSmashC

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.SymStab.SeqCofReflect
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.SeqFree

attribute [-instance] CategoryTheory.catToReflQuiver

/-- The associator of pointed simplicial sets. -/
def aHom (A B D : PtSSet.{0}) : smash (smash A B) D ⟶ smash A (smash B D) where
  app _ := PointedSmash.assocHom _ _ _
  naturality _ _ _ := PointedSmash.hom_ext_left fun _ _ _ => rfl

instance aHom_isIso (A B D : PtSSet.{0}) : IsIso (aHom A B D) :=
  ⟨⟨PtSSet.assocInv A B D, NatTrans.ext (funext fun _ => PointedSmash.hom_ext_left fun _ _ _ => rfl),
    NatTrans.ext (funext fun _ => PointedSmash.hom_ext_right fun _ _ _ => rfl)⟩⟩

lemma smashMap_id_isIso {X Y Y' : PtSSet.{0}} (f : Y ⟶ Y') [IsIso f] : IsIso (smashMap (𝟙 X) f) :=
  inferInstanceAs (IsIso (smashMapIso (Iso.refl X) (asIso f)).hom)

/-- Levels of `Σ^∞ K ∧ S¹ ⟶ Σ^∞ (K ∧ S¹)`. -/
def suspF (K : PtSSet.{0}) : ∀ k, smash (suspLevel K k) ptCircle ⟶ suspLevel (smash K ptCircle) k
  | 0 => 𝟙 _
  | k + 1 => aHom ptCircle (suspLevel K k) ptCircle ≫ smashMap (𝟙 ptCircle) (suspF K k)

lemma suspF_isIso (K : PtSSet.{0}) : ∀ k, IsIso (suspF K k)
  | 0 => inferInstanceAs (IsIso (𝟙 _))
  | k + 1 => by
    have := suspF_isIso K k
    have := smashMap_id_isIso (X := ptCircle) (suspF K k)
    exact inferInstanceAs (IsIso (aHom ptCircle (suspLevel K k) ptCircle ≫ smashMap (𝟙 ptCircle) (suspF K k)))

/-- `Σ^∞ K ∧ S¹ ⟶ Σ^∞ (K ∧ S¹)`. -/
def suspSmashHom (K : PtSSet.{0}) : smashR (seqSuspension K) ptCircle ⟶ seqSuspension (smash K ptCircle) :=
  ⟨suspF K, fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext_right fun _ _ _ => rfl⟩

/-- Levels of `desusp E ∧ S¹ ⟶ desusp (E ∧ S¹)`. -/
def desuspF (E : Spectrum.{0}) : ∀ n, smash (desuspE E n) ptCircle ⟶ desuspE (smashR E ptCircle) n
  | 0 => toPt _
  | _ + 1 => 𝟙 _

lemma subsingleton_ext {X Y : PtSSet.{0}} (hX : ∀ k, Subsingleton (X.obj k)) (f g : X ⟶ Y) : f = g :=
  NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun z => by
    obtain rfl : z = (X.obj k).point := Subsingleton.elim _ _
    exact (f.app k).map_point.trans (g.app k).map_point.symm

/-- `desusp E ∧ S¹ ⟶ desusp (E ∧ S¹)`. -/
def desuspSmashHom (E : Spectrum.{0}) : smashR (desusp E) ptCircle ⟶ desusp (smashR E ptCircle) :=
  ⟨desuspF E, fun n => by
    cases n with
    | zero =>
      exact subsingleton_ext (fun k => StablePushoutMayerVietoris.smash_subsingleton_right _ _ k
        (StablePushoutMayerVietoris.smash_pt_subsingleton _ k)) _ _
    | succ n => exact NatTrans.ext <| funext fun _ => PointedSmash.hom_ext_right fun _ _ _ => rfl⟩

lemma desuspSmashHom_isIso (E : Spectrum.{0}) : IsIso (desuspSmashHom E) := by
  refine StablePushoutMayerVietoris.isIso_of_level _ (fun n => ?_)
  cases n with
  | zero =>
    exact StablePushoutMayerVietoris.isIso_of_subsingleton _ (fun k => StablePushoutMayerVietoris.smash_pt_subsingleton _ k)
      (fun k => inferInstanceAs (Subsingleton (PtSSet.pt.obj k)))
  | succ n => exact inferInstanceAs (IsIso (𝟙 _))

/-- `F̃_m K ∧ S¹ ⟶ F̃_m (K ∧ S¹)`. -/
def freeSmashHom : ∀ (m : ℕ) (K : PtSSet.{0}),
    smashR ((seqFreeSpectrum m).obj K) ptCircle ⟶ (seqFreeSpectrum m).obj (smash K ptCircle)
  | 0, K => suspSmashHom K
  | m + 1, K => desuspSmashHom ((seqFreeSpectrum m).obj K) ≫ desuspFunctor.map (freeSmashHom m K)

lemma freeSmashHom_isIso : ∀ (m : ℕ) (K : PtSSet.{0}), IsIso (freeSmashHom m K)
  | 0, K => StablePushoutMayerVietoris.isIso_of_level _ fun k => suspF_isIso K k
  | m + 1, K => by
    have h0 := freeSmashHom_isIso m K
    have h1 := desuspSmashHom_isIso ((seqFreeSpectrum m).obj K)
    have h2 : IsIso (desuspFunctor.map (freeSmashHom m K)) := Functor.map_isIso _ _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-- **`F̃_m K ∧ S¹ ≅ F̃_m (K ∧ S¹)`.** -/
def freeSmashIso (m : ℕ) (K : PtSSet.{0}) :
    smashR ((seqFreeSpectrum m).obj K) ptCircle ≅ (seqFreeSpectrum m).obj (smash K ptCircle) :=
  have := freeSmashHom_isIso m K
  asIso (freeSmashHom m K)

/-- The braiding `K ∧ S¹ ≅ S¹ ∧ K`. -/
def braidIso (A B : PtSSet.{0}) : smash A B ≅ smash B A where
  hom := braidHom A B
  inv := braidHom B A
  hom_inv_id := braidHom_braidHom A B
  inv_hom_id := braidHom_braidHom B A

/-- **`Σ (F̃_m K) ≅ F̃_m (S¹ ∧ K)`.** -/
def suspFreeIso (m : ℕ) (K : PtSSet.{0}) :
    SeqSusp.susp ((seqFreeSpectrum m).obj K) ≅ (seqFreeSpectrum m).obj (smash ptCircle K) :=
  SuspSmash.suspIso _ ≪≫ freeSmashIso m K ≪≫ (seqFreeSpectrum m).mapIso (braidIso K ptCircle)


open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab in
/-- **The derived unit is invariant under isomorphisms.** -/
theorem derivedUnit_of_iso {X X' : Spectrum.{0}} (e : X ≅ X') (h : UnitAsm.DerivedUnit X') :
    UnitAsm.DerivedUnit X := by
  obtain ⟨L, j, hL, hj, hu⟩ := h
  refine ⟨L, forgetSeqLeft.map e.hom ≫ j, hL, WOmega.comp_mem _ _ (WOmega.of_iso (forgetSeqLeft.mapIso e)) hj, ?_⟩
  have hn : forgetSeqAdj.unit.app X ≫ forgetSeq.map (forgetSeqLeft.map e.hom ≫ j) =
      e.hom ≫ forgetSeqAdj.unit.app X' ≫ forgetSeq.map j := by
    have := forgetSeqAdj.unit.naturality e.hom
    simp only [Functor.id_map, Functor.comp_map] at this
    rw [Functor.map_comp, ← Category.assoc, ← this, Category.assoc]
  rw [hn]
  exact (StablePushoutMayerVietoris.isStableWeak_of_isIso e.hom).comp hu

open StableAdams.ConnectiveComplexKTheory.SymStab in
/-- **`DerivedUnit (F̃_n A)` implies the derived unit at `Σ F̃_{1+n} A`.** -/
theorem derivedUnit_susp_free (n : ℕ) (A : PtSSet.{0}) (h : UnitAsm.DerivedUnit ((seqFreeSpectrum n).obj A)) :
    UnitAsm.DerivedUnit (SeqSusp.susp ((seqFreeSpectrum (1 + n)).obj A)) :=
  derivedUnit_of_iso (suspFreeIso (1 + n) A) ((FreeShift.derivedUnit_free_add_iff 1 n A).2 h)

end StableAdams.ConnectiveComplexKTheory.SymStab.FreeSmashC
