module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.Basic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.CellDifferential
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.ExactCouple
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Prism

/-!
# The `E¹` page of a cell-trivialized map

For `f : X ⟶ Y` with a cell trivialization `T : CellTriv f F`, the `E¹`-term
`E¹_{d,q} = H_{d+q}(fil f (d+1), fil f d)` of the skeletal filtration of `X` over `Y` is the direct
sum, over the nondegenerate `d`-simplices of `Y`, of `H_q(F)` (`CellTriv.e1Iso`).  The differential
`d¹` sends the summand of a nondegenerate `(d+1)`-simplex `τ` to `∑ᵢ (-1)ⁱ ι_{dᵢ τ}`, omitting the
degenerate faces (`CellTriv.e1_d1_formula`).
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

section PairHomologyCast

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (A : C)

/-- Re-indexing the relative homology of a pair along an equality of degrees. -/
def pairHomologyCast (P : SSetPair.{u}) {n n' : ℕ} (h : n = n') :
    P.homology A n ≅ P.homology A n' :=
  eqToIso (congrArg (P.homology A) h)

@[simp] theorem pairHomologyCast_rfl (P : SSetPair.{u}) (n : ℕ) :
    pairHomologyCast A P (rfl : n = n) = Iso.refl _ := rfl

end PairHomologyCast

namespace CellTriv

variable {X Y : SSet.{u}} {f : X ⟶ Y} {F : SSet.{u}} (T : CellTriv f F)

section E1Iso

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R)

/-- **The `E¹` page** of a cell-trivialized map: `E¹_{d,q} ≅ ∐_σ H_q(F)`. -/
def e1Iso (d q : ℕ) :
    E1 A (fil f) (fil_mono f) d q ≅ ∐ fun _ : Y.nonDegenerate d => SSet.homology F A q :=
  filHomologyIso f d A (d + q) ≪≫
    Sigma.mapIso fun σ => pairHomologyCast A (cellPair f σ) (Nat.add_comm d q) ≪≫
      T.cellHomologyIso A σ q

theorem ι_e1Iso_inv (d q : ℕ) (σ : Y.nonDegenerate d) :
    Sigma.ι (fun _ : Y.nonDegenerate d => SSet.homology F A q) σ ≫ (T.e1Iso A d q).inv =
    (T.cellHomologyIso A σ q).inv ≫
      (pairHomologyCast A (cellPair f σ) (Nat.add_comm d q)).inv ≫
        SSetPair.homologyMap (cellToFil f σ) A (d + q) := by
  rw [e1Iso]
  erw [Iso.trans_inv, ← Category.assoc, Sigma.ι_mapIso_inv, Category.assoc, ι_filHomologyIso_inv]
  simp only [Iso.trans_inv]
  exact Category.assoc _ _ _

end E1Iso

section PerFace

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {d : ℕ}

/-- **The `i`-th face component of `d¹`** is `(-1)^i` times the identity of `H_q(F)`. -/
theorem cellHomologyIso_inv_comp_face_comp_hom (τ : Y.nonDegenerate (d + 1))
    (i : Fin (d + 2)) (hi : Y.δ i τ.1 ∈ Y.nonDegenerate d) (q : ℕ) {N N' : ℕ}
    (hN : N = q + (d + 1)) (hN' : N' = q + d) (h : N' + 1 = N) :
    (T.cellHomologyIso A τ q).inv ≫
      (pairHomologyCast A (cellPair f τ) hN).inv ≫
        fibreTripleδ f τ A i N N' h ≫
          inv (SSetPair.homologyMap (fibreExcisionPair f τ ⟨Y.δ i τ.1, hi⟩ i rfl) A N') ≫
            (pairHomologyCast A (cellPair f ⟨Y.δ i τ.1, hi⟩) hN').hom ≫
              (T.cellHomologyIso A ⟨Y.δ i τ.1, hi⟩ q).hom =
      (-1 : ℤ) ^ (i : ℕ) • 𝟙 _ := by
  subst hN' hN
  simp only [pairHomologyCast_rfl, Iso.refl_inv, Iso.refl_hom, Category.id_comp]
  have h2 : (T.cellHomologyIso A τ q).inv ≫ fibreTripleδ f τ A i (q + (d + 1)) (q + d) h =
      (kunnethIso A (d + 1) q F).inv ≫ kunnethTripleδ A d i (q + d) F ≫
        SSetPair.homologyMap (T.phiHornPair τ i) A (q + d) :=
    T.cellHomologyIso_inv_comp_homologyδ_comp_homologyπ A τ i q
  have h3 := T.kunnethIso_inv_comp_excision_comp_phiHornPair A τ ⟨Y.δ i τ.1, hi⟩ i rfl q
  have h4 := kunnethIso_inv_comp_kunnethTripleδ A d q i F
  have h5 : (T.cellHomologyIso A τ q).inv ≫ fibreTripleδ f τ A i (q + (d + 1)) (q + d) h =
      (-1 : ℤ) ^ (i : ℕ) • ((T.cellHomologyIso A ⟨Y.δ i τ.1, hi⟩ q).inv ≫
        SSetPair.homologyMap (fibreExcisionPair f τ ⟨Y.δ i τ.1, hi⟩ i rfl) A (q + d)) := by
    rw [h2, ← Category.assoc, h4, Preadditive.zsmul_comp, Category.assoc, h3]
  calc (T.cellHomologyIso A τ q).inv ≫ fibreTripleδ f τ A i (q + (d + 1)) (q + d) h ≫
        inv (SSetPair.homologyMap (fibreExcisionPair f τ ⟨Y.δ i τ.1, hi⟩ i rfl) A (q + d)) ≫
          (T.cellHomologyIso A ⟨Y.δ i τ.1, hi⟩ q).hom
      = ((T.cellHomologyIso A τ q).inv ≫ fibreTripleδ f τ A i (q + (d + 1)) (q + d) h) ≫
          inv (SSetPair.homologyMap (fibreExcisionPair f τ ⟨Y.δ i τ.1, hi⟩ i rfl) A (q + d)) ≫
            (T.cellHomologyIso A ⟨Y.δ i τ.1, hi⟩ q).hom := (Category.assoc _ _ _).symm
    _ = ((-1 : ℤ) ^ (i : ℕ) • ((T.cellHomologyIso A ⟨Y.δ i τ.1, hi⟩ q).inv ≫
          SSetPair.homologyMap (fibreExcisionPair f τ ⟨Y.δ i τ.1, hi⟩ i rfl) A (q + d))) ≫
          inv (SSetPair.homologyMap (fibreExcisionPair f τ ⟨Y.δ i τ.1, hi⟩ i rfl) A (q + d)) ≫
            (T.cellHomologyIso A ⟨Y.δ i τ.1, hi⟩ q).hom := by rw [h5]
    _ = _ := by simp

end PerFace

section Main

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {d : ℕ}

open scoped Classical in
/-- **The `d¹` formula**: the summand of a nondegenerate `(d + 1)`-simplex `τ` is sent to
`∑ᵢ (-1)ⁱ ι_{dᵢ τ}`, the degenerate faces being omitted. -/
theorem e1_d1_formula (τ : Y.nonDegenerate (d + 1)) (q : ℕ) :
    Sigma.ι (fun _ : Y.nonDegenerate (d + 1) => SSet.homology F A q) τ ≫
      (T.e1Iso A (d + 1) q).inv ≫ d1 A (fil f) (fil_mono f) d q ≫ (T.e1Iso A d q).hom =
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
      (if h : Y.δ i τ.1 ∈ Y.nonDegenerate d then
        Sigma.ι (fun _ : Y.nonDegenerate d => SSet.homology F A q) ⟨Y.δ i τ.1, h⟩
      else 0) := by
  have gen := homologyMap_cellToFil_filD1 f τ A (d + 1 + q) (d + q) (by omega)
  refine (cancel_mono (T.e1Iso A d q).inv).1 ?_
  have hL : (Sigma.ι (fun _ : Y.nonDegenerate (d + 1) => SSet.homology F A q) τ ≫
        (T.e1Iso A (d + 1) q).inv ≫ d1 A (fil f) (fil_mono f) d q ≫
          (T.e1Iso A d q).hom) ≫ (T.e1Iso A d q).inv =
      ((T.cellHomologyIso A τ q).inv ≫
        (pairHomologyCast A (cellPair f τ) (Nat.add_comm (d + 1) q)).inv ≫
          SSetPair.homologyMap (cellToFil f τ) A (d + 1 + q)) ≫
        filD1 f A d (d + 1 + q) (d + q) (by omega) := by
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc, ι_e1Iso_inv]
    rfl
  rw [hL, Category.assoc, Category.assoc, gen, Preadditive.comp_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Y.δ i τ.1 ∈ Y.nonDegenerate d
  · rw [dite_eq_left hi, dite_eq_left hi, Preadditive.zsmul_comp, ι_e1Iso_inv]
    have pf := T.cellHomologyIso_inv_comp_face_comp_hom A τ i hi q (Nat.add_comm (d + 1) q)
      (Nat.add_comm d q) (by omega)
    have pf' : (T.cellHomologyIso A τ q).inv ≫
        (pairHomologyCast A (cellPair f τ) (Nat.add_comm (d + 1) q)).inv ≫
          fibreTripleδ f τ A i (d + 1 + q) (d + q) (by omega) ≫
            inv (SSetPair.homologyMap
              (fibreExcisionPair f τ ⟨Y.δ i τ.1, hi⟩ i rfl) A (d + q)) =
        ((-1 : ℤ) ^ (i : ℕ) • 𝟙 _) ≫
          (T.cellHomologyIso A ⟨Y.δ i τ.1, hi⟩ q).inv ≫
            (pairHomologyCast A (cellPair f ⟨Y.δ i τ.1, hi⟩) (Nat.add_comm d q)).inv := by
      rw [← pf]
      simp
    have := congrArg (· ≫ SSetPair.homologyMap
      (cellToFil f ⟨Y.δ i τ.1, hi⟩) A (d + q)) pf'
    simp only [Category.assoc, Preadditive.zsmul_comp, Category.id_comp] at this ⊢
    exact this
  · rw [dite_eq_right hi, dite_eq_right hi, comp_zero, comp_zero, smul_zero, zero_comp]
    rfl

end Main

section Bottom

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R)

theorem cellHomologyIso_inv_eq {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C]
    (R : C) {d : ℕ} (σ : Y.nonDegenerate d) (m : ℕ) :
    (T.cellHomologyIso R σ m).inv =
      (kunnethIso R d m F).inv ≫ SSetPair.homologyMap (T.phiPair σ) R (m + d) := rfl

end Bottom

end CellTriv

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
