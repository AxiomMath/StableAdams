module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.HurewiczFibration.FaceTransport
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.HurewiczFibration.CellDirectSum
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Prism

/-!
# The differential `d¹` of the Serre spectral sequence

Let `p : E → B` be a continuous map with a lifting function `L`, and `f = Sing p`.  Under the
isomorphism `e1Iso : E¹_{d,q} ≅ ∐_σ H_q(F σ)`, the differential
`d¹ : E¹_{d+1,q} ⟶ E¹_{d,q}` of the skeletal filtration of `Sing E` over `Sing B` is, on the
summand of a nondegenerate `(d + 1)`-simplex `τ` of `Sing B`, the alternating sum `∑_i (-1)^i T_i`
of the maps `T_i = faceTransport A L i τ q : H_q(F τ) ⟶ H_q(F (d_i τ))` to the summands of the
faces `d_i τ` (`e1_d1_formula`); a degenerate face does not contribute.

The proof combines `homologyMap_cellToFil_filD1` (the decomposition of `d¹` on a cell along the
nondegenerate faces), the comparison of the `i`-th summand with the
product situation `Δ[d + 1] ⊗ Sing F` through `Φ̂` (`StableAdams.EtaleHomotopyType.OddSphere.Serre.FiberTriv StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv`: strict for
`i ≠ 0`, up to an over-homotopy twisted by the transport for `i = 0`), and the computation of the
signs `(-1)^i` for the product (`kunnethIso_inv_comp_kunnethTripleδ`, `StableAdams.EtaleHomotopyType.OddSphere.Serre.Prism`).
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.EtaleHomotopyType.OddSphere.Fibration StableAdams.EtaleHomotopyType.OddSphere.Serre.FiberTriv StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv
local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

section CellHomologyIsoCast

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ}

/-- Changing the base point of the fibre in `cellHomologyIso`: the isomorphisms for two equal base
points differ by the identification of the fibres `singCast`. -/
theorem cellHomologyIso_hom_comp_homologyMap_singCast (σ : (Sing B).nonDegenerate d) {b₀ b₀' : B}
    (hb : simplexMap σ.1 (vertex0 d) = b₀) (hb' : simplexMap σ.1 (vertex0 d) = b₀')
    (h : b₀ = b₀') (m : ℕ) :
    (cellHomologyIso R L σ hb m).hom ≫ SSet.homologyMap (singCast p h) R m =
      (cellHomologyIso R L σ hb' m).hom := by
  subst h
  simp

/-- The inverse of `cellHomologyIso` for one base point, followed by `cellHomologyIso` for an equal
base point, is the identification of the fibres. -/
theorem cellHomologyIso_inv_comp_cellHomologyIso_hom (σ : (Sing B).nonDegenerate d) {b₀ b₀' : B}
    (hb : simplexMap σ.1 (vertex0 d) = b₀) (hb' : simplexMap σ.1 (vertex0 d) = b₀')
    (h : b₀ = b₀') (m : ℕ) :
    (cellHomologyIso R L σ hb m).inv ≫ (cellHomologyIso R L σ hb' m).hom =
      SSet.homologyMap (singCast p h) R m := by
  rw [← cellHomologyIso_hom_comp_homologyMap_singCast R L σ hb hb' h m, Iso.inv_hom_id_assoc]

end CellHomologyIsoCast

section PerFace

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) {d : ℕ}

/-- **The `i`-th face component of `d¹`.**  For a nondegenerate `(d + 1)`-simplex `τ` of `Sing B`
whose `i`-th face `σ = d_i τ` is nondegenerate, the composite
`H_q(F_τ) ≅ H_{q+d+1}(Yτ, ∂Yτ) ⟶ H_{q+d}(∂Yτ, Y_{Λ_i}) ≅ H_{q+d}(Yσ, ∂Yσ) ≅ H_q(F_σ)`
(the isomorphism `cellHomologyIso`, the connecting map of the triple, the inverse of the excision
isomorphism, and `cellHomologyIso`) is `(-1)^i` times the map `faceTransport` induced by the
identification of the fibres `F_τ ≅ F_σ` (`i ≠ 0`) or by the transport along the edge `0 → 1` of `τ`
(`i = 0`).  The degrees are `N = q + d + 1` and `N' = q + d` up to the given equalities. -/
theorem cellHomologyIso_inv_comp_face_comp_hom (τ : (Sing B).nonDegenerate (d + 1))
    (i : Fin (d + 2)) (hi : (Sing B).δ i τ.1 ∈ (Sing B).nonDegenerate d) (q : ℕ) {N N' : ℕ}
    (hN : N = q + (d + 1)) (hN' : N' = q + d) (h : N' + 1 = N) :
    (cellHomologyIso A L τ rfl q).inv ≫
      (pairHomologyCast A (cellPair (singMap p) τ) hN).inv ≫
        fibreTripleδ (singMap p) τ A i N N' h ≫
          inv (SSetPair.homologyMap
            (fibreExcisionPair (singMap p) τ ⟨(Sing B).δ i τ.1, hi⟩ i rfl) A N') ≫
            (pairHomologyCast A (cellPair (singMap p) ⟨(Sing B).δ i τ.1, hi⟩) hN').hom ≫
              (cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ rfl q).hom =
      (-1 : ℤ) ^ (i : ℕ) • faceTransport A L i τ q := by
  subst hN' hN
  simp only [pairHomologyCast_rfl, Iso.refl_inv, Iso.refl_hom, Category.id_comp]
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (cellHomologyIso A L τ rfl q).inv ≫ fibreTripleδ (singMap p) τ A 0 (q + (d + 1))
        (q + d) h =
        SSet.homologyMap (singMap (edgeTransport L (simplexMap τ.1))) A q ≫
          (cellHomologyIso A L ⟨(Sing B).δ 0 τ.1, hi⟩
            (simplexMap_δ_zero_vertex0 τ.1) q).inv ≫
            SSetPair.homologyMap (fibreExcisionPair (singMap p) τ ⟨(Sing B).δ 0 τ.1, hi⟩ 0 rfl)
              A (q + d) :=
      cellHomologyIso_inv_comp_homologyδ_comp_homologyπ_zero A L τ ⟨(Sing B).δ 0 τ.1, hi⟩ rfl q
    calc (cellHomologyIso A L τ rfl q).inv ≫ fibreTripleδ (singMap p) τ A 0 (q + (d + 1))
          (q + d) h ≫ inv (SSetPair.homologyMap (fibreExcisionPair (singMap p) τ
            ⟨(Sing B).δ 0 τ.1, hi⟩ 0 rfl) A (q + d)) ≫
            (cellHomologyIso A L ⟨(Sing B).δ 0 τ.1, hi⟩ rfl q).hom
        = ((cellHomologyIso A L τ rfl q).inv ≫ fibreTripleδ (singMap p) τ A 0 (q + (d + 1))
            (q + d) h) ≫ inv (SSetPair.homologyMap (fibreExcisionPair (singMap p) τ
            ⟨(Sing B).δ 0 τ.1, hi⟩ 0 rfl) A (q + d)) ≫
            (cellHomologyIso A L ⟨(Sing B).δ 0 τ.1, hi⟩ rfl q).hom := (Category.assoc _ _ _).symm
      _ = (SSet.homologyMap (singMap (edgeTransport L (simplexMap τ.1))) A q ≫
          (cellHomologyIso A L ⟨(Sing B).δ 0 τ.1, hi⟩
            (simplexMap_δ_zero_vertex0 τ.1) q).inv ≫
            SSetPair.homologyMap (fibreExcisionPair (singMap p) τ ⟨(Sing B).δ 0 τ.1, hi⟩ 0 rfl)
              A (q + d)) ≫ inv (SSetPair.homologyMap (fibreExcisionPair (singMap p) τ
            ⟨(Sing B).δ 0 τ.1, hi⟩ 0 rfl) A (q + d)) ≫
            (cellHomologyIso A L ⟨(Sing B).δ 0 τ.1, hi⟩ rfl q).hom := by rw [h1]
      _ = SSet.homologyMap (singMap (edgeTransport L (simplexMap τ.1))) A q ≫
          (cellHomologyIso A L ⟨(Sing B).δ 0 τ.1, hi⟩ (simplexMap_δ_zero_vertex0 τ.1) q).inv ≫
            (cellHomologyIso A L ⟨(Sing B).δ 0 τ.1, hi⟩ rfl q).hom := by
        simp
      _ = _ := by
        rw [cellHomologyIso_inv_comp_cellHomologyIso_hom A L ⟨(Sing B).δ 0 τ.1, hi⟩
          (simplexMap_δ_zero_vertex0 τ.1) rfl (simplexMap_δ_zero_vertex0 τ.1).symm q]
        simp [faceTransport, faceFiberMap_zero, SSet.homologyMap_comp, singCast]
  · have hbτ : simplexMap ((Sing B).δ i τ.1) (vertex0 d) = simplexMap τ.1 (vertex0 (d + 1)) :=
      simplexMap_δ_vertex0 hi0 τ.1
    have h2 : (cellHomologyIso A L τ rfl q).inv ≫ fibreTripleδ (singMap p) τ A i (q + (d + 1))
        (q + d) h =
        (kunnethIso A (d + 1) q (Sing (fiber p (simplexMap τ.1 (vertex0 (d + 1)))))).inv ≫
          kunnethTripleδ A d i (q + d) (Sing (fiber p (simplexMap τ.1 (vertex0 (d + 1))))) ≫
            SSetPair.homologyMap (fibreTrivPhiHornPair L τ rfl i) A (q + d) :=
      cellHomologyIso_inv_comp_homologyδ_comp_homologyπ A L τ rfl i q
    have h3 := kunnethIso_inv_comp_excision_comp_fibreTrivPhiHornPair A L τ ⟨(Sing B).δ i τ.1, hi⟩
      i rfl rfl hbτ hi0 q
    have h4 := kunnethIso_inv_comp_kunnethTripleδ A d q i
      (Sing (fiber p (simplexMap τ.1 (vertex0 (d + 1)))))
    have h5 : (cellHomologyIso A L τ rfl q).inv ≫ fibreTripleδ (singMap p) τ A i (q + (d + 1))
        (q + d) h =
        (-1 : ℤ) ^ (i : ℕ) • ((cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ hbτ q).inv ≫
          SSetPair.homologyMap (fibreExcisionPair (singMap p) τ ⟨(Sing B).δ i τ.1, hi⟩ i rfl)
            A (q + d)) := by
      rw [h2, ← Category.assoc, h4, Preadditive.zsmul_comp, Category.assoc, h3]
    calc (cellHomologyIso A L τ rfl q).inv ≫ fibreTripleδ (singMap p) τ A i (q + (d + 1))
          (q + d) h ≫ inv (SSetPair.homologyMap (fibreExcisionPair (singMap p) τ
            ⟨(Sing B).δ i τ.1, hi⟩ i rfl) A (q + d)) ≫
            (cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ rfl q).hom
        = ((cellHomologyIso A L τ rfl q).inv ≫ fibreTripleδ (singMap p) τ A i (q + (d + 1))
            (q + d) h) ≫ inv (SSetPair.homologyMap (fibreExcisionPair (singMap p) τ
            ⟨(Sing B).δ i τ.1, hi⟩ i rfl) A (q + d)) ≫
            (cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ rfl q).hom := (Category.assoc _ _ _).symm
      _ = ((-1 : ℤ) ^ (i : ℕ) • ((cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ hbτ q).inv ≫
          SSetPair.homologyMap (fibreExcisionPair (singMap p) τ ⟨(Sing B).δ i τ.1, hi⟩ i rfl)
            A (q + d))) ≫ inv (SSetPair.homologyMap (fibreExcisionPair (singMap p) τ
            ⟨(Sing B).δ i τ.1, hi⟩ i rfl) A (q + d)) ≫
            (cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ rfl q).hom := by rw [h5]
      _ = (-1 : ℤ) ^ (i : ℕ) • ((cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ hbτ q).inv ≫
            (cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ rfl q).hom) := by
        simp
      _ = _ := by
        rw [cellHomologyIso_inv_comp_cellHomologyIso_hom A L ⟨(Sing B).δ i τ.1, hi⟩ hbτ rfl
          hbτ.symm q]
        simp [faceTransport, faceFiberMap_of_ne L hi0 τ, singCast]

end PerFace

section Main

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) {d : ℕ}

open scoped Classical in
/-- **The `d¹` formula for the skeletal filtration of `Sing E` over `Sing B`.**  Under the
isomorphism `e1Iso` of the `E¹` page with the direct sum of the homology of the fibres over the
first vertices of the simplices of `Sing B`, the differential `d¹ : E¹_{d+1,q} ⟶ E¹_{d,q}` sends
the summand `H_q(F_τ)` of a nondegenerate `(d + 1)`-simplex `τ` to `∑_i (-1)^i T_i`, where `T_i`
is the map `faceTransport` from `H_q(F_τ)` to the summand `H_q(F_{d_i τ})` of the `i`-th face
`d_i τ` of `τ` (and `T_i = 0` if `d_i τ` is degenerate): the identification of the fibres over
the common first vertex for `i ≠ 0`, and the map induced by the transport along the edge
`0 → 1` of `τ` for `i = 0`. -/
theorem e1_d1_formula (τ : (Sing B).nonDegenerate (d + 1)) (q : ℕ) :
    Sigma.ι (fun σ : (Sing B).nonDegenerate (d + 1) =>
        SSet.homology (Sing (fiber p (simplexMap σ.1 (vertex0 (d + 1))))) A q) τ ≫
      (e1Iso A L (d + 1) q).inv ≫ d1 A (fil (singMap p)) (fil_mono (singMap p)) d q ≫
        (e1Iso A L d q).hom =
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
      (if h : (Sing B).δ i τ.1 ∈ (Sing B).nonDegenerate d then
        faceTransport A L i τ q ≫
          Sigma.ι (fun σ : (Sing B).nonDegenerate d =>
            SSet.homology (Sing (fiber p (simplexMap σ.1 (vertex0 d)))) A q)
            ⟨(Sing B).δ i τ.1, h⟩
      else 0) := by
  have gen := homologyMap_cellToFil_filD1 (singMap p) τ A (d + 1 + q) (d + q) (by omega)
  refine (cancel_mono (e1Iso A L d q).inv).1 ?_
  have hL : (Sigma.ι (fun σ : (Sing B).nonDegenerate (d + 1) =>
        SSet.homology (Sing (fiber p (simplexMap σ.1 (vertex0 (d + 1))))) A q) τ ≫
        (e1Iso A L (d + 1) q).inv ≫ d1 A (fil (singMap p)) (fil_mono (singMap p)) d q ≫
          (e1Iso A L d q).hom) ≫ (e1Iso A L d q).inv =
      ((cellHomologyIso A L τ rfl q).inv ≫
        (pairHomologyCast A (cellPair (singMap p) τ) (Nat.add_comm (d + 1) q)).inv ≫
          SSetPair.homologyMap (cellToFil (singMap p) τ) A (d + 1 + q)) ≫
        filD1 (singMap p) A d (d + 1 + q) (d + q) (by omega) := by
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc, ι_e1Iso_inv]
    rfl
  rw [hL, Category.assoc, Category.assoc, gen, Preadditive.comp_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (Sing B).δ i τ.1 ∈ (Sing B).nonDegenerate d
  · rw [dite_eq_left hi, dite_eq_left hi, Preadditive.zsmul_comp, Category.assoc, ι_e1Iso_inv]
    have pf := cellHomologyIso_inv_comp_face_comp_hom A L τ i hi q (Nat.add_comm (d + 1) q)
      (Nat.add_comm d q) (by omega)
    have pf' : (cellHomologyIso A L τ rfl q).inv ≫
        (pairHomologyCast A (cellPair (singMap p) τ) (Nat.add_comm (d + 1) q)).inv ≫
          fibreTripleδ (singMap p) τ A i (d + 1 + q) (d + q) (by omega) ≫
            inv (SSetPair.homologyMap
              (fibreExcisionPair (singMap p) τ ⟨(Sing B).δ i τ.1, hi⟩ i rfl) A (d + q)) =
        ((-1 : ℤ) ^ (i : ℕ) • faceTransport A L i τ q) ≫
          (cellHomologyIso A L ⟨(Sing B).δ i τ.1, hi⟩ rfl q).inv ≫
            (pairHomologyCast A (cellPair (singMap p) ⟨(Sing B).δ i τ.1, hi⟩)
              (Nat.add_comm d q)).inv := by
      rw [← pf]
      simp
    have := congrArg (· ≫ SSetPair.homologyMap
      (cellToFil (singMap p) ⟨(Sing B).δ i τ.1, hi⟩) A (d + q)) pf'
    simp only [Category.assoc, Preadditive.zsmul_comp] at this ⊢
    exact this
  · rw [dite_eq_right hi, dite_eq_right hi, comp_zero, comp_zero, smul_zero, zero_comp]
    rfl

end Main

end StableAdams.EtaleHomotopyType.OddSphere.Serre
