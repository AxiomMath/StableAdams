module

public import StableAdams.Topology.CWComplex.Classical.CellLayer
public import StableAdams.Topology.Homotopy.Excision.SubspacePair
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Two-cell excision for classical CW subcomplexes

`PR_twoCell`: let `P ≤ Q, R` be subcomplexes of a Hausdorff relative CW complex `W` with
`Q ∩ R = P`, the cells of `Q` not in `P` all of dimension `r + 1` (any number of them), and
exactly one cell of `R` not in `P`, of dimension `a + 1`. Then the actual inclusion
`(Q, P) → (Q ∪ R, R)` has excision range `r + a` (`PR`), for every basepoint in `P`.

Proof: `LayerData.attach` presents `Q` and `R` as cell attachments to `P`, the union is
the pushout `isPushout_union`, and the two-cell theorem `TwoCell.excRange_eMap` applies;
its map `eMap` and `incl` differ by identity pair maps between `rel P Q` and `range j`
(bijective on all groups).
-/

open Set Metric Topology CategoryTheory Limits RelCWComplex

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {X : Type u} [TopologicalSpace X] [T2Space X] {W D₀ : Set X} [RelCWComplex W D₀]

namespace LayerData

/-- Layer data from the dimension condition (cells indexed by themselves). -/
def ofLayer {P Q : Subcomplex W} {m : ℕ} (hPQ : P ≤ Q)
    (hlay : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → n = m) :
    LayerData P Q m {i : cell W m // i ∈ Q.I m ∧ i ∉ P.I m} where
  le := hPQ
  c := Subtype.val
  inj := Subtype.val_injective
  memQ k := k.2.1
  notP k := k.2.2
  all n i hQ hP := by
    have h := hlay n i hQ hP
    subst h
    exact ⟨⟨i, hQ, hP⟩, rfl⟩

/-- Layer data for a single cell. -/
def ofCell {P R : Subcomplex W} {m : ℕ} (hPR : P ≤ R) (i₀ : cell W m) (hR : i₀ ∈ R.I m)
    (hP : i₀ ∉ P.I m)
    (hall : ∀ n (i : cell W n), i ∈ R.I n → i ∉ P.I n → (⟨n, i⟩ : Σ n, cell W n) = ⟨m, i₀⟩) :
    LayerData P R m PUnit.{u + 1} where
  le := hPR
  c _ := i₀
  inj _ _ _ := rfl
  memQ _ := hR
  notP _ := hP
  all n i hQ hP' := ⟨PUnit.unit, hall n i hQ hP'⟩

end LayerData

/-- **Two-cell excision for CW subcomplexes.** -/
theorem PR_twoCell {P Q R : Subcomplex W} {r a : ℕ} (hPQ : P ≤ Q)
    (hlay : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → n = r + 1) (hPR : P ≤ R)
    (i₀ : cell W (a + 1)) (hi₀R : i₀ ∈ R.I (a + 1)) (hi₀P : i₀ ∉ P.I (a + 1))
    (hall : ∀ n (i : cell W n), i ∈ R.I n → i ∉ P.I n →
      (⟨n, i⟩ : Σ n, cell W n) = ⟨a + 1, i₀⟩)
    (hQR : (Q : Set X) ∩ R = P) :
    PR (P : Set X) Q R ((Q : Set X) ∪ R) (r + a) := by
  intro hPQ' hRQR hQQR hPR' p hp
  let LQ := LayerData.ofLayer hPQ hlay
  let LR := LayerData.ofCell hPR i₀ hi₀R hi₀P hall
  have sq := isPushout_union LQ.sub LR.sub hQR Q.closed R.closed
  haveI : T2Space (TopCat.of (P : Set X)) := inferInstanceAs (T2Space (P : Set X))
  let a₀ : TopCat.of (P : Set X) := ⟨p, hp⟩
  have E := TwoCell.excRange_eMap (finrank_eucl.{u} (r + 1)) (finrank_eucl.{u} (a + 1)) a₀
    LQ.attach LR.attach sq
  -- the identity comparisons
  let ι₁ : BasedPairMap (rel (P : Set X) Q) (range LQ.attach.j) (bp hPQ' p hp)
      ⟨LQ.attach.j a₀, a₀, rfl⟩ :=
    ⟨ContinuousMap.id _, fun z hz => ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  let ι₁' : BasedPairMap (range LQ.attach.j) (rel (P : Set X) Q) ⟨LQ.attach.j a₀, a₀, rfl⟩
      (bp hPQ' p hp) :=
    ⟨ContinuousMap.id _, by rintro _ ⟨z, rfl⟩; exact z.2, rfl⟩
  let ι₂ : BasedPairMap (range (inc (P := (R : Set X)) (Q := (Q : Set X) ∪ R)
      subset_union_right)) (rel (R : Set X) ((Q : Set X) ∪ R))
      ⟨inc (P := (R : Set X)) (Q := (Q : Set X) ∪ R) subset_union_right (LR.attach.j a₀), _, rfl⟩
      (bp hRQR p (hPR' hp)) :=
    ⟨ContinuousMap.id _, by rintro _ ⟨z, rfl⟩; exact z.2, rfl⟩
  let ι₂' : BasedPairMap (rel (R : Set X) ((Q : Set X) ∪ R))
      (range (inc (P := (R : Set X)) (Q := (Q : Set X) ∪ R) subset_union_right))
      (bp hRQR p (hPR' hp))
      ⟨inc (P := (R : Set X)) (Q := (Q : Set X) ∪ R) subset_union_right (LR.attach.j a₀), _,
        rfl⟩ :=
    ⟨ContinuousMap.id _, fun z hz => ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  have h₁ : ∀ n, Function.Bijective (RelHomotopyGroup.mapHom (n + 1) ι₁) := fun n =>
    mapHom_bijective_of_inverse ι₁ ι₁' (by apply BasedPairMap.ext; ext; rfl)
      (by apply BasedPairMap.ext; ext; rfl) _
  have h₂ : ∀ n, Function.Bijective (RelHomotopyGroup.mapHom (n + 1) ι₂) := fun n =>
    mapHom_bijective_of_inverse ι₂ ι₂' (by apply BasedPairMap.ext; ext; rfl)
      (by apply BasedPairMap.ext; ext; rfl) _
  have E' := ((ExcRange.of_bijective h₁ (r + a)).comp E).comp (ExcRange.of_bijective h₂ (r + a))
  rw [min_self, min_self] at E'
  have heq : (incl hPQ' hRQR hQQR hPR' p hp) =
      ι₂.comp ((TwoCell.eMap LQ.attach LR.attach sq a₀).comp ι₁) := by
    apply BasedPairMap.ext; ext; rfl
  rw [heq]
  exact E'

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
