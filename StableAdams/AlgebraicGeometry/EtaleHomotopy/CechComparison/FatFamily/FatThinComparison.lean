module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.FatBoundary
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyExtension
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.MappingCylinder
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinRelativeLifting
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LocalizationHomotopy
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinReplacement
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.WeakEquivalenceDetection
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinGermBijection
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The relative fat/thin comparison

**Theorem** (`fatThinRel`). For every bisimplicial set `Y` and every Kan complex `E`, the relative
fat/thin comparison `Fat.FatThinRel Y E` holds.

Proof. By the degreewise construction (`fatThinRel_data`), it suffices that each stage inclusion
is anodyne, which follows from the cell lemma: the inclusion
`‖∂Δ[k]‖ ⊗ Δ[1] ∪ ∂Δ[k] ∪ ‖Δ[k]‖ ⊗ {0} ⊆ MC k` is anodyne (`anodyne_mcN`). By `anodyne_cylN` this
reduces to `‖∂Δ[k]‖ ⟶ ∂Δ[k]` being a weak equivalence, which is proved by strong induction on
`k`: the degreewise construction applied to the discrete bisimplicial set on `∂Δ[k]` (whose stages
in degrees `≥ k` are entirely latching) gives the homotopy surjectivity and injectivity of
restriction along `‖∂Δ[k]‖ ⟶ ∂Δ[k]` into Kan complexes, and these detect weak equivalences.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace FatReal

open Fat FatSimplicial KanLift

/-! ### Anodyne stages -/

lemma anodyne_stageSub_of_cell {Y : SimplicialObject SSet.{u}} {L : SSet.{u}} (K : L.Subcomplex)
    {k : ℕ} (hc : anodyneExtensions (mcN.{u} k).ι) : anodyneExtensions (stageSub Y K k).ι :=
  anodyneExtensions_unionProd_ι _ _ (anodyneExtensions_unionProd_ι' _ _ hc)

lemma anodyne_stageSub_of_latch {Y : SimplicialObject SSet.{u}} {L : SSet.{u}} (K : L.Subcomplex)
    {k : ℕ} (h : ∀ n (y : (Y.obj (op ⦋k⦌)).obj n), y ∈ (latch Y k).obj n) :
    anodyneExtensions (stageSub Y K k).ι := by
  have e : stageSub Y K k = ⊤ :=
    le_antisymm le_top fun n x _ => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (h n x.1))
  rw [e]
  exact anodyneExtensions.of_isIso _

/-- In degrees `j ≥ k` every simplex of `∂Δ[k]` is degenerate. -/
lemma latch_disc_bd {k j : ℕ} (hj : k ≤ j) {n : SimplexCategoryᵒᵖ}
    (a : ((disc (bdA (k := k))).obj (op ⦋j⦌)).obj n) : a ∈ (latch (disc (bdA.{u} (k := k))) j).obj n := by
  have ha : ¬ Function.Surjective (stdSimplex.objEquiv a.1).toOrderHom := a.2
  let θ := stdSimplex.objEquiv a.1
  have hb : (image θ).len < k :=
    lt_of_boundary (factorThruImage θ) (image.ι θ) (by rw [image.fac]; exact ha)
  have hz : (stdSimplex.objEquiv.symm (image.ι θ) : (Δ[k] : SSet.{u}).obj (op ⦋(image θ).len⦌)) ∈
      (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋(image θ).len⦌) := fun h => ha (by
    change Function.Surjective θ.toOrderHom
    rw [← image.fac θ]
    exact h.comp (SimplexCategory.epi_iff_surjective.1 inferInstance))
  refine ⟨(image θ).len, lt_of_lt_of_le hb hj, factorThruImage θ, ⟨_, hz⟩, Subtype.ext ?_⟩
  change a.1 = stdSimplex.objEquiv.symm (factorThruImage θ ≫ image.ι θ)
  rw [image.fac]
  rfl

/-! ### The boundary comparison -/

section Boundary

variable {k : ℕ} (IH : ∀ j < k, anodyneExtensions (mcN.{u} j).ι)

include IH in
lemma hT_disc {L : SSet.{u}} (K : L.Subcomplex) (j : ℕ) :
    anodyneExtensions (stageSub (disc (bdA.{u} (k := k))) K j).ι := by
  by_cases hj : j < k
  · exact anodyne_stageSub_of_cell K (IH j hj)
  · exact anodyne_stageSub_of_latch K fun n y => latch_disc_bd (not_lt.1 hj) y

lemma mapOf_congr {L E : SSet.{u}} {F₁ F₂ : FatFam (disc (bdA.{u} (k := k))) L E} (h : F₁ = F₂)
    (h₁ : CompatAll F₁) (h₂ : CompatAll F₂) : mapOf F₁ h₁ = mapOf F₂ h₂ := by
  subst h
  rfl

lemma toZ0_fst (Z : SSet.{u}) : toZ0 Z ≫ CartesianMonoidalCategory.fst _ _ = 𝟙 Z := rfl

include IH in
lemma pBd_surj (E : SSet.{u}) [KanComplex E] (a : (fatBd.{u} k : SSet.{u}) ⟶ E) :
    ∃ b : (bdA.{u} (k := k)) ⟶ E, Nonempty (SSet.Homotopy (pBd k ≫ b) a) := by
  let D := Fat.diag (disc (bdA.{u} (k := k)))
  let u : (fatBd.{u} k : SSet.{u}) ⊗ Δ[0] ⟶ E := CartesianMonoidalCategory.fst _ _ ≫ a
  have hfK : par ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι) (famOf u) =
      thinFam (disc (bdA.{u} (k := k))) (emptyR D Δ[0] E) := by
    funext i
    ext n x
    exact x.2.2.2.elim
  obtain ⟨g, G, -, hG, h0, h1, -⟩ := fatThinRel_data (compatAll_famOf u) hfK (hT_disc IH ⊥)
  refine ⟨fromA _ ≫ toZ0 D ≫ g, ?_⟩
  let H := ((fatBd.{u} k : SSet.{u}) ◁ edge) ≫ mapOf G hG
  have e0 : ι₀ ≫ H = a := by
    change (ι₀ ≫ ((fatBd.{u} k : SSet.{u}) ◁ edge)) ≫ mapOf G hG = a
    rw [ι₀_edge, Category.assoc, ← mapOf_par ι₀ G hG (hG.par ι₀), mapOf_congr h0 _ (compatAll_famOf u),
      mapOf_famOf]
    rfl
  have e1 : ι₁ ≫ H = pBd k ≫ fromA _ ≫ toZ0 D ≫ g := by
    change (ι₁ ≫ ((fatBd.{u} k : SSet.{u}) ◁ edge)) ≫ mapOf G hG = _
    rw [ι₁_edge, Category.assoc, ← mapOf_par ι₁ G hG (hG.par ι₁),
      mapOf_congr h1 _ (compatAll_thinFam g), mapOf_thinFam]
    rfl
  exact (toHo_map_eq_iff_homotopy _ _).1
    ((toHo_map_eq_iff_homotopy _ _).2 ⟨HoLim.mkHomotopy H e0 e1⟩).symm

include IH in
lemma pBd_inj (E : SSet.{u}) [KanComplex E] (b₁ b₂ : (bdA.{u} (k := k)) ⟶ E)
    (hb : Nonempty (SSet.Homotopy (pBd k ≫ b₁) (pBd k ≫ b₂))) :
    Nonempty (SSet.Homotopy b₁ b₂) := by
  obtain ⟨H₀⟩ := hb
  let A := bdA.{u} (k := k)
  let D := Fat.diag (disc A)
  let u : (fatBd.{u} k : SSet.{u}) ⊗ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⟶ E :=
    ((fatBd.{u} k : SSet.{u}) ◁ CartesianMonoidalCategory.snd _ _) ≫ H₀.h
  let gK : D ⊗ (Kb.{u} : SSet.{u}) ⟶ E := (toA A ▷ (Kb.{u} : SSet.{u})) ≫ pairMap b₁ b₂
  have hfK : par Kb.ι (famOf u) = thinFam (disc A) gK := by
    rw [par_famOf]
    have e : ((fatBd.{u} k : SSet.{u}) ◁ Kb.ι) ≫ u = (pBd k ▷ (Kb.{u} : SSet.{u})) ≫ pairMap b₁ b₂ :=
      (pairMap_homotopy (pBd k) b₁ b₂ H₀).symm
    rw [e, famOf_pBd]
  obtain ⟨c, -, hcK, -, -, -, -⟩ := fatThinRel_data (compatAll_famOf u) hfK (hT_disc IH Kb)
  refine ⟨HoLim.mkHomotopy ((A ◁ edge) ≫ (fromA A ▷ _) ≫ c) ?_ ?_⟩
  · rw [← Category.assoc, ι₀_edge, Category.assoc, ← j₀_ι, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc, hcK, ← comp_whiskerRight_assoc, fromA_toA,
      CategoryTheory.MonoidalCategory.id_whiskerRight, Category.id_comp, j₀_pairMap]
    rfl
  · rw [← Category.assoc, ι₁_edge, Category.assoc, ← j₁_ι, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc, hcK, ← comp_whiskerRight_assoc, fromA_toA,
      CategoryTheory.MonoidalCategory.id_whiskerRight, Category.id_comp, j₁_pairMap]
    rfl

include IH in
/-- **The fat boundary is weakly equivalent to the boundary.** -/
theorem isWeakEquivalence_pBd : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pBd.{u} k) :=
  isWeakEquivalence_of_homotopy_bij _ (fun E _ a => pBd_surj IH E a)
    (fun E _ b₁ b₂ hb => pBd_inj IH E b₁ b₂ hb)

end Boundary

/-! ### The cell lemma and the main theorem -/

/-- **The standard simplex is contractible**, as a retract of the fat simplex. -/
lemma isWeakEquivalence_stdSimplex_toPt (k : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (toPt (Δ[k] : SSet.{u})) := by
  let h : RetractArrow (toPt (Δ[k] : SSet.{u})) (toPt (fatΔ.{u} k)) :=
    { i := Arrow.homMk (fatσ k) (𝟙 _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      r := Arrow.homMk (fatπ k) (𝟙 _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      retract := Arrow.hom_ext _ _ (fatσ_fatπ k) (Category.comp_id _) }
  exact MorphismProperty.of_retract (P := StableAdams.GammaSpaceHomotopyTheory.SSetW.weakEquivalences) h
    (isWeakEquivalence_fatΔ_toPt k)

/-- **The cell lemma**: `‖∂Δ[k]‖ ⊗ Δ[1] ∪ ∂Δ[k] ∪ ‖Δ[k]‖ ⊗ {0} ⊆ MC k` is anodyne. -/
theorem anodyne_mcN (k : ℕ) : anodyneExtensions (mcN.{u} k).ι := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    exact anodyne_cylN (fatπ k) (fatBd k) (∂Δ[k]) le_rfl (isWeakEquivalence_fatΔ_toPt k)
      (isWeakEquivalence_stdSimplex_toPt k) (isWeakEquivalence_pBd IH)

end FatReal

namespace Fat

/-- **The relative fat/thin comparison**, unconditionally: for every bisimplicial set `Y` and
every Kan complex `E`, restriction from maps out of the diagonal to fat families has the relative
homotopy lifting property `FatThinRel Y E`. -/
theorem fatThinRel (Y : SimplicialObject SSet.{u}) (E : SSet.{u}) [KanComplex E] :
    FatThinRel Y E := by
  intro L K f hf gK hfK
  exact FatReal.fatThinRel_data hf hfK
    (fun k => FatReal.anodyne_stageSub_of_cell K (FatReal.anodyne_mcN k))

end Fat

end StableAdams.EtaleHomotopyType
