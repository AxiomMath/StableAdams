module

public import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.InitialHorn
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.EdgeInverse
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.SourceLift

@[expose] public section

/-!
# Right Kan objects and right fibrations between Kan complexes

A simplicial set lifting all right horns `Λ^i[n]`, `0 < i ≤ n`, is a Kan complex: every edge has one
inverse with both inverse triangles (fill `Λ^2[2]` and `Λ^3[3]`), so the initial horns `Λ^0[n]`,
`n ≥ 2`, are filled by the relative initial-horn theorem over the point, and `Λ^0[1]` by a constant
edge. A right fibration between Kan complexes is a Kan fibration: initial horns of dimension at least
two are filled by the same theorem using the inverse triangles of the Kan source, and in dimension
one an inverse of the base edge is lifted from the prescribed source and its triangle is lifted.
-/

open CategoryTheory Simplicial Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet SSet.modelCategoryQuillen

/-! ### Simplicial identities -/

private lemma J1 : stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i; rfl)
private lemma J2 : stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i; rfl)
private lemma J3 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i <;> rfl)
private lemma J4 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma J5 : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i <;> rfl)
private lemma J6 : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i <;> rfl)
private lemma J7 : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma J8 : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i <;> rfl)
private lemma J9 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma J10 : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma J11 : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma J12 : stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i; rfl)

/-! ### Edge inverses from right horns -/

/-- `X` lifts all right horns. -/
abbrev RightKan (X : SSet.{u}) : Prop := rightFibrations (terminal.from X)

/-- **In a simplicial set lifting all right horns, every edge has one inverse with both inverse
triangles.** -/
theorem rightKan_edge_inverse {X : SSet.{u}} (hX : RightKan X) (e : Δ[1] ⟶ X) :
    ∃ (g : Δ[1] ⟶ X) (α β : Δ[2] ⟶ X),
      stdSimplex.δ 2 ≫ α = e ∧ stdSimplex.δ 0 ≫ α = g ∧ stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e ∧
      stdSimplex.δ 2 ≫ β = g ∧ stdSimplex.δ 0 ≫ β = e ∧ stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e := by
  have := hasLiftingProperty_of_rightFibrations hX (2 : Fin 3) (by decide)
  have := hasLiftingProperty_of_rightFibrations hX (3 : Fin 4) (by decide)
  -- `Λ^2[2]` with `12 = e`, `02 = 1_y`
  let f : ∀ j : Fin 3, j ≠ 2 → (Δ[1] ⟶ X) := fun j _ =>
    if j = 0 then e else stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e
  have hf : horn.IsCompatible f := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    simp only [f]
    change stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e
    rw [← Category.assoc (stdSimplex.δ 0), J1, Category.id_comp]
  obtain ⟨β, hβ, -⟩ := exists_horn_lift (terminal.from X) hf (terminal.from _) (fun _ _ => terminal.hom_ext _ _)
  have hβ0 : stdSimplex.δ 0 ≫ β = e := hβ 0 (by decide)
  have hβ1 : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e := hβ 1 (by decide)
  -- `Λ^3[3]` with faces `β`, `s₀e`, `s₁e`
  let f' : ∀ j : Fin 4, j ≠ 3 → (Δ[2] ⟶ X) := fun j _ =>
    if j = 0 then β else if j = 1 then stdSimplex.σ 0 ≫ e else stdSimplex.σ 1 ≫ e
  have hf' : horn.IsCompatible f' := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp only [f']
    · change stdSimplex.δ (0 : Fin 3) ≫ β = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 0 ≫ e
      rw [hβ0, ← Category.assoc, J3, Category.id_comp]
    · change stdSimplex.δ (1 : Fin 3) ≫ β = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 1 ≫ e
      rw [hβ1, ← Category.assoc (stdSimplex.δ (0 : Fin 3)) (stdSimplex.σ 1), J4, Category.assoc]
    · change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 0 ≫ e = stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 1 ≫ e
      rw [← Category.assoc, J5, ← Category.assoc, J6]
  obtain ⟨φ, hφ, -⟩ := exists_horn_lift (terminal.from X) hf' (terminal.from _) (fun _ _ => terminal.hom_ext _ _)
  have hφ0 : stdSimplex.δ 0 ≫ φ = β := hφ 0 (by decide)
  have hφ1 : stdSimplex.δ 1 ≫ φ = stdSimplex.σ 0 ≫ e := hφ 1 (by decide)
  have hφ2 : stdSimplex.δ 2 ≫ φ = stdSimplex.σ 1 ≫ e := hφ 2 (by decide)
  refine ⟨stdSimplex.δ 2 ≫ β, stdSimplex.δ 3 ≫ φ, β, ?_, ?_, ?_, rfl, hβ0, hβ1⟩
  · rw [← Category.assoc, J7, Category.assoc, hφ2, ← Category.assoc, J8, Category.id_comp]
  · rw [← Category.assoc, J9, Category.assoc, hφ0]
  · rw [← Category.assoc, J10, Category.assoc, hφ1, ← Category.assoc, J11, Category.assoc]

/-! ### The relative initial-horn theorem in arbitrary dimension -/

/-- The edge `01 : Δ[1] → Λ^0[N]` for `N ≥ 2`. -/
def hornEdge (N : ℕ) (hN : 2 ≤ N) : (Δ[1] : SSet.{u}) ⟶ (horn.{u} N 0 : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun i => ⟨i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
      fun i i' h => show i.val ≤ i'.val from h⟩ : SimplexCategory.mk 1 ⟶ SimplexCategory.mk N)) (by
    rintro U _ ⟨x, rfl⟩
    rw [mem_horn_iff_notMem_range (d := U.unop.len)]
    refine ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], fun ⟨l, hl⟩ => ?_⟩
    have := congrArg Fin.val hl
    change ((stdSimplex.objEquiv x).toOrderHom l).val = 2 at this
    have := ((stdSimplex.objEquiv x).toOrderHom l).2
    simp only [SimplexCategory.len_mk] at this
    omega)

lemma hornEdge_eq (m : ℕ) : hornEdge.{u} (1 + 1 + m) (by omega) = OrdJoin.hornEdge01 := by
  rw [← cancel_mono (horn (1 + 1 + m) 0).ι]
  rfl

/-- **Relative initial horns with an invertible first edge**, in any dimension `N ≥ 2`. -/
theorem hornZero_lift_gen {E S : SSet.{u}} (p : E ⟶ S) [InnerFibration p] [Quasicategory S]
    {N : ℕ} (hN : 2 ≤ N) (a : (horn.{u} N 0 : SSet.{u}) ⟶ E) (b : (Δ[N] : SSet.{u}) ⟶ S)
    (hab : a ≫ p = (horn N 0).ι ≫ b) (g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = hornEdge N hN ≫ a) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ hornEdge N hN ≫ a)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = hornEdge N hN ≫ a)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ hornEdge N hN ≫ a) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ E, (horn N 0).ι ≫ l = a ∧ l ≫ p = b := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 1 + 1 + m := ⟨N - 2, by omega⟩
  rw [hornEdge_eq] at hα₂ hα₁ hβ₀ hβ₁
  exact OrdJoin.hornZero_lift p a b hab _ rfl g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁

instance quasicategory_terminal : Quasicategory (⊤_ SSet.{u}) := by
  rw [quasicategory_iff_innerFibration]
  have : IsIso (terminal.from (⊤_ SSet.{u})) := ⟨⟨𝟙 _, terminal.hom_ext _ _, terminal.hom_ext _ _⟩⟩
  exact ⟨MorphismProperty.rlp_of_isIso _ _⟩

/-! ### Right Kan objects are Kan -/

/-- **A simplicial set lifting all right horns is a Kan complex.** -/
theorem kanComplex_of_rightKan {X : SSet.{u}} (hX : RightKan X) : KanComplex X := by
  have hinner : InnerFibration (terminal.from X) := ⟨rightFibrations_closure.2.2.1 _ hX⟩
  rw [KanComplex.iff]
  intro n i f hf
  by_cases hi : i = 0
  · subst hi
    rcases n with _ | m
    · refine ⟨stdSimplex.σ 0 ≫ f 1 (by decide), fun j hj => ?_⟩
      obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [← Category.assoc, J2, Category.id_comp]
    · obtain ⟨g, α, β, hα₂, hα₀, hα₁, hβ₂, hβ₀, hβ₁⟩ :=
        rightKan_edge_inverse hX (hornEdge (m + 1 + 1) (by omega) ≫ hf.desc)
      obtain ⟨l, hl, -⟩ := hornZero_lift_gen (terminal.from X) (by omega) hf.desc (terminal.from _)
        (terminal.hom_ext _ _) g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁
      refine ⟨l, fun j hj => ?_⟩
      rw [← horn.ι_ι 0 j hj, Category.assoc, hl, horn.IsCompatible.ι_desc]
  · have := hasLiftingProperty_of_rightFibrations hX i (Fin.pos_iff_ne_zero.2 hi)
    obtain ⟨φ, hφ, -⟩ := exists_horn_lift (terminal.from X) hf (terminal.from _)
      (fun _ _ => terminal.hom_ext _ _)
    exact ⟨φ, hφ⟩

/-! ### Right fibrations between Kan complexes -/

/-- **A right fibration between Kan complexes is a Kan fibration.** -/
theorem fibration_of_rightFibration {X Y : SSet.{u}} (p : X ⟶ Y) (hp : rightFibrations p)
    [KanComplex X] [KanComplex Y] : Fibration p := by
  have : InnerFibration p := ⟨rightFibrations_closure.2.2.1 _ hp⟩
  rw [fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨m, ⟨k⟩⟩ := h
  by_cases hk : k = 0
  · subst hk
    constructor
    intro t b sq
    rcases m with _ | m
    · -- dimension one: lift an inverse of the base edge, then its triangle
      let x := horn.ι 0 1 (by decide) ≫ t
      have hx : x ≫ p = stdSimplex.δ 1 ≫ b := by
        rw [Category.assoc, sq.w, ← Category.assoc, horn.ι_ι]
      obtain ⟨γ, αY, -, hα₂, hα₀, hα₁, -, -, -⟩ := kanComplex_edge_inverse b
      have := hasLiftingProperty_of_rightFibrations hp (n := 0) (1 : Fin 2) (by decide)
      have := hasLiftingProperty_of_rightFibrations hp (n := 1) (2 : Fin 3) (by decide)
      let f₁ : ∀ j : Fin 2, j ≠ 1 → ((Δ[0] : SSet.{u}) ⟶ _) := fun _ _ => x
      have hf₁ : horn.IsCompatible f₁ := trivial
      obtain ⟨g', hg', hg'p⟩ := exists_horn_lift p hf₁ γ (fun j hj => by
        obtain rfl : j = 0 := by fin_cases j <;> simp_all
        change stdSimplex.δ 0 ≫ γ = x ≫ p
        rw [hx, ← hα₀, ← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
            stdSimplex_map_comp_eq (by ext i; fin_cases i; rfl), Category.assoc, hα₁,
          ← Category.assoc, J1, Category.id_comp])
      have hg'0 : stdSimplex.δ 0 ≫ g' = x := hg' 0 (by decide)
      let f₂ : ∀ j : Fin 3, j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ _) := fun j _ =>
        if j = 0 then g' else stdSimplex.σ 0 ≫ x
      have hf₂ : horn.IsCompatible f₂ := by
        intro j k hj hk hjk
        fin_cases j <;> fin_cases k <;> simp at hj hk hjk
        simp only [f₂]
        change stdSimplex.δ (0 : Fin 2) ≫ g' = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ 0 ≫ x
        rw [hg'0, ← Category.assoc, J1, Category.id_comp]
      obtain ⟨T, hT, hTp⟩ := exists_horn_lift p hf₂ αY (fun j hj => by
        fin_cases j
        · change stdSimplex.δ 0 ≫ αY = g' ≫ p
          rw [hα₀, hg'p]
        · change stdSimplex.δ 1 ≫ αY = (stdSimplex.σ 0 ≫ x) ≫ p
          rw [hα₁, Category.assoc, hx]
        · exact absurd rfl hj)
      have hT1 : stdSimplex.δ 1 ≫ T = stdSimplex.σ 0 ≫ x := hT 1 (by decide)
      refine ⟨⟨{ l := stdSimplex.δ 2 ≫ T, fac_left := ?_, fac_right := ?_ }⟩⟩
      · refine horn.hom_ext' fun j hj => ?_
        obtain rfl : j = 1 := by fin_cases j <;> simp_all
        rw [← Category.assoc, horn.ι_ι, ← Category.assoc, J12, Category.assoc, hT1, ← Category.assoc,
          J2, Category.id_comp]
      · rw [Category.assoc, hTp, hα₂]
    · obtain ⟨g, α, β, hα₂, hα₀, hα₁, hβ₂, hβ₀, hβ₁⟩ :=
        kanComplex_edge_inverse (hornEdge (m + 1 + 1) (by omega) ≫ t)
      obtain ⟨l, hl₁, hl₂⟩ := hornZero_lift_gen p (by omega) t b sq.w g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁
      exact ⟨⟨{ l := l, fac_left := hl₁, fac_right := hl₂ }⟩⟩
  · exact hasLiftingProperty_of_rightFibrations hp k (Fin.pos_iff_ne_zero.2 hk)

end StableAdams.SectionedFibrationClassification
