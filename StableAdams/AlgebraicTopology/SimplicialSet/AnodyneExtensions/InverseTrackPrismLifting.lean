module

public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.StaircaseFiltration
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Composition
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion

@[expose] public section

/-!
# Relative initial inverse-track prism lifting

For an inner fibration `q : E → B` over a quasicategory, `k ≥ 1`, `H : Δ[k] × Δ[1] → B` and a lift `h`
on `A = (Δ[k] × {0}) ∪ (∂Δ[k] × Δ[1])` whose track `e = h|{0} × Δ[1]` has one inverse and both inverse
triangles in `E`, `h` extends over `H`. Proof: the decreasing staircase filtration relative to `A`
attaches `P_k, …, P_1` along inner horns `Λ^i[k+1]`, and finally `P_0` along `Λ^0[k+1]`, whose first
edge `(0,0) → (0,1)` is `e`; the inverse-edge coCartesian theorem and the prefix-slice horn criterion
fill it over the exact base. No condition is imposed on the other vertical tracks.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace Staircase

universe u

open SSet

/-- **Extension across an attachment** whose intersection with the old subcomplex is a horn. -/
theorem extend_of_inf {X E B : SSet.{u}} (q : E ⟶ B) (b : X ⟶ B) (D : X.Subcomplex) {d : ℕ}
    (g : (Δ[d] : SSet.{u}) ⟶ X) [Mono g] (H : (Δ[d] : SSet.{u}).Subcomplex) (h : D ⊓ Subcomplex.range g = H.image g)
    (φ : (D : SSet.{u}) ⟶ E) (hφ : φ ≫ q = D.ι ≫ b)
    (hfill : ∀ hD : Subcomplex.range (H.ι ≫ g) ≤ D, ∃ l : (Δ[d] : SSet.{u}) ⟶ E,
      H.ι ≫ l = Subcomplex.lift (H.ι ≫ g) hD ≫ φ ∧ l ≫ q = g ≫ b) :
    ∃ ψ : ((D ⊔ Subcomplex.range g : X.Subcomplex) : SSet.{u}) ⟶ E,
      Subcomplex.homOfLE le_sup_left ≫ ψ = φ ∧ ψ ≫ q = (D ⊔ Subcomplex.range g).ι ≫ b := by
  obtain ⟨hD, hS, hpo⟩ := isPushout_of_inf D g H h
  obtain ⟨l, hl₁, hl₂⟩ := hfill hD
  refine ⟨hpo.desc φ l hl₁.symm, hpo.inl_desc _ _ _, ?_⟩
  refine hpo.hom_ext ?_ ?_
  · rw [← Category.assoc, hpo.inl_desc, hφ]; rfl
  · rw [← Category.assoc, hpo.inr_desc, hl₂]; rfl

variable {k : ℕ}

/-- `A = (Δ[k] × {0}) ∪ (∂Δ[k] × Δ[1])`. -/
abbrev bottomSide (k : ℕ) : (Δ[k] ⊗ Δ[1] : SSet.{u}).Subcomplex := layer k 0 ⊔ side k

lemma Ddec_last : Ddec.{u} (Fin.last k) = bottomSide k := by
  ext ⟨⟨n⟩⟩ z
  rw [mem_Ddec]
  change _ ↔ z ∈ (layer k 0).obj _ ∨ z ∈ (side k).obj _
  rw [mem_side, mem_layer]
  constructor
  · rintro (h | h | ⟨l, hl, -⟩)
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd hl (not_lt.2 (Fin.le_last l))
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

/-- The track `{0} × Δ[1] → Δ[k] × Δ[1]`. -/
noncomputable def trackEdge (k : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[k] ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋k⦌ 0)) (𝟙 _)

lemma trackEdge_le (hk : 1 ≤ k) : Subcomplex.range (trackEdge.{u} k) ≤ bottomSide k := by
  rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
  refine Or.inr ((mem_side _).2 ⟨⟨1, by omega⟩, fun w hw e => ?_⟩)
  obtain ⟨t, rfl⟩ := (mem_vtx _ w).1 hw
  have h0 : ((prodStdSimplex.objEquiv ((trackEdge.{u} k).app _ x)) t).1 = 0 := rfl
  rw [h0] at e
  exact absurd (congrArg Fin.val e) (by simp)

/-- The track as a map into `A`. -/
noncomputable def trackLift (hk : 1 ≤ k) : (Δ[1] : SSet.{u}) ⟶ (bottomSide.{u} k : SSet.{u}) :=
  Subcomplex.lift (trackEdge k) (trackEdge_le hk)

/-- The first edge of `P_0` is the track. -/
lemma edge_Pmap_zero (hk : 1 ≤ k) :
    stdSimplex.map (CompFilt.edgeHom (k + 1) (by omega)) ≫ Pmap.{u} (0 : Fin (k + 1)) = trackEdge k := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  refine OrderHom.ext _ _ (funext fun t => ?_)
  fin_cases t
  · rfl
  · change chain 0 ⟨1, by omega⟩ = ((0 : Fin (k + 1)), (1 : Fin 2))
    rw [chain_apply, chainFun_of_lt _ _ (by simp)]
    rfl

/-- **Relative initial inverse-track prism lifting.** -/
theorem prism_lift {E B : SSet.{u}} (q : E ⟶ B) [InnerFibration q] [Quasicategory B] (hk : 1 ≤ k)
    (H : (Δ[k] ⊗ Δ[1] : SSet.{u}) ⟶ B) (h : (bottomSide.{u} k : SSet.{u}) ⟶ E)
    (hh : h ≫ q = (bottomSide k).ι ≫ H) (g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = trackLift hk ≫ h) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ trackLift hk ≫ h)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = trackLift hk ≫ h)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ trackLift hk ≫ h) :
    ∃ l : (Δ[k] ⊗ Δ[1] : SSet.{u}) ⟶ E, (bottomSide k).ι ≫ l = h ∧ l ≫ q = H := by
  -- extensions of `h` over `H`
  let Good : ∀ (D : (Δ[k] ⊗ Δ[1] : SSet.{u}).Subcomplex), ((D : SSet.{u}) ⟶ E) → Prop := fun D φ =>
    φ ≫ q = D.ι ≫ H ∧ ∃ hle : bottomSide k ≤ D, Subcomplex.homOfLE hle ≫ φ = h
  -- the inner stages `P_k, …, P_1`
  let Dj : ℕ → (Δ[k] ⊗ Δ[1] : SSet.{u}).Subcomplex := fun j => Ddec ⟨k - j, by omega⟩
  have inner : ∀ j, j ≤ k → ∃ φ : ((Dj j : (Δ[k] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E, Good (Dj j) φ := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : Ddec.{u} (⟨k - 0, by omega⟩ : Fin (k + 1)) = bottomSide k := by
        rw [show (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by simp)]
        exact Ddec_last
      refine ⟨Subcomplex.homOfLE e.le ≫ h, ?_, e.ge, ?_⟩
      · rw [Category.assoc, hh]; rfl
      · rw [← Category.assoc, Subcomplex.homOfLE_comp]; exact Category.id_comp h
    | succ j ih =>
      intro hj
      obtain ⟨φ, hφ, hle, hr⟩ := ih (by omega)
      let i : Fin (k + 1) := ⟨k - j, by omega⟩
      have hi0 : 0 < i.val := by simp [i]; omega
      obtain ⟨ψ, hψ₁, hψ₂⟩ := extend_of_inf q H (Ddec i) (Pmap i) (horn (k + 1) i.castSucc) (Ddec_inf i) φ hφ
        (fun hD => CompFilt.innerLift q (i := i.castSucc) (Fin.lt_def.2 (show (0 : ℕ) < k - j by omega))
          (Fin.lt_def.2 (show k - j < k + 1 by omega)) _ _
          (by rw [Category.assoc, hφ, ← Category.assoc]; rfl))
      have e : Ddec i ⊔ Subcomplex.range (Pmap i) = Ddec.{u} ⟨k - (j + 1), by omega⟩ := by
        rw [Ddec_sup i hi0]; congr 2 <;> simp [i] <;> omega
      refine ⟨Subcomplex.homOfLE e.ge ≫ ψ, ?_, hle.trans (le_sup_left.trans e.le), ?_⟩
      · rw [Category.assoc, hψ₂]; rfl
      · rw [← Category.assoc, Subcomplex.homOfLE_comp, ← Subcomplex.homOfLE_comp hle le_sup_left, Category.assoc,
          hψ₁, hr]
  -- the outer stage `P_0`
  obtain ⟨φ', hφ', hle', hr'⟩ := inner k le_rfl
  have e0 : Dj k = Ddec 0 := by
    change Ddec.{u} (⟨k - k, by omega⟩ : Fin (k + 1)) = Ddec 0
    congr 1; exact Fin.ext (by simp)
  let φ : ((Ddec.{u} (0 : Fin (k + 1)) : (Δ[k] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E :=
    Subcomplex.homOfLE e0.ge ≫ φ'
  have hφ : φ ≫ q = (Ddec 0).ι ≫ H := by rw [Category.assoc, hφ']; rfl
  have hle : bottomSide k ≤ Ddec.{u} 0 := hle'.trans e0.le
  have hr : Subcomplex.homOfLE hle ≫ φ = h := by
    rw [← Category.assoc, Subcomplex.homOfLE_comp]; exact hr'
  have hcc : PrefixSlice.IsCoCartesian q (trackLift hk ≫ h) :=
    PrefixSlice.isCoCartesian_of_inverse q _ g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁
  have hinf0 : Ddec.{u} (0 : Fin (k + 1)) ⊓ Subcomplex.range (Pmap 0) = (horn (k + 1) 0).image (Pmap 0) := by
    have := Ddec_inf.{u} (m := k) 0
    rwa [Fin.castSucc_zero] at this
  obtain ⟨ψ, hψ₁, hψ₂⟩ := extend_of_inf q H (Ddec 0) (Pmap 0) (horn (k + 1) 0)
    hinf0 φ hφ (fun hD => by
      refine (PrefixSlice.isCoCartesian_iff q _).1 hcc (k + 1) (by omega) _ (Pmap 0 ≫ H)
        (by rw [Category.assoc, hφ, ← Category.assoc]; rfl) ?_
      have e : hornEdge (k + 1) (by omega) ≫ Subcomplex.lift ((horn (k + 1) 0).ι ≫ Pmap 0) hD =
          trackLift hk ≫ Subcomplex.homOfLE hle := by
        rw [← cancel_mono (Ddec 0).ι]
        change (hornEdge (k + 1) (by omega) ≫ (horn (k + 1) 0).ι) ≫ Pmap 0 = trackEdge k
        rw [CompFilt.hornEdge_ι', edge_Pmap_zero hk]
      rw [← Category.assoc, e, Category.assoc, hr])
  have htop : Subcomplex.range (𝟙 (Δ[k] ⊗ Δ[1] : SSet.{u})) ≤ Ddec 0 ⊔ Subcomplex.range (Pmap 0) := by
    rw [Ddec_zero_sup]; exact le_top
  refine ⟨Subcomplex.lift (𝟙 _) htop ≫ ψ, ?_, ?_⟩
  · have e : (bottomSide k).ι ≫ Subcomplex.lift (𝟙 _) htop = Subcomplex.homOfLE hle ≫ Subcomplex.homOfLE le_sup_left := by
      rw [← cancel_mono (Ddec 0 ⊔ Subcomplex.range (Pmap 0)).ι]; rfl
    rw [← Category.assoc, e, Category.assoc, hψ₁, hr]
  · rw [Category.assoc, hψ₂, ← Category.assoc]
    exact Category.id_comp H

end Staircase

end StableAdams.SectionedFibrationClassification
