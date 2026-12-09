module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibrationPrism
import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Cancellation
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# CoCartesian edges in the edge-quotient category `h₂E`

Let `p : E ⟶ S` be an inner fibration from a quasicategory and `ε : x → y` a `p`-coCartesian edge
over `β = p ε`. The base `2`-simplex `σ₁ β` has faces `(β, β, s₀(p y))`.

* **`cc_exists`**: every edge `χ : x → z` over `β` factors as `cls ε ≫ cls ψ = cls χ` through a
  vertical edge `ψ : y → z` (over the degenerate `s₀(p y)`), by a relative `Λ[2,0]` lift with first
  edge `ε` over `σ₁ β`.
* **`cc_unique`** (base the nerve of a category): two vertical edges `ψ, ψ' : y → z` with
  `cls ε ≫ cls ψ = cls ε ≫ cls ψ'` have `cls ψ = cls ψ'`. The proof fills a relative `Λ[3,0]` with
  first edge `ε` over `σ₂ σ₁ β` (`StableAdams.PicardGammaSpace.CoCartesianCancellation.three_faces`); the face `d₀` is a
  triangle `(ψ, 1, ψ')`. Two `2`-simplices of a nerve with the same spine are equal (`nerve2_ext`).

These are the existence/uniqueness halves of coCartesian transport of morphisms on `h₂`, the
input for transport of endomorphisms along the fold of the presentation.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice

/-- Two `2`-simplices of a nerve with the same edges `01` and `12` are equal. -/
lemma nerve2_ext {C : Type u} [SmallCategory C] (σ τ : (nerve C) _⦋2⦌)
    (h2 : (nerve C).δ 2 σ = (nerve C).δ 2 τ) (h0 : (nerve C).δ 0 σ = (nerve C).δ 0 τ) : σ = τ :=
  ComposableArrows.ext₂_of_arrow
    (congrArg (fun F : ComposableArrows C 1 => Arrow.mk (F.map' 0 1)) h2)
    (congrArg (fun F : ComposableArrows C 1 => Arrow.mk (F.map' 0 1)) h0)

section Generic

variable {E S : SSet.{u}} [E.Quasicategory] (p : E ⟶ S)

lemma face_σ1_two (s : S _⦋1⦌) : S.δ 2 (S.σ 1 s) = s := by
  change S.map _ (S.map _ s) = s
  rw [mm, show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
    ext j : 3; fin_cases j <;> rfl, op_id, Functor.map_id_apply]

lemma face_σ1_one (s : S _⦋1⦌) : S.δ 1 (S.σ 1 s) = s := by
  change S.map _ (S.map _ s) = s
  rw [mm, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
    ext j : 3; fin_cases j <;> rfl, op_id, Functor.map_id_apply]

lemma face_σ1_zero (s : S _⦋1⦌) : S.δ 0 (S.σ 1 s) = S.σ 0 (S.δ 0 s) := by
  change S.map _ (S.map _ s) = S.map _ (S.map _ s)
  rw [mm, mm]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => S.map φ.op s) (by ext j : 3; fin_cases j <;> rfl)

lemma ye_symm_comp_app {X Y : SSet.{u}} {n : ℕ} (a : X _⦋n⦌) (f : X ⟶ Y) :
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ f) = f.app _ a := by
  rw [ye_comp_app, Equiv.apply_symm_apply]

/-- **CoCartesian factorization on `h₂E`.** -/
theorem cc_exists {x y z : E _⦋0⦌} (ε : E.Edge x y) (hε : IsCoCartesian p (SSet.yonedaEquiv.symm ε.edge))
    (χ : E.Edge x z) (hχ : p.app _ χ.edge = p.app _ ε.edge) :
    ∃ ψ : E.Edge y z, p.app _ ψ.edge = S.σ 0 (p.app _ y) ∧ cls ε ≫ cls ψ = cls χ := by
  let εm := SSet.yonedaEquiv.symm ε.edge
  let χm := SSet.yonedaEquiv.symm χ.edge
  let β := p.app _ ε.edge
  let b : (Δ[2] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm (S.σ 1 β)
  let f : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ E) := fun j _ => if j = 1 then χm else εm
  have hf : horn.IsCompatible f := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    simp only [f]
    change stdSimplex.δ (1 : Fin 2) ≫ χm = stdSimplex.δ (1 : Fin 2) ≫ εm
    apply SSet.yonedaEquiv.injective
    rw [ye_δ, ye_δ]
    exact χ.src_eq.trans ε.src_eq.symm
  have hab : hf.desc ≫ p = (horn 2 0).ι ≫ b := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hf.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j <;> simp at hj
    · change χm ≫ p = stdSimplex.δ 1 ≫ b
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_symm_comp_app]
      change p.app _ χ.edge = S.δ 1 (S.σ 1 β)
      rw [face_σ1_one]; exact hχ
    · change εm ≫ p = stdSimplex.δ 2 ≫ b
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_symm_comp_app]
      change p.app _ ε.edge = S.δ 2 (S.σ 1 β)
      rw [face_σ1_two]
  have hedge : hornEdge 2 (by decide) = horn.ι (0 : Fin 3) 2 (by decide) := by
    rw [← cancel_mono (horn 2 0).ι, horn.ι_ι, hornEdge_ι]
    congr 1
    ext k : 3
    fin_cases k <;> rfl
  obtain ⟨α, hαhorn, hαp⟩ := (isCoCartesian_iff p εm).1 hε 2 (by decide) hf.desc b hab
    (by rw [hedge, hf.ι_desc]; rfl)
  have hα : ∀ j : Fin 3, ∀ hj : j ≠ 0, stdSimplex.δ j ≫ α = f j hj := by
    intro j hj
    rw [← horn.ι_ι 0 j hj, Category.assoc, hαhorn, hf.ι_desc]
  let τ := SSet.yonedaEquiv α
  have t2 : E.δ 2 τ = ε.edge := by
    rw [Core.face_of_map, hα 2 (by decide)]; exact Equiv.apply_symm_apply _ _
  have t1 : E.δ 1 τ = χ.edge := by
    rw [Core.face_of_map, hα 1 (by decide)]; exact Equiv.apply_symm_apply _ _
  have s0 : E.δ 1 (E.δ 0 τ) = y := by
    have hc : E.δ 1 (E.δ 0 τ) = E.δ 0 (E.δ 2 τ) :=
      map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
    rw [hc, t2]; exact ε.tgt_eq
  have s1 : E.δ 0 (E.δ 0 τ) = z := by
    have hc : E.δ 0 (E.δ 0 τ) = E.δ 0 (E.δ 1 τ) :=
      map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
    rw [hc, t1]; exact χ.tgt_eq
  let ψ : E.Edge y z := SSet.Edge.mk (E.δ 0 τ) s0 s1
  have hτp : p.app _ τ = S.σ 1 β := by
    rw [← ye_comp_app, hαp]; exact Equiv.apply_symm_apply _ _
  refine ⟨ψ, ?_, (tri_iff ε ψ χ).1 ⟨SSet.Edge.CompStruct.mk τ t2 rfl t1⟩⟩
  change p.app _ (E.δ 0 τ) = _
  rw [← map_δ, hτp, face_σ1_zero, map_δ, ε.tgt_eq]

end Generic

section Nerve

variable {E : SSet.{u}} [E.Quasicategory] {C : Type u} [SmallCategory C] (p : E ⟶ nerve C)

lemma sd2d0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)).symm
lemma sd0d0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (0 : Fin 3)) (by decide)).symm
lemma sd1d0 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)).symm

lemma face_σ2σ1 {S : SSet.{u}} (k : Fin 4) (hk : k ≠ 0) (s : S _⦋1⦌) :
    S.δ k (S.σ 2 (S.σ 1 s)) = S.σ 1 s := by
  change S.map _ (S.map _ (S.map _ s)) = S.map _ s
  rw [mm, mm]
  refine congrArg (fun φ : ⦋2⦌ ⟶ ⦋1⦌ => S.map φ.op s) ?_
  fin_cases k <;> simp at hk
  all_goals ext i : 3; fin_cases i <;> rfl

lemma face_σ0 {S : SSet.{u}} (v : S _⦋0⦌) : S.δ 0 (S.σ 0 v) = v := by
  change S.map _ (S.map _ v) = v
  rw [mm, show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ by
    ext j : 3; fin_cases j; rfl, op_id, Functor.map_id_apply]

variable [InnerFibration p]

/-- A triangle `(ε, ψ, ·)` over `σ₁ β` for a vertical `ψ`. -/
lemma exists_tri_over {x y z : E _⦋0⦌} (ε : E.Edge x y) (ψ : E.Edge y z)
    (hψ : p.app _ ψ.edge = (nerve C).σ 0 (p.app _ y)) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ E, stdSimplex.δ 2 ≫ τ = SSet.yonedaEquiv.symm ε.edge ∧
      stdSimplex.δ 0 ≫ τ = SSet.yonedaEquiv.symm ψ.edge ∧
      τ ≫ p = SSet.yonedaEquiv.symm ((nerve C).σ 1 (p.app _ ε.edge)) := by
  have := (mem_innerFibrations p) _ ⟨(1 : Fin 3), by decide, by decide⟩
  exact lift₂₁ p _ _
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_δ]
      exact ε.tgt_eq.trans ψ.src_eq.symm) _
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_symm_comp_app]
      exact face_σ1_two _)
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_symm_comp_app]
      change (nerve C).δ 0 ((nerve C).σ 1 (p.app _ ε.edge)) = _
      rw [face_σ1_zero, hψ, map_δ, ε.tgt_eq])

/-- **Uniqueness of coCartesian factorization on `h₂E`** (base a nerve). -/
theorem cc_unique {x y z : E _⦋0⦌} (ε : E.Edge x y)
    (hε : IsCoCartesian p (SSet.yonedaEquiv.symm ε.edge)) (ψ ψ' : E.Edge y z)
    (hψ : p.app _ ψ.edge = (nerve C).σ 0 (p.app _ y))
    (hψ' : p.app _ ψ'.edge = (nerve C).σ 0 (p.app _ y))
    (h : cls ε ≫ cls ψ = cls ε ≫ cls ψ') : cls ψ = cls ψ' := by
  let N := nerve C
  let β := p.app _ ε.edge
  obtain ⟨τ, t2, t0, tp⟩ := exists_tri_over p ε ψ hψ
  obtain ⟨τ', t2', t0', tp'⟩ := exists_tri_over p ε ψ' hψ'
  -- the long edges
  have hcls : ∀ (θ : (Δ[2] : SSet.{u}) ⟶ E) (φ : E.Edge y z)
      (h2 : stdSimplex.δ 2 ≫ θ = SSet.yonedaEquiv.symm ε.edge)
      (h0 : stdSimplex.δ 0 ≫ θ = SSet.yonedaEquiv.symm φ.edge),
      ∃ c : E.Edge x z, c.edge = E.δ 1 (SSet.yonedaEquiv θ) ∧ cls ε ≫ cls φ = cls c := by
    intro θ φ h2 h0
    have e2 : E.δ 2 (SSet.yonedaEquiv θ) = ε.edge := by
      rw [Core.face_of_map, h2]; exact Equiv.apply_symm_apply _ _
    have e0 : E.δ 0 (SSet.yonedaEquiv θ) = φ.edge := by
      rw [Core.face_of_map, h0]; exact Equiv.apply_symm_apply _ _
    have s1 : E.δ 1 (E.δ 1 (SSet.yonedaEquiv θ)) = x := by
      have hc : E.δ 1 (E.δ 1 (SSet.yonedaEquiv θ)) = E.δ 1 (E.δ 2 (SSet.yonedaEquiv θ)) :=
        map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
      rw [hc, e2]; exact ε.src_eq
    have s0 : E.δ 0 (E.δ 1 (SSet.yonedaEquiv θ)) = z := by
      have hc : E.δ 0 (E.δ 1 (SSet.yonedaEquiv θ)) = E.δ 0 (E.δ 0 (SSet.yonedaEquiv θ)) :=
        map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
      rw [hc, e0]; exact φ.tgt_eq
    let c : E.Edge x z := SSet.Edge.mk (E.δ 1 (SSet.yonedaEquiv θ)) s1 s0
    exact ⟨c, rfl, (tri_iff ε φ c).1 ⟨SSet.Edge.CompStruct.mk _ e2 e0 rfl⟩⟩
  obtain ⟨c, hc, hcc⟩ := hcls τ ψ t2 t0
  obtain ⟨c', hc', hcc'⟩ := hcls τ' ψ' t2' t0'
  obtain ⟨κ⟩ := (cls_eq_iff c c').1 (hcc.symm.trans (h.trans hcc'))
  -- the base of `κ`
  have hτp : p.app _ (SSet.yonedaEquiv τ) = N.σ 1 β := by
    rw [← ye_comp_app, tp]; exact Equiv.apply_symm_apply _ _
  have hτp' : p.app _ (SSet.yonedaEquiv τ') = N.σ 1 β := by
    rw [← ye_comp_app, tp']; exact Equiv.apply_symm_apply _ _
  have hzy : p.app _ z = p.app _ y := by
    rw [← ψ.tgt_eq, ← map_δ, hψ, face_σ0]
  have hκp : p.app _ κ.simplex = N.σ 1 β := by
    apply nerve2_ext
    · rw [map_δ, κ.d₂, hc, ← map_δ, hτp, face_σ1_one, face_σ1_two]
    · rw [map_δ, κ.d₀, SSet.Edge.id_edge, face_σ1_zero, map_δ, ε.tgt_eq]
      exact (NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op z).trans
        (congrArg _ hzy)
  -- the relative `Λ[3,0]`
  let T : (Δ[3] : SSet.{u}) ⟶ N := SSet.yonedaEquiv.symm (N.σ 2 (N.σ 1 β))
  have hT : ∀ (k : Fin 4) (hk : k ≠ 0), stdSimplex.δ k ≫ T =
      SSet.yonedaEquiv.symm (N.σ 1 β) := by
    intro k hk
    apply SSet.yonedaEquiv.injective
    rw [ye_δ, Equiv.apply_symm_apply]
    exact face_σ2σ1 k hk β
  have yinj : ∀ {n : ℕ} {f g : (Δ[n] : SSet.{u}) ⟶ E}, SSet.yonedaEquiv f = SSet.yonedaEquiv g → f = g :=
    fun h => SSet.yonedaEquiv.injective h
  obtain ⟨φ, hφ1, hφ2, hφ3, -⟩ := StableAdams.PicardGammaSpace.CoCartesianCancellation.three_faces p
    (SSet.yonedaEquiv.symm κ.simplex) τ' τ
    (by
      apply yinj
      rw [← Core.face_of_map, ← Core.face_of_map, Equiv.apply_symm_apply, κ.d₁, hc'])
    (by
      apply yinj
      rw [← Core.face_of_map, ← Core.face_of_map, Equiv.apply_symm_apply, κ.d₂, hc])
    (by rw [t2', t2]) T
    (by
      rw [hT 1 (by decide)]
      apply SSet.yonedaEquiv.injective
      rw [ye_symm_comp_app, Equiv.apply_symm_apply, hκp])
    (by rw [hT 2 (by decide), tp'])
    (by rw [hT 3 (by decide), tp])
    (by rw [t2]; exact hε)
  -- the face `d₀` is a triangle `(ψ, 1, ψ')`
  let ρ := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ φ)
  have r2 : E.δ 2 ρ = ψ.edge := by
    rw [Core.face_of_map, ← Category.assoc, sd2d0, Category.assoc, hφ3, t0]
    exact Equiv.apply_symm_apply _ _
  have r0 : E.δ 0 ρ = (SSet.Edge.id z).edge := by
    rw [Core.face_of_map, ← Category.assoc, sd0d0, Category.assoc, hφ1, ← Core.face_of_map,
      Equiv.apply_symm_apply, κ.d₀]
  have r1 : E.δ 1 ρ = ψ'.edge := by
    rw [Core.face_of_map, ← Category.assoc, sd1d0, Category.assoc, hφ2, t0']
    exact Equiv.apply_symm_apply _ _
  have := (tri_iff ψ (SSet.Edge.id z) ψ').1 ⟨SSet.Edge.CompStruct.mk ρ r2 r0 r1⟩
  rwa [cls_id, Category.comp_id] at this

/-! ### Vertical endomorphisms and their coCartesian transport -/

lemma face_σ0σ0 {S : SSet.{u}} (k : Fin 3) (v : S _⦋0⦌) : S.δ k (S.σ 0 (S.σ 0 v)) = S.σ 0 v := by
  change S.map _ (S.map _ (S.map _ v)) = S.map _ v
  rw [mm, mm]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op v) (by ext j : 3; exact Subsingleton.elim _ _)

lemma face_σ0_two {S : SSet.{u}} (s : S _⦋1⦌) : S.δ 2 (S.σ 0 s) = S.σ 0 (S.δ 1 s) := by
  change S.map _ (S.map _ s) = S.map _ (S.map _ s)
  rw [mm, mm]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => S.map φ.op s) (by ext j : 3; fin_cases j <;> rfl)

lemma face_σ0_zero {S : SSet.{u}} (s : S _⦋1⦌) : S.δ 0 (S.σ 0 s) = s := by
  change S.map _ (S.map _ s) = s
  rw [mm, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
    ext j : 3; fin_cases j <;> rfl, op_id, Functor.map_id_apply]

lemma face_σ0_one {S : SSet.{u}} (s : S _⦋1⦌) : S.δ 1 (S.σ 0 s) = s := by
  change S.map _ (S.map _ s) = s
  rw [mm, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
    ext j : 3; fin_cases j <;> rfl, op_id, Functor.map_id_apply]

/-- A triangle with prescribed `d₂ = a`, `d₀ = c` over a prescribed base `2`-simplex. -/
lemma exists_tri_base {x y z : E _⦋0⦌} (a : E.Edge x y) (c : E.Edge y z) (b : (nerve C) _⦋2⦌)
    (h2 : (nerve C).δ 2 b = p.app _ a.edge) (h0 : (nerve C).δ 0 b = p.app _ c.edge) :
    ∃ d : E.Edge x z, p.app _ d.edge = (nerve C).δ 1 b ∧ cls a ≫ cls c = cls d := by
  have := (mem_innerFibrations p) _ ⟨(1 : Fin 3), by decide, by decide⟩
  obtain ⟨τ, t2, t0, tp⟩ := lift₂₁ p (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm c.edge)
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_δ]
      exact a.tgt_eq.trans c.src_eq.symm) (SSet.yonedaEquiv.symm b)
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_symm_comp_app]; exact h2)
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_symm_comp_app]; exact h0)
  have e2 : E.δ 2 (SSet.yonedaEquiv τ) = a.edge := by
    rw [Core.face_of_map, t2]; exact Equiv.apply_symm_apply _ _
  have e0 : E.δ 0 (SSet.yonedaEquiv τ) = c.edge := by
    rw [Core.face_of_map, t0]; exact Equiv.apply_symm_apply _ _
  have s1 : E.δ 1 (E.δ 1 (SSet.yonedaEquiv τ)) = x := by
    have hc : E.δ 1 (E.δ 1 (SSet.yonedaEquiv τ)) = E.δ 1 (E.δ 2 (SSet.yonedaEquiv τ)) :=
      map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
    rw [hc, e2]; exact a.src_eq
  have s0 : E.δ 0 (E.δ 1 (SSet.yonedaEquiv τ)) = z := by
    have hc : E.δ 0 (E.δ 1 (SSet.yonedaEquiv τ)) = E.δ 0 (E.δ 0 (SSet.yonedaEquiv τ)) :=
      map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
    rw [hc, e0]; exact c.tgt_eq
  let d : E.Edge x z := SSet.Edge.mk (E.δ 1 (SSet.yonedaEquiv τ)) s1 s0
  refine ⟨d, ?_, (tri_iff a c d).1 ⟨SSet.Edge.CompStruct.mk _ e2 e0 rfl⟩⟩
  change p.app _ (E.δ 1 (SSet.yonedaEquiv τ)) = _
  rw [← map_δ, ← ye_comp_app, tp, Equiv.apply_symm_apply]

/-! ### The fibre `h₂F_s` and vertical endomorphisms -/

variable (s : (nerve C) _⦋0⦌) [(CoCart.fib p s : SSet.{u}).Quasicategory]

lemma c10σ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
  ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _

/-- The fibre inclusion `F_s ⟶ E`. -/
abbrev fibι : (CoCart.fib p s : SSet.{u}) ⟶ E := (CoCart.fib p s).ι

lemma fib_vertex (x : (CoCart.fib p s : SSet.{u}) _⦋0⦌) : p.app _ x.1 = s := by
  have h : p.app _ x.1 = (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s := x.2
  rw [h, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext j : 3; exact Subsingleton.elim _ _,
    op_id, Functor.map_id_apply]

lemma fib_edge (x y : (CoCart.fib p s : SSet.{u}) _⦋0⦌) (f : (CoCart.fib p s : SSet.{u}).Edge x y) :
    p.app _ f.edge.1 = (nerve C).σ 0 s := by
  have h : p.app _ f.edge.1 = (nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s := f.edge.2
  rw [h, c10σ]; rfl

/-- A `2`-simplex of `E` over the degenerate base lies in the fibre. -/
lemma tri_mem_fib (t : E _⦋2⦌) (h2 : (nerve C).δ 2 (p.app _ t) = (nerve C).σ 0 s)
    (h0 : (nerve C).δ 0 (p.app _ t) = (nerve C).σ 0 s) :
    t ∈ (CoCart.fib p s).obj (op ⦋2⦌) := by
  change p.app _ t = (nerve C).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op s
  have hc : (nerve C).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op s = (nerve C).σ 0 ((nerve C).σ 0 s) := by
    change _ = (nerve C).map _ ((nerve C).map _ s)
    rw [mm]
    exact congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => (nerve C).map φ.op s) (by ext j : 3; exact Subsingleton.elim _ _)
  rw [hc]
  apply nerve2_ext
  · rw [h2, face_σ0σ0]
  · rw [h0, face_σ0σ0]

end Nerve

end StableAdams.PicardFundamentalGroup
