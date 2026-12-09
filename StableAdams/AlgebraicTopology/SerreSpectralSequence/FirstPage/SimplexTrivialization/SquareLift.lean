module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.Basic
public import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivialization of a Kan fibration over a standard simplex: the square

On the square `P × [1]_s × [1]_t` prescribe `K(r e, p e, t)` on `s = 0`, `H(e, t)` on `s = 1`
and `r e` on `t = 0`; these lie over `h(p e, t)`. The inclusion of the three edges is the
pushout-product of `∂Δ[1] ↪ Δ[1]` (crossed with `P`) and `{0} ↪ Δ[1]`, so a lift exists
(`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.homotopy_extension₀`). On `t = 1` it is a homotopy over `Δ[a]` from
`rp ≫ incl` to `𝟙 P`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-! ### Maps out of `(S ⊔ T) ⊗ Y` for disjoint subcomplexes -/

section Disjoint

open Classical

variable {X Y Z : SSet.{u}} (S T : X.Subcomplex)
  (hST : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n), x ∈ S.obj n → x ∈ T.obj n → False)
  (f g : X ⊗ Y ⟶ Z)

/-- The map `(S ⊔ T) ⊗ Y ⟶ Z` which is `f` on `S ⊗ Y` and `g` on `T ⊗ Y`, for disjoint
subcomplexes `S` and `T`. -/
noncomputable def disjointDesc : ((S ⊔ T : X.Subcomplex) : SSet.{u}) ⊗ Y ⟶ Z where
  app n := TypeCat.ofHom fun z =>
    if z.1.1 ∈ S.obj n then f.app n (z.1.1, z.2) else g.app n (z.1.1, z.2)
  naturality n m θ := by
    ext z
    change (if X.map θ z.1.1 ∈ S.obj m then f.app m (X.map θ z.1.1, Y.map θ z.2)
        else g.app m (X.map θ z.1.1, Y.map θ z.2)) =
      Z.map θ (if z.1.1 ∈ S.obj n then f.app n (z.1.1, z.2) else g.app n (z.1.1, z.2))
    by_cases hz : z.1.1 ∈ S.obj n
    · rw [ite_eq_left (show X.map θ z.1.1 ∈ S.obj m from S.map θ hz), ite_eq_left hz]
      exact ConcreteCategory.congr_hom (f.naturality θ)
        (show (X ⊗ Y).obj n from (z.1.1, z.2))
    · have hT : z.1.1 ∈ T.obj n := z.1.2.resolve_left hz
      have hz' : X.map θ z.1.1 ∉ S.obj m := fun h => hST _ _ h (T.map θ hT)
      rw [ite_eq_right hz', ite_eq_right hz]
      exact ConcreteCategory.congr_hom (g.naturality θ)
        (show (X ⊗ Y).obj n from (z.1.1, z.2))

@[reassoc (attr := simp)]
lemma homOfLE_left_disjointDesc :
    Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ T) ▷ Y ≫ disjointDesc S T hST f g = S.ι ▷ Y ≫ f := by
  ext n ⟨x, y⟩
  change (if x.1 ∈ S.obj n then _ else _) = _
  rw [ite_eq_left x.2]
  rfl

@[reassoc (attr := simp)]
lemma homOfLE_right_disjointDesc :
    Subcomplex.homOfLE (le_sup_right : T ≤ S ⊔ T) ▷ Y ≫ disjointDesc S T hST f g =
      T.ι ▷ Y ≫ g := by
  ext n ⟨x, y⟩
  change (if x.1 ∈ S.obj n then _ else _) = _
  rw [ite_eq_right (fun h => hST _ _ h x.2)]
  rfl

variable {S T} in
lemma sup_whiskerRight_hom_ext {u v : ((S ⊔ T : X.Subcomplex) : SSet.{u}) ⊗ Y ⟶ Z}
    (hS : Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ T) ▷ Y ≫ u =
      Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ T) ▷ Y ≫ v)
    (hT : Subcomplex.homOfLE (le_sup_right : T ≤ S ⊔ T) ▷ Y ≫ u =
      Subcomplex.homOfLE (le_sup_right : T ≤ S ⊔ T) ▷ Y ≫ v) : u = v := by
  ext n ⟨⟨x, hx⟩, y⟩
  rcases hx with h | h
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hS n)
      (show ((S : SSet.{u}) ⊗ Y).obj n from (⟨x, h⟩, y))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hT n)
      (show ((T : SSet.{u}) ⊗ Y).obj n from (⟨x, h⟩, y))

variable {S T} in
lemma sup_hom_ext {u v : ((S ⊔ T : X.Subcomplex) : SSet.{u}) ⟶ Z}
    (hS : Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ T) ≫ u =
      Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ T) ≫ v)
    (hT : Subcomplex.homOfLE (le_sup_right : T ≤ S ⊔ T) ≫ u =
      Subcomplex.homOfLE (le_sup_right : T ≤ S ⊔ T) ≫ v) : u = v := by
  ext n ⟨x, hx⟩
  rcases hx with h | h
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hS n) ⟨x, h⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hT n) ⟨x, h⟩

end Disjoint

/-! ### The two ends `s = 0`, `s = 1` of `P ⊗ Δ[1]` -/

/-- The vertex `i` of `Δ[1]`. -/
abbrev w (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

lemma fibre_snd_disjoint (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) (x : (X ⊗ Δ[1]).obj n)
    (h0 : x ∈ (fibre (snd X Δ[1]) (w 0)).obj n) (h1 : x ∈ (fibre (snd X Δ[1]) (w 1)).obj n) :
    False := by
  rw [mem_fibre_iff] at h0 h1
  induction n using Opposite.rec with | op n => ?_
  obtain ⟨d⟩ := n
  have e := h0.symm.trans h1
  have e' : ((SSet.const (w 0) : X ⊗ Δ[1] ⟶ Δ[1]).app _ x) 0 =
      ((SSet.const (w 1) : X ⊗ Δ[1] ⟶ Δ[1]).app _ x) 0 := by rw [e]
  change (0 : Fin 2) = 1 at e'
  exact absurd e' (by decide)

variable {P : SSet.{u}} {a : ℕ} (p : P ⟶ Δ[a]) [Fibration p]

/-- `P ⊗ ∂Δ[1] = (P ⊗ {0}) ⊔ (P ⊗ {1})` inside `P ⊗ Δ[1]`. -/
abbrev endsSub (P : SSet.{u}) : (P ⊗ Δ[1]).Subcomplex :=
  fibre (snd P Δ[1]) (w 0) ⊔ fibre (snd P Δ[1]) (w 1)

/-- The prescribed map on the edges `s = 0` (`K(r e, p e, t)`) and `s = 1` (`H(e, t)`). -/
noncomputable def squareEdges : ((endsSub P : (P ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ P :=
  disjointDesc _ _ (fibre_snd_disjoint P) ((fst P Δ[1] ≫ rp p) ▷ Δ[1] ≫ liftK p)
    (fst P Δ[1] ▷ Δ[1] ≫ liftH p)

lemma exists_squareLift : ∃ ψ : (P ⊗ Δ[1]) ⊗ Δ[1] ⟶ P,
    ι₀ ≫ ψ = fst _ _ ≫ retr p ≫ (fib p).ι ∧
    (endsSub P).ι ▷ _ ≫ ψ = squareEdges p ∧
    ψ ≫ p = (fst _ _ ≫ p) ▷ Δ[1] ≫ contractZero a := by
  refine homotopy_extension₀ (A := endsSub P) p (squareEdges p) (fst _ _ ≫ retr p ≫ (fib p).ι)
    ?_ ((fst _ _ ≫ p) ▷ Δ[1] ≫ contractZero a) ?_ ?_
  · apply sup_hom_ext
    · rw [Subcomplex.homOfLE_ι_assoc, ← ι₀_comp_assoc, squareEdges,
        homOfLE_left_disjointDesc, ι₀_comp_assoc, ι₀_comp_assoc, ι₀_liftK]
      simp only [Category.assoc, rp_fst_assoc]
    · rw [Subcomplex.homOfLE_ι_assoc, ← ι₀_comp_assoc, squareEdges,
        homOfLE_right_disjointDesc, ι₀_comp_assoc, ι₀_comp_assoc, retr_ι]
  · rw [ι₀_comp_assoc, ι₀_contractZero, comp_const]
    simp only [Category.assoc, fibre_ι_comp, comp_const]
  · apply sup_whiskerRight_hom_ext
    · rw [← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι, squareEdges,
        homOfLE_left_disjointDesc_assoc, Category.assoc, liftK_comp]
      simp only [comp_whiskerRight, Category.assoc]
      rw [← comp_whiskerRight_assoc (rp p), rp_snd]
    · rw [← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι, squareEdges,
        homOfLE_right_disjointDesc_assoc, Category.assoc, liftH_comp]
      simp only [comp_whiskerRight, Category.assoc]

/-- The lift of the square. -/
noncomputable def squareLift : (P ⊗ Δ[1]) ⊗ Δ[1] ⟶ P := (exists_squareLift p).choose

@[reassoc (attr := simp)]
lemma endsSub_whiskerRight_squareLift :
    (endsSub P).ι ▷ _ ≫ squareLift p = squareEdges p :=
  (exists_squareLift p).choose_spec.2.1

@[reassoc (attr := simp)]
lemma squareLift_comp : squareLift p ≫ p = (fst _ _ ≫ p) ▷ Δ[1] ≫ contractZero a :=
  (exists_squareLift p).choose_spec.2.2

/-- The end `ι₀ : P ⟶ P ⊗ Δ[1]` lands in `P ⊗ {0}`. -/
noncomputable def endLift₀ (P : SSet.{u}) : P ⟶ (fibre (snd P Δ[1]) (w 0) : SSet.{u}) :=
  liftFibre (w 0) ι₀ rfl

/-- The end `ι₁ : P ⟶ P ⊗ Δ[1]` lands in `P ⊗ {1}`. -/
noncomputable def endLift₁ (P : SSet.{u}) : P ⟶ (fibre (snd P Δ[1]) (w 1) : SSet.{u}) :=
  liftFibre (w 1) ι₁ rfl

lemma endLift_zero_ι (P : SSet.{u}) : endLift₀ P ≫ (fibre (snd P Δ[1]) (w 0)).ι = ι₀ := rfl

lemma endLift_one_ι (P : SSet.{u}) : endLift₁ P ≫ (fibre (snd P Δ[1]) (w 1)).ι = ι₁ := rfl

/-- **The homotopy `rp ≫ incl ≃ 𝟙 P`**, `(e, s) ↦ ψ(e, s, 1)`. -/
noncomputable def homotopyRpIncl : SSet.Homotopy (rp p ≫ incl p) (𝟙 P) :=
  mkHomotopy (ι₁ ≫ squareLift p)
    (by
      rw [← endLift_zero_ι, ← Subcomplex.homOfLE_ι (le_sup_left : _ ≤ endsSub P),
        Category.assoc, Category.assoc, ← ι₁_comp_assoc, endsSub_whiskerRight_squareLift,
        ← ι₁_comp_assoc, squareEdges, homOfLE_left_disjointDesc]
      rw [ι₁_comp_assoc, ι₁_comp_assoc, ← Category.assoc (endLift₀ P), endLift_zero_ι]
      simp only [Category.assoc, ι₀_fst_assoc]
      rfl)
    (by
      rw [← endLift_one_ι, ← Subcomplex.homOfLE_ι (le_sup_right : _ ≤ endsSub P),
        Category.assoc, Category.assoc, ← ι₁_comp_assoc, endsSub_whiskerRight_squareLift,
        ← ι₁_comp_assoc, squareEdges, homOfLE_right_disjointDesc]
      rw [ι₁_comp_assoc, ι₁_comp_assoc, ← Category.assoc (endLift₁ P), endLift_one_ι, ι₁_fst_assoc, ι₁_liftH])

@[reassoc (attr := simp)]
lemma homotopyRpIncl_h_comp : (homotopyRpIncl p).h ≫ p = fst _ _ ≫ p := by
  change (ι₁ ≫ squareLift p) ≫ p = _
  rw [Category.assoc, squareLift_comp, ι₁_comp_assoc, ι₁_contractZero, Category.comp_id]

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
