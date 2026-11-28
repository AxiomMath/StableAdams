module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.TwoDimensionalLifting
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.DegenerateSimplices
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Existence of minimal subfibrations

Every Kan fibration `p : E ⟶ B` admits a minimal subfibration `A ⊆ E` onto which `E` deforms by a
fibrewise strong deformation retraction (`exists_minimal`; Goerss–Jardine, *Simplicial Homotopy
Theory*, Prop. I.10.3). Consequently every Kan fibration factors as a trivial fibration followed by
a minimal fibration (`MinimalFibration.factorization`).

Construction.
* In each dimension choose a representative of every class of fibrewise homotopy rel boundary,
  degenerate whenever the class contains a degenerate simplex (`rep`); degenerate simplices are
  their own representatives, since degenerate simplices are determined by their faces.
* `A` consists of the simplices all of whose simplicial operators are representatives
  (`minimalSubcomplex`). Every simplex whose boundary lies in `A` is homotopic rel boundary to a
  simplex of `A` (`exists_rep`).
* The deformation is built over the relative skeleta `skeletonOfMono A.ι d`, attaching all cells of
  dimension `d` at once through Mathlib's pushout `relativeCellComplexOfMono.isPushout`: each cell is
  deformed by homotopy extension and then moved into `A` along a homotopy rel boundary
  (`cell_extension`).
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open CartesianMonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

/-! ### Maps out of a coproduct times `Δ[1]` -/

section Coproduct

variable {ι : Type u} (f : ι → SSet.{u}) {Z : SSet.{u}}

/-- The map `(∐ f) × Δ[1] ⟶ Z` given on each summand. -/
noncomputable def sigmaTensorDesc (g : ∀ c, f c ⊗ Δ[1] ⟶ Z) : (∐ f) ⊗ Δ[1] ⟶ Z :=
  (PreservesCoproduct.iso (tensorRight (Δ[1] : SSet.{u})) f).hom ≫ Sigma.desc g

lemma ι_whiskerRight_eq (c : ι) :
    Sigma.ι f c ▷ (Δ[1] : SSet.{u}) = Sigma.ι (fun j => f j ⊗ Δ[1]) c ≫
      (PreservesCoproduct.iso (tensorRight (Δ[1] : SSet.{u})) f).inv := by
  rw [PreservesCoproduct.iso_inv]
  exact (ι_comp_sigmaComparison (tensorRight (Δ[1] : SSet.{u})) f c).symm

@[reassoc (attr := simp)]
lemma ι_sigmaTensorDesc (g : ∀ c, f c ⊗ Δ[1] ⟶ Z) (c : ι) :
    Sigma.ι f c ▷ (Δ[1] : SSet.{u}) ≫ sigmaTensorDesc f g = g c := by
  rw [ι_whiskerRight_eq, sigmaTensorDesc, Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_desc]

lemma sigmaTensor_hom_ext {φ₁ φ₂ : (∐ f) ⊗ Δ[1] ⟶ Z}
    (h : ∀ c, Sigma.ι f c ▷ (Δ[1] : SSet.{u}) ≫ φ₁ = Sigma.ι f c ▷ (Δ[1] : SSet.{u}) ≫ φ₂) :
    φ₁ = φ₂ := by
  rw [← cancel_epi (PreservesCoproduct.iso (tensorRight (Δ[1] : SSet.{u})) f).inv]
  refine Sigma.hom_ext _ _ fun c => ?_
  have := h c
  rw [ι_whiskerRight_eq, Category.assoc, Category.assoc] at this
  exact this

end Coproduct

variable {E B : SSet.{u}} (p : E ⟶ B)

/-! ### Representatives of fibrewise homotopy classes -/

section Representatives

variable [Fibration p]

/-- Fibrewise homotopy rel boundary, as an equivalence relation on `n`-simplices. -/
def fibSetoid (n : ℕ) : Setoid (E _⦋n⦌) where
  r x y := Nonempty (FibHomotopy p (yonedaEquiv.symm x) (yonedaEquiv.symm y))
  iseqv := ⟨fun _ => ⟨FibHomotopy.refl _⟩, fun ⟨h⟩ => h.symm, fun ⟨h⟩ ⟨h'⟩ => h.trans h'⟩

open Classical in
/-- The chosen representative of a class: degenerate if the class contains a degenerate
simplex. -/
noncomputable def repQ {n : ℕ} (q : Quotient (fibSetoid p n)) : E _⦋n⦌ :=
  if h : ∃ y, y ∈ E.degenerate n ∧ Quotient.mk _ y = q then h.choose else q.out

/-- The chosen representative of the class of a simplex. -/
noncomputable def rep {n : ℕ} (x : E _⦋n⦌) : E _⦋n⦌ := repQ p (Quotient.mk (fibSetoid p n) x)

variable {p}

lemma mk_repQ {n : ℕ} (q : Quotient (fibSetoid p n)) : Quotient.mk _ (repQ p q) = q := by
  unfold repQ
  split_ifs with h
  · exact h.choose_spec.2
  · exact q.out_eq

lemma rel_rep {n : ℕ} (x : E _⦋n⦌) :
    Nonempty (FibHomotopy p (yonedaEquiv.symm x) (yonedaEquiv.symm (rep p x))) :=
  Quotient.exact (mk_repQ (Quotient.mk (fibSetoid p n) x)).symm

lemma rep_eq_of_rel {n : ℕ} {x y : E _⦋n⦌}
    (h : Nonempty (FibHomotopy p (yonedaEquiv.symm x) (yonedaEquiv.symm y))) :
    rep p x = rep p y := by
  unfold rep
  rw [Quotient.sound (s := fibSetoid p n) h]

lemma rep_rep {n : ℕ} (x : E _⦋n⦌) : rep p (rep p x) = rep p x := by
  unfold rep
  rw [mk_repQ]

omit [Fibration p] in
lemma δ_eq_of_fibHomotopy {n : ℕ} {x y : E _⦋n + 1⦌}
    (H : FibHomotopy p (yonedaEquiv.symm x) (yonedaEquiv.symm y)) (k : Fin (n + 2)) :
    E.δ k x = E.δ k y := by
  have := congrArg (boundary.ι k ≫ ·) H.bd_eq
  simp only [boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm] at this
  exact yonedaEquiv.symm.injective this

open Classical in
lemma rep_of_degenerate {n : ℕ} {x : E _⦋n⦌} (hx : x ∈ E.degenerate n) : rep p x = x := by
  have h : ∃ y, y ∈ E.degenerate n ∧ Quotient.mk _ y = Quotient.mk (fibSetoid p n) x :=
    ⟨x, hx, rfl⟩
  have e : rep p x = h.choose := dite_eq_left h
  rw [e]
  obtain ⟨hy, hyx⟩ := h.choose_spec
  cases n with
  | zero => simp at hx
  | succ m =>
    obtain ⟨H⟩ := Quotient.exact hyx
    exact eq_of_degenerate_of_δ_eq hy hx (δ_eq_of_fibHomotopy H)

variable (p)

/-- The minimal subcomplex: simplices all of whose simplicial operators are representatives. -/
def minimalSubcomplex : E.Subcomplex where
  obj d := {x | ∀ (m : ℕ) (θ : ⦋m⦌ ⟶ d.unop), rep p (E.map θ.op x) = E.map θ.op x}
  map {d d'} f x hx m θ := by
    have := hx m (θ ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply, Quiver.Hom.op_unop] at this

variable {p}

lemma rep_of_mem {n : ℕ} {x : E _⦋n⦌} (hx : x ∈ (minimalSubcomplex p).obj _) : rep p x = x := by
  simpa using hx n (𝟙 _)

/-- Every simplex with boundary in the minimal subcomplex is homotopic rel boundary to one in
it. -/
lemma exists_rep {d : ℕ} (z : Δ[d] ⟶ E) (a : (∂Δ[d] : SSet.{u}) ⟶ minimalSubcomplex p)
    (ha : a ≫ (minimalSubcomplex p).ι = (∂Δ[d]).ι ≫ z) :
    ∃ y : Δ[d] ⟶ minimalSubcomplex p, (∂Δ[d]).ι ≫ y = a ∧
      Nonempty (FibHomotopy p z (y ≫ (minimalSubcomplex p).ι)) := by
  set w := rep p (yonedaEquiv z)
  have hzw : Nonempty (FibHomotopy p z (yonedaEquiv.symm w)) := by
    simpa using rel_rep (p := p) (yonedaEquiv z)
  have hbd : (∂Δ[d]).ι ≫ yonedaEquiv.symm w = a ≫ (minimalSubcomplex p).ι := (hzw.some.bd_eq).symm.trans ha.symm
  have hw : w ∈ (minimalSubcomplex p).obj (op ⦋d⦌) := by
    intro m θ
    by_cases hθ : Epi θ
    · by_cases hmd : m = d
      · subst hmd
        rw [SimplexCategory.eq_id_of_epi θ]
        simpa [w] using rep_rep (p := p) (yonedaEquiv z)
      · exact rep_of_degenerate ⟨d, lt_of_le_of_ne (SimplexCategory.le_of_epi θ) (Ne.symm hmd),
          θ, Set.mem_range_self _⟩
    · have hmem : stdSimplex.objEquiv.symm θ ∈ (∂Δ[d]).obj (op ⦋m⦌) := by
        rw [SimplexCategory.epi_iff_surjective] at hθ
        exact hθ
      have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hbd (op ⦋m⦌)) ⟨_, hmem⟩
      have hmemA : E.map θ.op w ∈ (minimalSubcomplex p).obj _ := by
        have : E.map θ.op w = ((minimalSubcomplex p).ι.app _ (a.app _ ⟨_, hmem⟩)) := e₂
        rw [this]
        exact (a.app _ _).2
      exact rep_of_mem hmemA
  have hle : Subcomplex.range (yonedaEquiv.symm w) ≤ minimalSubcomplex p := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
    exact hw
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← cancel_mono (minimalSubcomplex p).ι, Category.assoc, Subcomplex.lift_ι, hbd]
  · rwa [Subcomplex.lift_ι]

end Representatives

/-! ### Deforming one cell into the minimal subcomplex -/

/-- Given a homotopy on the boundary of `x` ending in `A`, extend it to a fibrewise homotopy of `x`
ending in `A`, using that every simplex with boundary in `A` is homotopic rel boundary to one in
`A`. -/
lemma cell_extension [Fibration p] (A : E.Subcomplex)
    (hrep : ∀ {d : ℕ} (z : Δ[d] ⟶ E) (a : (∂Δ[d] : SSet.{u}) ⟶ A),
      a ≫ A.ι = (∂Δ[d]).ι ≫ z → ∃ y : Δ[d] ⟶ A, (∂Δ[d]).ι ≫ y = a ∧
        Nonempty (FibHomotopy p z (y ≫ A.ι)))
    {d : ℕ} (x : Δ[d] ⟶ E) (hb : (∂Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ E) (a : (∂Δ[d] : SSet.{u}) ⟶ A)
    (hb₀ : ι₀ ≫ hb = (∂Δ[d]).ι ≫ x) (hb₁ : ι₁ ≫ hb = a ≫ A.ι)
    (hbp : hb ≫ p = fst _ _ ≫ (∂Δ[d]).ι ≫ x ≫ p) :
    ∃ (G : Δ[d] ⊗ Δ[1] ⟶ E) (y : Δ[d] ⟶ A), (∂Δ[d]).ι ≫ y = a ∧ (∂Δ[d]).ι ▷ Δ[1] ≫ G = hb ∧
      ι₀ ≫ G = x ∧ ι₁ ≫ G = y ≫ A.ι ∧ G ≫ p = fst _ _ ≫ x ≫ p := by
  obtain ⟨ψ, hψ₀, hψ, hψp⟩ := homotopy_extension₀ (A := ∂Δ[d]) p hb x hb₀.symm
    (fst _ _ ≫ x ≫ p) (by rw [ι₀_fst_assoc]) (by rw [whiskerRight_fst_assoc, hbp])
  have ha : a ≫ A.ι = (∂Δ[d]).ι ≫ ι₁ ≫ ψ := by rw [← hb₁, ← hψ, ι₁_comp_assoc]
  obtain ⟨y, hy, ⟨K⟩⟩ := hrep (ι₁ ≫ ψ) a ha
  have hzp : (ι₁ ≫ ψ) ≫ p = x ≫ p := by rw [Category.assoc, hψp, ι₁_fst_assoc]
  obtain ⟨Φ, h01, h12, hS, hΦp⟩ := lift_horn₂₁ p ∂Δ[d] ψ K.h K.h₀.symm
    ((∂Δ[d] : SSet.{u}) ◁ stdSimplex.σ (1 : Fin 2) ≫ hb)
    (by rw [← whiskerLeft_comp_assoc, δ₂_σ₁, whiskerLeft_id, Category.id_comp, hψ])
    (by rw [K.rel, ← whiskerLeft_comp_assoc, δ₀_σ₁, whiskerLeft_const_comp, ← ι₁_eq_vtx, ← hψ,
      ι₁_comp_assoc])
    (fst _ _ ≫ x ≫ p) (by rw [whiskerLeft_fst_assoc, hψp])
    (by rw [whiskerLeft_fst_assoc, K.hp, hzp])
    (by rw [whiskerRight_fst_assoc, Category.assoc, hbp, whiskerLeft_fst_assoc])
  refine ⟨Δ[d] ◁ stdSimplex.δ (1 : Fin 3) ≫ Φ, y, hy, ?_, ?_, ?_, ?_⟩
  · rw [← whisker_exchange_assoc, hS, ← whiskerLeft_comp_assoc, δ₁_σ₁, whiskerLeft_id,
      Category.id_comp]
  · rw [ι₀_δ₁_assoc, ← ι₀_δ₂_assoc, h01, hψ₀]
  · rw [ι₁_δ₁_assoc, ← ι₁_δ₀_assoc, h12, K.h₁]
  · rw [Category.assoc, hΦp, whiskerLeft_fst_assoc]

/-! ### The deformation over the relative skeleta -/

section Construction

variable [Fibration p] (A : E.Subcomplex)

lemma le_skeletonOfMono (d : ℕ) : A ≤ skeletonOfMono A.ι d := by
  have h := (skeletonOfMono A.ι).monotone (Nat.zero_le d)
  rw [skeletonOfMono_zero] at h
  refine le_trans ?_ h
  intro _ x hx
  exact ⟨⟨x, hx⟩, rfl⟩

lemma skeletonOfMono_zero_le : skeletonOfMono A.ι 0 ≤ A := by
  rw [skeletonOfMono_zero]
  rintro _ _ ⟨a, rfl⟩
  exact a.2

/-- A fibrewise deformation of the relative `d`-skeleton of `A ⊆ E` into `A`, constant on `A`. -/
structure Stage (d : ℕ) where
  /-- the homotopy -/
  H : (skeletonOfMono A.ι d : SSet.{u}) ⊗ Δ[1] ⟶ E
  /-- its end, landing in `A` -/
  ρ : (skeletonOfMono A.ι d : SSet.{u}) ⟶ A
  h₀ : ι₀ ≫ H = (skeletonOfMono A.ι d).ι
  h₁ : ι₁ ≫ H = ρ ≫ A.ι
  hp : H ≫ p = fst _ _ ≫ (skeletonOfMono A.ι d).ι ≫ p
  hA : Subcomplex.homOfLE (le_skeletonOfMono A d) ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι

/-- The constant deformation of `A` itself. -/
noncomputable def stage₀ : Stage p A 0 where
  H := fst _ _ ≫ (skeletonOfMono A.ι 0).ι
  ρ := Subcomplex.homOfLE (skeletonOfMono_zero_le A)
  h₀ := ι₀_fst_assoc _ _
  h₁ := by rw [ι₁_fst_assoc, Subcomplex.homOfLE_ι]
  hp := Category.assoc _ _ _
  hA := by rw [whiskerRight_fst_assoc, Subcomplex.homOfLE_ι]

variable {A}
variable (hrep : ∀ {d : ℕ} (z : Δ[d] ⟶ E) (a : (∂Δ[d] : SSet.{u}) ⟶ A),
      a ≫ A.ι = (∂Δ[d]).ι ≫ z → ∃ y : Δ[d] ⟶ A, (∂Δ[d]).ι ≫ y = a ∧
        Nonempty (FibHomotopy p z (y ≫ A.ι)))

include hrep in
open relativeCellComplexOfMono in
/-- Extending a deformation over the cells of dimension `d`. -/
lemma exists_stage_succ {d : ℕ} (S : Stage p A d) :
    ∃ S' : Stage p A (d + 1), relativeCellComplexOfMono.r A.ι d ▷ Δ[1] ≫ S'.H = S.H ∧
      relativeCellComplexOfMono.r A.ι d ≫ S'.ρ = S.ρ := by
  have hcell : ∀ c : Cell A.ι d, ∃ (G : Δ[d] ⊗ Δ[1] ⟶ E) (y : Δ[d] ⟶ A),
      (∂Δ[d]).ι ≫ y = c.ιSigmaBoundary ≫ t A.ι d ≫ S.ρ ∧
      (∂Δ[d]).ι ▷ Δ[1] ≫ G = (c.ιSigmaBoundary ≫ t A.ι d) ▷ Δ[1] ≫ S.H ∧
      ι₀ ≫ G = c.map ∧ ι₁ ≫ G = y ≫ A.ι ∧ G ≫ p = fst _ _ ≫ c.map ≫ p := fun c => by
    have htc : (c.ιSigmaBoundary ≫ t A.ι d) ≫ (skeletonOfMono A.ι d).ι = (∂Δ[d]).ι ≫ c.map := by
      rw [Category.assoc, Cell.ι_t_ι_eq_ι_l_b_ι, Cell.ι_b_ι]
    exact cell_extension p A hrep c.map _ _
      (by rw [ι₀_comp_assoc, S.h₀, htc])
      (by rw [ι₁_comp_assoc, S.h₁]; simp only [Category.assoc])
      (by rw [Category.assoc, S.hp, whiskerRight_fst_assoc, ← Category.assoc _ _ p, htc,
        Category.assoc])
  choose G y hy hG hG₀ hG₁ hGp using hcell
  obtain ⟨Gσ, hGσ⟩ : ∃ Gσ : sigmaStdSimplex A.ι d ⊗ Δ[1] ⟶ E,
      ∀ c, c.ιSigmaStdSimplex ▷ Δ[1] ≫ Gσ = G c := ⟨_, ι_sigmaTensorDesc _ G⟩
  obtain ⟨yσ, hyσ⟩ : ∃ yσ : sigmaStdSimplex A.ι d ⟶ A, ∀ c, c.ιSigmaStdSimplex ≫ yσ = y c :=
    ⟨Sigma.desc y, fun c => Sigma.ι_desc _ _⟩
  have P : IsPushout (t A.ι d ▷ (Δ[1] : SSet.{u})) (l A.ι d ▷ (Δ[1] : SSet.{u}))
      (relativeCellComplexOfMono.r A.ι d ▷ (Δ[1] : SSet.{u})) (b A.ι d ▷ (Δ[1] : SSet.{u})) :=
    (isPushout A.ι d).map (tensorRight (Δ[1] : SSet.{u}))
  have wH : t A.ι d ▷ Δ[1] ≫ S.H = l A.ι d ▷ Δ[1] ≫ Gσ := by
    refine sigmaTensor_hom_ext (fun _ : Cell A.ι d => (∂Δ[d] : SSet.{u})) fun c => ?_
    rw [← comp_whiskerRight_assoc, ← hG c, ← comp_whiskerRight_assoc, Cell.ι_l,
      comp_whiskerRight_assoc, hGσ c]
  have wρ : t A.ι d ≫ S.ρ = l A.ι d ≫ yσ := by
    refine Sigma.hom_ext _ _ fun c => ?_
    rw [Cell.ι_l_assoc, hyσ c, hy c]
  let H' := P.desc S.H Gσ wH
  let ρ' := (isPushout A.ι d).desc S.ρ yσ wρ
  have hH'r : relativeCellComplexOfMono.r A.ι d ▷ Δ[1] ≫ H' = S.H := P.inl_desc _ _ _
  have hH'b : b A.ι d ▷ Δ[1] ≫ H' = Gσ := P.inr_desc _ _ _
  have hρ'r : relativeCellComplexOfMono.r A.ι d ≫ ρ' = S.ρ := (isPushout A.ι d).inl_desc _ _ _
  have hρ'b : b A.ι d ≫ ρ' = yσ := (isPushout A.ι d).inr_desc _ _ _
  refine ⟨{ H := H', ρ := ρ', h₀ := ?_, h₁ := ?_, hp := ?_, hA := ?_ }, hH'r, hρ'r⟩
  · refine (isPushout A.ι d).hom_ext ?_ (Sigma.hom_ext _ _ fun c => ?_)
    · rw [← ι₀_comp_assoc, hH'r, S.h₀, Subcomplex.homOfLE_ι]
    · rw [← ι₀_comp_assoc, ← ι₀_comp_assoc, hH'b, hGσ c, hG₀ c, Cell.ι_b_ι]
  · refine (isPushout A.ι d).hom_ext ?_ (Sigma.hom_ext _ _ fun c => ?_)
    · rw [← ι₁_comp_assoc, hH'r, S.h₁, reassoc_of% hρ'r]
    · rw [← ι₁_comp_assoc, ← ι₁_comp_assoc, hH'b, hGσ c, hG₁ c, reassoc_of% hρ'b,
        reassoc_of% hyσ c]
  · refine P.hom_ext ?_ (sigmaTensor_hom_ext (fun _ : Cell A.ι d => (Δ[d] : SSet.{u}))
      fun c => ?_)
    · rw [reassoc_of% hH'r, S.hp, whiskerRight_fst_assoc, Subcomplex.homOfLE_ι_assoc]
    · rw [reassoc_of% hH'b, reassoc_of% hGσ c, hGp c, ← comp_whiskerRight_assoc,
        whiskerRight_fst_assoc, Category.assoc, Cell.ι_b_ι_assoc]
  · have : Subcomplex.homOfLE (le_skeletonOfMono A (d + 1)) =
        Subcomplex.homOfLE (le_skeletonOfMono A d) ≫ relativeCellComplexOfMono.r A.ι d :=
      (Subcomplex.homOfLE_comp _ _).symm
    rw [this, comp_whiskerRight_assoc, hH'r, S.hA]

/-- The deformations of all relative skeleta, each extending the previous one. -/
noncomputable def stages (d : ℕ) : Stage p A d :=
  Nat.rec (motive := fun d => Stage p A d) (stage₀ p A)
    (fun _ S => (exists_stage_succ p hrep S).choose) d

lemma stages_succ (d : ℕ) :
    relativeCellComplexOfMono.r A.ι d ▷ Δ[1] ≫ (stages p hrep (d + 1)).H = (stages p hrep d).H ∧
      relativeCellComplexOfMono.r A.ι d ≫ (stages p hrep (d + 1)).ρ = (stages p hrep d).ρ :=
  (exists_stage_succ p hrep (stages p hrep d)).choose_spec

lemma stages_mono {d d' : ℕ} (h : d ≤ d') :
    Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone h) ▷ Δ[1] ≫ (stages p hrep d').H =
        (stages p hrep d).H ∧
      Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone h) ≫ (stages p hrep d').ρ =
        (stages p hrep d).ρ := by
  induction d', h using Nat.le_induction with
  | base => exact ⟨by rw [Subcomplex.homOfLE_refl, id_whiskerRight, Category.id_comp],
      by rw [Subcomplex.homOfLE_refl, Category.id_comp]⟩
  | succ n hn ih =>
    have e : Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone (hn.trans n.le_succ)) =
        Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone hn) ≫
          relativeCellComplexOfMono.r A.ι n := (Subcomplex.homOfLE_comp _ _).symm
    rw [e, comp_whiskerRight_assoc, (stages_succ p hrep n).1, ih.1, Category.assoc,
      (stages_succ p hrep n).2, ih.2]
    exact ⟨rfl, rfl⟩

/-- The cocone on the relative skeleta times `Δ[1]` given by the deformations. -/
noncomputable def coconeH :
    Cocone ((relativeCellComplexOfMono A.ι).F ⋙ tensorRight (Δ[1] : SSet.{u})) where
  pt := E
  ι :=
    { app := fun d => (stages p hrep d).H
      naturality := fun d d' f => by
        exact (stages_mono p hrep (leOfHom f)).1.trans (Category.comp_id _).symm }

/-- The cocone on the relative skeleta given by the ends of the deformations. -/
noncomputable def coconeρ : Cocone (relativeCellComplexOfMono A.ι).F where
  pt := A
  ι :=
    { app := fun d => (stages p hrep d).ρ
      naturality := fun d d' f => by
        exact (stages_mono p hrep (leOfHom f)).2.trans (Category.comp_id _).symm }

/-- The glued deformation. -/
noncomputable def deformation : E ⊗ Δ[1] ⟶ E :=
  (isColimitOfPreserves (tensorRight (Δ[1] : SSet.{u}))
    (relativeCellComplexOfMono A.ι).isColimit).desc (coconeH p hrep)

/-- The glued retraction. -/
noncomputable def retraction : E ⟶ A :=
  (relativeCellComplexOfMono A.ι).isColimit.desc (coconeρ p hrep)

@[reassoc]
lemma ι_deformation (d : ℕ) :
    (skeletonOfMono A.ι d).ι ▷ Δ[1] ≫ deformation p hrep = (stages p hrep d).H :=
  (isColimitOfPreserves (tensorRight (Δ[1] : SSet.{u}))
    (relativeCellComplexOfMono A.ι).isColimit).fac (coconeH p hrep) d

@[reassoc]
lemma ι_retraction (d : ℕ) :
    (skeletonOfMono A.ι d).ι ≫ retraction p hrep = (stages p hrep d).ρ :=
  (relativeCellComplexOfMono A.ι).isColimit.fac (coconeρ p hrep) d

omit [Fibration p] in
lemma hom_ext_skeletonOfMono {Z : SSet.{u}} {f g : E ⟶ Z}
    (h : ∀ d, (skeletonOfMono A.ι d).ι ≫ f = (skeletonOfMono A.ι d).ι ≫ g) : f = g :=
  (relativeCellComplexOfMono A.ι).isColimit.hom_ext h

omit [Fibration p] in
lemma hom_ext_skeletonOfMono₁ {Z : SSet.{u}} {f g : E ⊗ Δ[1] ⟶ Z}
    (h : ∀ d, (skeletonOfMono A.ι d).ι ▷ Δ[1] ≫ f = (skeletonOfMono A.ι d).ι ▷ Δ[1] ≫ g) :
    f = g :=
  (isColimitOfPreserves (tensorRight (Δ[1] : SSet.{u}))
    (relativeCellComplexOfMono A.ι).isColimit).hom_ext h

include hrep in
/-- A subcomplex `A` in which every simplex with boundary in `A` has a representative rel
boundary is a fibrewise strong deformation retract of `E`. -/
theorem exists_deformation :
    ∃ (r : E ⟶ A) (H : E ⊗ Δ[1] ⟶ E), A.ι ≫ r = 𝟙 _ ∧ r ≫ A.ι ≫ p = p ∧ ι₀ ≫ H = 𝟙 _ ∧
      ι₁ ≫ H = r ≫ A.ι ∧ H ≫ p = fst _ _ ≫ p ∧ A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι := by
  have hH₀ : ι₀ ≫ deformation p hrep = 𝟙 _ := hom_ext_skeletonOfMono fun d => by
    rw [← ι₀_comp_assoc, ι_deformation, (stages p hrep d).h₀, Category.comp_id]
  have hH₁ : ι₁ ≫ deformation p hrep = retraction p hrep ≫ A.ι :=
    hom_ext_skeletonOfMono fun d => by
      rw [← ι₁_comp_assoc, ι_deformation, (stages p hrep d).h₁, ι_retraction_assoc]
  have hHp : deformation p hrep ≫ p = fst _ _ ≫ p := hom_ext_skeletonOfMono₁ fun d => by
    rw [ι_deformation_assoc, (stages p hrep d).hp, whiskerRight_fst_assoc]
  have hHA : A.ι ▷ Δ[1] ≫ deformation p hrep = fst _ _ ≫ A.ι := by
    rw [← Subcomplex.homOfLE_ι (le_skeletonOfMono A 0), comp_whiskerRight_assoc,
      ι_deformation, (stages p hrep 0).hA, Subcomplex.homOfLE_ι]
  refine ⟨retraction p hrep, deformation p hrep, ?_, ?_, hH₀, hH₁, hHp, hHA⟩
  · rw [← cancel_mono A.ι, Category.assoc, ← hH₁, ← ι₁_comp_assoc, hHA, ι₁_fst_assoc,
      Category.id_comp]
  · rw [← Category.assoc, ← hH₁, Category.assoc, hHp, ι₁_fst_assoc]

end Construction

/-! ### Minimal subfibrations -/

/-- A retract of a Kan fibration over `B` is a Kan fibration. -/
lemma fibration_of_retraction [Fibration p] (A : E.Subcomplex) (r : E ⟶ A) (hr : A.ι ≫ r = 𝟙 _)
    (hrp : r ≫ A.ι ≫ p = p) : Fibration (A.ι ≫ p) := by
  have h := (modelCategoryQuillen.fibration_iff p).1 inferInstance
  refine (modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_retract
    { i := Arrow.homMk A.ι (𝟙 B) (by simp)
      r := Arrow.homMk r (𝟙 B) (by simp [hrp])
      retract := by ext <;> simp [hr] } h)

lemma minimal_of_fibration [Fibration p] (hfib : Fibration ((minimalSubcomplex p).ι ≫ p)) :
    MinimalFibration ((minimalSubcomplex p).ι ≫ p) where
  fibration := hfib
  eq_of_fibHomotopy := fun {n x y} ⟨H⟩ => by
    have H' := H.map (minimalSubcomplex p).ι (𝟙 B) (by rw [Category.comp_id])
    rw [← cancel_mono (minimalSubcomplex p).ι]
    have hx : yonedaEquiv (x ≫ (minimalSubcomplex p).ι) ∈ (minimalSubcomplex p).obj _ :=
      (yonedaEquiv x).2
    have hy : yonedaEquiv (y ≫ (minimalSubcomplex p).ι) ∈ (minimalSubcomplex p).obj _ :=
      (yonedaEquiv y).2
    have hrel : Nonempty (FibHomotopy p
        (yonedaEquiv.symm (yonedaEquiv (x ≫ (minimalSubcomplex p).ι)))
        (yonedaEquiv.symm (yonedaEquiv (y ≫ (minimalSubcomplex p).ι)))) := by
      simpa using ⟨H'⟩
    exact yonedaEquiv.injective
      ((rep_of_mem hx).symm.trans ((rep_eq_of_rel hrel).trans (rep_of_mem hy)))

/-- **(M1) Existence of minimal subfibrations** (Goerss–Jardine, Prop. I.10.3): a Kan fibration
`p` has a minimal subfibration `A ⊆ E` which is a fibrewise strong deformation retract of `E`. -/
theorem exists_minimal [Fibration p] :
    ∃ (A : E.Subcomplex) (r : E ⟶ (A : SSet.{u})), A.ι ≫ r = 𝟙 _ ∧ r ≫ A.ι ≫ p = p ∧
      MinimalFibration (A.ι ≫ p) ∧ ∃ H : E ⊗ Δ[1] ⟶ E, ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = r ≫ A.ι ∧
        H ≫ p = CartesianMonoidalCategory.fst _ _ ≫ p ∧
        A.ι ▷ Δ[1] ≫ H = CartesianMonoidalCategory.fst _ _ ≫ A.ι := by
  obtain ⟨r, H, hr, hrp, h₀, h₁, hp, hA⟩ :=
    exists_deformation p (A := minimalSubcomplex p) (fun z a ha => exists_rep z a ha)
  exact ⟨minimalSubcomplex p, r, hr, hrp,
    minimal_of_fibration p (fibration_of_retraction p _ r hr hrp), H, h₀, h₁, hp, hA⟩

/-- **(M2′)** Every Kan fibration factors as a trivial fibration followed by a minimal
fibration. -/
theorem MinimalFibration.factorization [Fibration p] :
    ∃ (E' : SSet.{u}) (r : E ⟶ E') (p' : E' ⟶ B), r ≫ p' = p ∧ MinimalFibration p' ∧
      I.rlp r := by
  obtain ⟨A, r, hr, hrp, hmin, H, h₀, h₁, hp, -⟩ := exists_minimal p
  exact ⟨A, r, A.ι ≫ p, hrp, hmin,
    rlp_I_of_minimal_retraction p A r hr hrp hmin H h₀ h₁ hp⟩

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
