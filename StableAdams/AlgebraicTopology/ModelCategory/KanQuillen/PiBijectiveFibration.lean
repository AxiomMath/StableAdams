module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.WeakHomotopyEquivalence
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The key lemma: a `π`-bijective Kan fibration of Kan complexes is a trivial fibration

For a Kan fibration `p : E ⟶ B` between Kan complexes which is bijective on `π₀` and on every
simplicial homotopy group `KanCx.π` at every vertex (`KanW p`), `p` has the right lifting property
against every boundary inclusion (`rlp_I_of_kanW`).

This is the direction `W ⇒ I.rlp` of J. Riou's `KanComplex.weakEquivalence_iff_of_fibration`
(`TopCatModelCategory/SSet/KanComplexKeyLemma.lean`, pinned `6c0c356`). The proof here avoids
Riou's prism decomposition: a sphere is deformed to a constant one by homotopy extension along
the contraction of `Δ[m]` (and of its last horn) onto the last vertex, and the constant case is a
single horn filling against a `RelStruct₀`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

/-! ### The contraction of `Δ[m]` onto its last vertex -/

/-- `(x, s) ↦ (k ↦ if s k = 1 then last else x k)`. -/
def contractLastHom {m d : ℕ} (x : Fin (d + 1) →o Fin (m + 1)) (s : Fin (d + 1) →o Fin 2) :
    Fin (d + 1) →o Fin (m + 1) :=
  ⟨fun k => if s k = 1 then Fin.last m else x k, by
    intro a b hab
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      have := s.monotone hab
      rw [h1] at this
      exact h2 (le_antisymm (Fin.le_last _) this)
    · exact Fin.le_last _
    · exact x.monotone hab⟩

/-- The contraction `Δ[m] × Δ[1] ⟶ Δ[m]` from the identity to the last vertex. -/
def contractLast (m : ℕ) : Δ[m] ⊗ Δ[1] ⟶ (Δ[m] : SSet.{u}) where
  app _ := TypeCat.ofHom fun z =>
    stdSimplex.objMk (contractLastHom (stdSimplex.asOrderHom z.1) (stdSimplex.asOrderHom z.2))
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma ι₀_contractLast (m : ℕ) : ι₀ ≫ contractLast.{u} m = 𝟙 _ := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro k
  change (if (0 : Fin 2) = 1 then Fin.last m else x k) = x k
  rw [ite_eq_right (by decide)]

@[reassoc]
lemma ι₁_contractLast (m : ℕ) :
    ι₁ ≫ contractLast.{u} m = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last m)) := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro k
  change (if (1 : Fin 2) = 1 then Fin.last m else x k) = Fin.last m
  rw [ite_eq_left rfl]

/-! ### Lifting problems with a fixed top -/

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- Every lifting problem of `∂Δ[n] ⟶ Δ[n]` against `p` with top `t` has a solution. -/
def LiftsFrom {n : ℕ} (t : (∂Δ[n] : SSet.{u}) ⟶ E) : Prop :=
  ∀ b : Δ[n] ⟶ B, (∂Δ[n]).ι ≫ b = t ≫ p → ∃ l : Δ[n] ⟶ E, (∂Δ[n]).ι ≫ l = t ∧ l ≫ p = b

variable {p}

/-- Solvability of lifting problems is invariant under deforming the top (base Kan). -/
lemma liftsFrom_of_homotopy [KanComplex B] [Fibration p] {n : ℕ}
    (H : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ E) (h : LiftsFrom p (ι₁ ≫ H)) :
    LiftsFrom p (ι₀ ≫ H) := by
  intro b hb
  obtain ⟨G, hG₀, hG, -⟩ := homotopy_extension₀ (A := ∂Δ[n]) (terminal.from B) (H ≫ p) b
    (by rw [hb, Category.assoc]) (terminal.from _) (terminal.hom_ext _ _)
    (terminal.hom_ext _ _)
  obtain ⟨l₁, hl₁, hl₁'⟩ := h (ι₁ ≫ G) (by rw [← ι₁_comp_assoc, hG, Category.assoc])
  obtain ⟨ψ, hψ₁, hψ, hψp⟩ := homotopy_extension₁ (A := ∂Δ[n]) p H l₁ hl₁ G hl₁'.symm
    (by rw [hG])
  refine ⟨ι₀ ≫ ψ, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hψ]
  · rw [Category.assoc, hψp, hG₀]

/-- A lifting problem is solved when all problems with that top are. -/
lemma hasLiftingProperty_of_liftsFrom {n : ℕ} (h : ∀ t : (∂Δ[n] : SSet.{u}) ⟶ E, LiftsFrom p t) :
    HasLiftingProperty (∂Δ[n]).ι p where
  sq_hasLift {t b} sq := by
    obtain ⟨l, hl, hl'⟩ := h t b sq.w.symm
    exact ⟨⟨{ l := l, fac_left := hl, fac_right := hl' }⟩⟩

/-- The faces of `δ 1 ≫ φ` for a simplex `φ` with face `0` a pointed simplex and all faces `≥ 2`
constant are constant. -/
lemma δ_one_comp_boundary {n : ℕ} {e : E _⦋0⦌} (φ : Δ[n + 1] ⟶ E) (s : E.PtSimplex n e)
    (h₀ : stdSimplex.δ 0 ≫ φ = s.map)
    (h₂ : ∀ j : Fin (n + 2), 1 < j → stdSimplex.δ j ≫ φ = SSet.const e) :
    (∂Δ[n]).ι ≫ stdSimplex.δ 1 ≫ φ = SSet.const e := by
  obtain _ | n := n
  · exact boundary.hom_ext₀
  · refine boundary.hom_ext fun j => ?_
    rw [boundary.ι_ι_assoc, comp_const]
    by_cases hj : j = 0
    · subst hj
      rw [← Category.assoc, show (stdSimplex.δ (0 : Fin (n + 2)) ≫ stdSimplex.δ (1 : Fin (n + 3)) :
          Δ[n] ⟶ Δ[n + 2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 0 from
          stdSimplex.δ_comp_δ (i := 0) (j := 0) le_rfl, Category.assoc, h₀, PtSimplex.δ_map]
    · rw [← Category.assoc, show (stdSimplex.δ j ≫ stdSimplex.δ (1 : Fin (n + 3)) :
          Δ[n] ⟶ Δ[n + 2]) = stdSimplex.δ 1 ≫ stdSimplex.δ j.succ from
          (stdSimplex.δ_comp_δ (i := 1) (j := j) (Fin.one_le_of_ne_zero hj)).symm,
        Category.assoc, h₂ _ ?_, comp_const]
      rw [Fin.lt_def, Fin.val_succ]
      have := Fin.pos_iff_ne_zero.2 hj
      simp only [Fin.lt_def, Fin.val_zero] at this
      simp only [Fin.val_one]
      omega

/-- **Constant tops**: if every pointed simplex below `p e` is `RelStruct₀`-related to the image of
one above `e`, lifting problems with constant top `e` are solvable. -/
lemma liftsFrom_const [Fibration p] (n : ℕ) (e : E _⦋0⦌)
    (hs : ∀ b : B.PtSimplex n (p.app _ e), ∃ s : E.PtSimplex n e,
      Nonempty (PtSimplex.RelStruct (KanCx.push p rfl s) b 0)) :
    LiftsFrom p (SSet.const e : (∂Δ[n] : SSet.{u}) ⟶ E) := by
  intro b hb
  let b' : B.PtSimplex n (p.app _ e) := { map := b, comm := by rw [hb, const_comp, Subcomplex.ofSimplex_ι, comp_const] }
  obtain ⟨s, ⟨r⟩⟩ := hs b'
  let f : ∀ (j : Fin (n + 2)) (_ : j ≠ 1), Δ[n] ⟶ E := fun j _ =>
    if j = 0 then s.map else SSet.const e
  have hf : horn.IsCompatible f := by
    obtain _ | n := n
    · trivial
    · intro j k hj hk hjk
      have hk0 : k ≠ 0 := Fin.ne_zero_of_lt hjk
      simp only [f, ite_eq_right hk0]
      by_cases hj0 : j = 0
      · simp only [ite_eq_left hj0, PtSimplex.δ_map, comp_const]
      · simp only [ite_eq_right hj0, comp_const]
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p r.map (fun j hj => by
    by_cases hj0 : j = 0
    · subst hj0
      simp only [f, ite_eq_left rfl]
      exact r.δ_castSucc_map.symm
    · simp only [f, ite_eq_right hj0, const_comp]
      refine (r.δ_map_of_gt j ?_).symm
      have : j ≠ 0 := hj0
      have h1 : j ≠ 1 := hj
      rw [Fin.lt_def]
      simp only [Fin.succ_zero_eq_one, Fin.val_one]
      rcases j with ⟨j, hj'⟩
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one] at this h1 ⊢
      omega)
  refine ⟨stdSimplex.δ 1 ≫ φ, δ_one_comp_boundary φ s ?_ ?_, ?_⟩
  · simpa [f] using hφ 0 (by simp)
  · intro j hj
    have h0 : j ≠ 0 := by rintro rfl; simp at hj
    simpa [f, h0] using hφ j hj.ne'
  · rw [Category.assoc, hφp]
    exact r.δ_succ_map

/-- The last vertex of `Δ[n + 1]` lies on the face `0`. -/
lemma δ_zero_app_last (n : ℕ) :
    (stdSimplex.δ (0 : Fin (n + 2))).app _ (stdSimplex.obj₀Equiv.{u}.symm (Fin.last n)) =
      stdSimplex.obj₀Equiv.{u}.symm (Fin.last (n + 1)) := by
  apply SSet.stdSimplex.ext
  intro k
  rfl

/-- **Fillable tops**: a top which extends over `Δ[n + 1]` and is constant on the face `0` is
deformed to a constant one by the contraction onto the last vertex. -/
lemma liftsFrom_of_fill [KanComplex B] [Fibration p] {n : ℕ} (e : E _⦋0⦌)
    (t : (∂Δ[n + 1] : SSet.{u}) ⟶ E) (ht : boundary.ι 0 ≫ t = SSet.const e)
    (hfill : ∀ b : Δ[n + 1] ⟶ B, (∂Δ[n + 1]).ι ≫ b = t ≫ p →
      ∃ w : Δ[n + 1] ⟶ E, (∂Δ[n + 1]).ι ≫ w = t)
    (hconst : LiftsFrom p (SSet.const e : (∂Δ[n + 1] : SSet.{u}) ⟶ E)) :
    LiftsFrom p t := by
  intro b hb
  obtain ⟨w, hw⟩ := hfill b hb
  let H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ E := (∂Δ[n + 1]).ι ▷ Δ[1] ≫ contractLast (n + 1) ≫ w
  have h₀ : ι₀ ≫ H = t := by
    rw [ι₀_comp_assoc, ι₀_contractLast_assoc, hw]
  have hv : w.app _ (stdSimplex.obj₀Equiv.{u}.symm (Fin.last (n + 1))) = e := by
    rw [← δ_zero_app_last]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.{u}.symm (Fin.last n))
    rw [← hw, boundary.ι_ι_assoc] at this
    exact this.trans (by simp)
  have h₁ : ι₁ ≫ H = SSet.const e := by
    rw [ι₁_comp_assoc, ι₁_contractLast_assoc, const_comp, comp_const, hv]
  rw [← h₀] at hb ⊢
  exact liftsFrom_of_homotopy H (by rw [h₁]; exact hconst) b hb

/-! ### Deforming a sphere so that all faces but the last are constant -/

lemma contractLast_mem_horn {n d : ℕ} (x : (Δ[n + 1] : SSet.{u}) _⦋d⦌) (s : (Δ[1] : SSet.{u}) _⦋d⦌)
    (hx : x ∈ (Λ[n + 1, Fin.last _] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _) :
    (contractLast.{u} (n + 1)).app _ (x, s) ∈
      (Λ[n + 1, Fin.last _] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := by
  rw [mem_horn_iff_notMem_range] at hx ⊢
  obtain ⟨j, hj, hjx⟩ := hx
  refine ⟨j, hj, ?_⟩
  rintro ⟨k, hk⟩
  change (if s k = 1 then Fin.last _ else x k) = j at hk
  split_ifs at hk with h
  · exact hj hk.symm
  · exact hjx ⟨k, hk⟩

lemma horn_le_boundary' {n : ℕ} (i : Fin (n + 1)) :
    (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex) ≤ ∂Δ[n] := by
  rintro ⟨d⟩ x hx
  induction d using SimplexCategory.rec with | _ d => ?_
  rw [mem_horn_iff_notMem_range] at hx
  obtain ⟨j, -, hj⟩ := hx
  exact (mem_boundary_iff_notMem_range x).2 ⟨j, hj⟩

/-- The horn `Λ[n + 1, last]` inside `∂Δ[n + 1]`. -/
abbrev hornB (n : ℕ) : (∂Δ[n + 1] : SSet.{u}).Subcomplex :=
  (Λ[n + 1, Fin.last _]).preimage (∂Δ[n + 1]).ι

/-- The contraction of the last horn onto the last vertex, inside the boundary. -/
def hornContract (n : ℕ) : (hornB.{u} n : SSet.{u}) ⊗ Δ[1] ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  Subcomplex.lift (((hornB n).ι ≫ (∂Δ[n + 1]).ι) ▷ Δ[1] ≫ contractLast (n + 1)) (by
    rintro ⟨d⟩ _ ⟨⟨a, s⟩, rfl⟩
    induction d using SimplexCategory.rec with | _ d => ?_
    exact horn_le_boundary' _ _ (contractLast_mem_horn a.1.1 s a.2))

@[reassoc (attr := simp)]
lemma hornContract_ι (n : ℕ) : hornContract.{u} n ≫ (∂Δ[n + 1]).ι =
    ((hornB n).ι ≫ (∂Δ[n + 1]).ι) ▷ Δ[1] ≫ contractLast (n + 1) := rfl

@[reassoc (attr := simp)]
lemma ι₀_hornContract (n : ℕ) : ι₀ ≫ hornContract.{u} n = (hornB n).ι := by
  rw [← cancel_mono (∂Δ[n + 1]).ι, Category.assoc, hornContract_ι, ι₀_comp_assoc,
    ι₀_contractLast, Category.comp_id]

/-- The last vertex, as a vertex of the boundary. -/
def lastB (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), (mem_boundary_iff_notMem_range _).2
    ⟨0, by rintro ⟨k, hk⟩; exact (Fin.last_pos (n := n)).ne' hk⟩⟩

@[reassoc]
lemma ι₁_hornContract (n : ℕ) : ι₁ ≫ hornContract.{u} n = SSet.const (lastB n) := by
  rw [← cancel_mono (∂Δ[n + 1]).ι, Category.assoc, hornContract_ι, ι₁_comp_assoc,
    ι₁_contractLast, comp_const, const_comp]
  rfl

/-- The face `j ≠ last`, as a map into the last horn of the boundary. -/
def faceB {n : ℕ} (j : Fin (n + 2)) (hj : j ≠ Fin.last _) : Δ[n] ⟶ (hornB.{u} n : SSet.{u}) :=
  Subcomplex.lift (boundary.ι j) (by
    rintro ⟨d⟩ _ ⟨y, rfl⟩
    induction d using SimplexCategory.rec with | _ d => ?_
    change (stdSimplex.δ j).app _ y ∈ (Λ[n + 1, Fin.last _]).obj _
    rw [mem_horn_iff_notMem_range]
    exact ⟨j, hj, by rintro ⟨k, hk⟩; exact Fin.succAbove_ne j (y k) hk⟩)

@[reassoc (attr := simp)]
lemma faceB_ι {n : ℕ} (j : Fin (n + 2)) (hj : j ≠ Fin.last _) :
    faceB.{u} j hj ≫ (hornB n).ι = boundary.ι j := rfl

/-- **General tops** reduce to tops whose faces other than the last are constant. -/
lemma liftsFrom_of_faces [KanComplex E] [KanComplex B] [Fibration p] {n : ℕ}
    (hface : ∀ (e : E _⦋0⦌) (t' : (∂Δ[n + 1] : SSet.{u}) ⟶ E),
      (∀ j : Fin (n + 2), j ≠ Fin.last _ → boundary.ι j ≫ t' = SSet.const e) → LiftsFrom p t')
    (t : (∂Δ[n + 1] : SSet.{u}) ⟶ E) : LiftsFrom p t := by
  obtain ⟨φ, hφ₀, hφA, -⟩ := homotopy_extension₀ (A := hornB n) (terminal.from E)
    (hornContract n ≫ t) t (by rw [ι₀_hornContract_assoc]) (terminal.from _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  rw [← hφ₀]
  refine liftsFrom_of_homotopy φ (hface (t.app _ (lastB n)) _ fun j hj => ?_)
  rw [← faceB_ι j hj, Category.assoc, ← ι₁_comp_assoc, hφA, ι₁_hornContract_assoc, const_comp,
    comp_const]

/-! ### Degree zero: `RelStruct₀` and `π₀` -/

section Zero

variable {X : SSet.{u}} {x : X _⦋0⦌}

/-- A vertex as a pointed `0`-simplex (the base point is irrelevant in degree `0`). -/
def pt0 (x : X _⦋0⦌) (a : X _⦋0⦌) : X.PtSimplex 0 x where
  map := yonedaEquiv.symm a
  comm := boundary.hom_ext₀

lemma pt0_yonedaEquiv (f : X.PtSimplex 0 x) : pt0 x (yonedaEquiv f.map) = f := by
  ext : 1
  exact yonedaEquiv.symm_apply_apply _

lemma yonedaEquiv_δ_comp {n : ℕ} (i : Fin (n + 2)) (m : Δ[n + 1] ⟶ X) :
    yonedaEquiv (stdSimplex.δ i ≫ m) = X.δ i (yonedaEquiv m) := by
  rw [← yonedaEquiv.symm_apply_apply m, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma π₀_eq_of_relStruct₀ {f g : X.PtSimplex 0 x} (r : PtSimplex.RelStruct f g 0) :
    π₀.mk (yonedaEquiv f.map) = π₀.mk (yonedaEquiv g.map) := by
  have e := Edge.mk' (yonedaEquiv r.map)
  rw [← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp] at e
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ r.map = f.map := r.δ_castSucc_map
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ r.map = g.map := r.δ_succ_map
  rw [h₀, h₁] at e
  exact (π₀.sound e).symm

variable [KanComplex X]

lemma relStruct₀_pt0_of_eqvGen {a b : X _⦋0⦌} (h : Relation.EqvGen π₀Rel a b) :
    Nonempty (PtSimplex.RelStruct (pt0 x a) (pt0 x b) 0) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    refine ⟨KanCx.Rel.symm
      { map := yonedaEquiv.symm e.edge
        δ_castSucc_map := ?_
        δ_succ_map := ?_
        δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
        δ_map_of_gt := fun j hj => by exfalso; revert hj; fin_cases j <;> decide }⟩
    · change stdSimplex.δ 0 ≫ _ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      rfl
    · change stdSimplex.δ 1 ≫ _ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      rfl
  | refl a => exact ⟨PtSimplex.RelStruct.refl _ 0⟩
  | symm a b _ ih => exact ⟨KanCx.Rel.symm ih.some⟩
  | trans a b c _ _ ih ih' => exact ⟨KanCx.Rel.trans ih.some ih'.some⟩

/-- In a Kan complex, `RelStruct₀` on pointed `0`-simplices is equality in `π₀`. -/
lemma nonempty_relStruct₀_iff_π₀ (f g : X.PtSimplex 0 x) :
    Nonempty (PtSimplex.RelStruct f g 0) ↔
      π₀.mk (yonedaEquiv f.map) = π₀.mk (yonedaEquiv g.map) := by
  refine ⟨fun ⟨r⟩ => π₀_eq_of_relStruct₀ r, fun h => ?_⟩
  rw [← pt0_yonedaEquiv f, ← pt0_yonedaEquiv g]
  exact relStruct₀_pt0_of_eqvGen ((π₀.mk_eq_mk_iff _ _).1 h)

end Zero

/-! ### The key lemma -/

lemma δ_boundary_ι_last {n : ℕ} (k : Fin (n + 2)) :
    stdSimplex.δ k ≫ boundary.ι.{u} (Fin.last (n + 2)) =
      stdSimplex.δ (Fin.last (n + 1)) ≫ boundary.ι k.castSucc := by
  rw [← cancel_mono (∂Δ[n + 2]).ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι,
    ← Fin.succ_last]
  exact stdSimplex.δ_comp_δ (Fin.le_last k)

section Main

variable [KanComplex E] [KanComplex B] [Fibration p]

omit [Fibration p] in
lemma exists_relStruct_of_kanW (hp : KanW p) (n : ℕ) (e : E _⦋0⦌)
    (b : B.PtSimplex n (p.app _ e)) :
    ∃ s : E.PtSimplex n e, Nonempty (PtSimplex.RelStruct (KanCx.push p rfl s) b 0) := by
  obtain _ | n := n
  · obtain ⟨c, hc⟩ := hp.1.2 (π₀.mk (yonedaEquiv b.map))
    obtain ⟨a, rfl⟩ := π₀.mk_surjective c
    refine ⟨pt0 e a, (nonempty_relStruct₀_iff_π₀ _ _).2 ?_⟩
    rw [SSet.mapπ₀_mk] at hc
    rw [← hc, KanCx.push_map, yonedaEquiv_comp]
    change π₀.mk (p.app _ (yonedaEquiv (yonedaEquiv.symm a))) = _
    rw [Equiv.apply_symm_apply]
  · obtain ⟨c, hc⟩ := (hp.2 n e).2 (KanCx.π.mk b)
    obtain ⟨s, rfl⟩ := KanCx.π.mk_surjective c
    exact ⟨s, KanCx.π.mk_eq_mk_iff.1 hc⟩

omit [Fibration p] in
lemma relStruct_of_kanW (hp : KanW p) {n : ℕ} {e : E _⦋0⦌} (u : E.PtSimplex n e)
    (h : Nonempty (PtSimplex.RelStruct
      (RelativeMorphism.const : B.PtSimplex n (p.app _ e)) (KanCx.push p rfl u) 0)) :
    Nonempty (PtSimplex.RelStruct (RelativeMorphism.const : E.PtSimplex n e) u 0) := by
  obtain _ | n := n
  · rw [nonempty_relStruct₀_iff_π₀] at h ⊢
    apply hp.1.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← yonedaEquiv_comp, ← yonedaEquiv_comp]
    simpa only [RelativeMorphism.const_map, const_comp, KanCx.push_map] using h
  · apply KanCx.π.mk_eq_mk_iff.1
    apply (hp.2 n e).1
    rw [KanCx.mapπ_mk, KanCx.mapπ_mk, KanCx.push_const]
    exact KanCx.π.mk_eq_mk_iff.2 h

omit [Fibration p] in
lemma exists_fill_of_kanW (hp : KanW p) {n : ℕ} (e : E _⦋0⦌) (t : (∂Δ[n + 1] : SSet.{u}) ⟶ E)
    (ht : ∀ j : Fin (n + 2), j ≠ Fin.last _ → boundary.ι j ≫ t = SSet.const e)
    (b : Δ[n + 1] ⟶ B) (hb : (∂Δ[n + 1]).ι ≫ b = t ≫ p) :
    ∃ w : Δ[n + 1] ⟶ E, (∂Δ[n + 1]).ι ≫ w = t := by
  let u : E.PtSimplex n e :=
    { map := boundary.ι (Fin.last _) ≫ t
      comm := by
        obtain _ | n := n
        · exact boundary.hom_ext₀
        · refine boundary.hom_ext fun k => ?_
          rw [boundary.ι_ι_assoc, ← Category.assoc, δ_boundary_ι_last, Category.assoc,
            ht _ (Fin.castSucc_lt_last k).ne, comp_const, Subcomplex.ofSimplex_ι, comp_const,
            comp_const] }
  have hbj : ∀ j, stdSimplex.δ j ≫ b = boundary.ι j ≫ t ≫ p := fun j => by
    rw [← boundary.ι_ι_assoc, hb]
  let rB : PtSimplex.RelStruct (RelativeMorphism.const : B.PtSimplex n (p.app _ e))
      (KanCx.push p rfl u) (Fin.last n) :=
    { map := b
      δ_castSucc_map := by
        rw [hbj, ← Category.assoc, ht _ (Fin.castSucc_lt_last _).ne, const_comp]
        rfl
      δ_succ_map := by
        rw [hbj, Fin.succ_last]
        rfl
      δ_map_of_lt j hj := by
        rw [hbj, ← Category.assoc, ht j (hj.trans (Fin.castSucc_lt_last _)).ne, const_comp]
      δ_map_of_gt j hj := absurd hj (by rw [Fin.succ_last]; exact not_lt.2 (Fin.le_last j)) }
  obtain ⟨r⟩ := relStruct_of_kanW hp u ⟨KanCx.Rel.toZero rB⟩
  let r' := KanCx.Rel.ofZero r (Fin.last n)
  refine ⟨r'.map, boundary.hom_ext fun j => ?_⟩
  rw [boundary.ι_ι_assoc]
  by_cases hj : j = Fin.last _
  · subst hj
    rw [← Fin.succ_last, r'.δ_succ_map]
    rfl
  · rw [ht j hj]
    rcases (Fin.le_castSucc_iff.2 (by rw [Fin.succ_last]; exact lt_of_le_of_ne (Fin.le_last j) hj)).lt_or_eq with hj' | hj'
    · exact r'.δ_map_of_lt j hj'
    · rw [hj', r'.δ_castSucc_map]
      rfl

/-- **The key lemma** (direction `W ⇒ I.rlp`): a Kan fibration between Kan complexes which is
bijective on `π₀` and on all simplicial homotopy groups is a trivial fibration. -/
theorem rlp_I_of_kanW (hp : KanW p) : I.rlp p := by
  rintro _ _ _ ⟨n⟩
  apply hasLiftingProperty_of_liftsFrom
  have hconst : ∀ (m : ℕ) (e : E _⦋0⦌), LiftsFrom p (SSet.const e : (∂Δ[m] : SSet.{u}) ⟶ E) :=
    fun m e => liftsFrom_const m e (exists_relStruct_of_kanW hp m e)
  obtain _ | n := n
  · intro t b hb
    obtain ⟨c, -⟩ := hp.1.2 (π₀.mk (yonedaEquiv b))
    obtain ⟨a, -⟩ := π₀.mk_surjective c
    obtain rfl : t = SSet.const a := boundary.hom_ext₀
    exact hconst 0 a b hb
  · exact liftsFrom_of_faces (fun e t' ht' => liftsFrom_of_fill e t'
      (ht' 0 (Fin.last_pos (n := n)).ne) (exists_fill_of_kanW hp e t' ht') (hconst _ e))

end Main

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
