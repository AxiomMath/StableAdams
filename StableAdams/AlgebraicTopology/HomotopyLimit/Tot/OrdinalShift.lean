module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The ordinal shifts `α^±` and the maps `κ_n : Δ[1] ⊗ Δ[n] ⟶ Δ[n+1]`

* `shiftL α : [n+1] ⟶ [m+1]`, `α^+(0) = 0`, `α^+(k+1) = α(k)+1`;
* `shiftR α : [n+1] ⟶ [m+1]`, `α^-(k) = α(k)` for `k ≤ n`, `α^-(n+1) = m+1`.

Both are functorial, with `(δ^i)^+ = δ^{i+1}`, `(σ^i)^+ = σ^{i+1}`, `(δ^i)^- = δ^i`,
`(σ^i)^- = σ^i`. The maps `κL n`, `κR n : Δ[1] ⊗ Δ[n] ⟶ Δ[n+1]` are, on a pair `(t, v)` of
`k`-simplices (monotone maps into `[1]` and `[n]`), the pointwise maps
`κL(0, j) = 0`, `κL(1, j) = j + 1` and `κR(0, j) = j`, `κR(1, j) = n + 1`; they satisfy
`α^± κ_n = κ_m (1 × α)` and the endpoint formulas.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SplitAugmentedTot

open SSet SimplexCategory

/-! ### Shifts -/

/-- `α^+ : [n+1] ⟶ [m+1]`, `0 ↦ 0`, `k + 1 ↦ α(k) + 1`. -/
def shiftL {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : ⦋n + 1⦌ ⟶ ⦋m + 1⦌ :=
  mkHom ⟨fun k => Fin.cases 0 (fun k => (α.toOrderHom k).succ) k, by
    intro a b h
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ b =>
        simpa using α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)⟩

/-- `α^- : [n+1] ⟶ [m+1]`, `k ↦ α(k)` for `k ≤ n`, `n + 1 ↦ m + 1`. -/
def shiftR {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : ⦋n + 1⦌ ⟶ ⦋m + 1⦌ :=
  mkHom ⟨fun k => Fin.lastCases (Fin.last _) (fun k => (α.toOrderHom k).castSucc) k, by
    intro a b h
    induction b using Fin.lastCases with
    | last => simpa using Fin.le_last _
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd h (by simp)
      | cast a =>
        simpa using α.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp h)⟩

@[simp]
lemma shiftL_zero {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : (shiftL α).toOrderHom 0 = 0 := rfl

@[simp]
lemma shiftL_succ {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (k : Fin (n + 1)) :
    (shiftL α).toOrderHom k.succ = (α.toOrderHom k).succ := rfl

@[simp]
lemma shiftR_last {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) :
    (shiftR α).toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1) :=
  Fin.lastCases_last (motive := fun _ => Fin (m + 2)) ..

@[simp]
lemma shiftR_castSucc {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (k : Fin (n + 1)) :
    (shiftR α).toOrderHom k.castSucc = (α.toOrderHom k).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (m + 2)) ..

lemma hom_ext' {n m : ℕ} {f g : ⦋n⦌ ⟶ ⦋m⦌} (h : ∀ k, f.toOrderHom k = g.toOrderHom k) :
    f = g :=
  Hom.ext _ _ (OrderHom.ext _ _ (funext h))

lemma shiftL_id (n : ℕ) : shiftL (𝟙 ⦋n⦌) = 𝟙 _ :=
  hom_ext' fun k => by induction k using Fin.cases <;> simp

lemma shiftL_comp {n m l : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋l⦌) :
    shiftL (α ≫ β) = shiftL α ≫ shiftL β :=
  hom_ext' fun k => by induction k using Fin.cases <;> simp

lemma shiftR_id (n : ℕ) : shiftR (𝟙 ⦋n⦌) = 𝟙 _ :=
  hom_ext' fun k => by induction k using Fin.lastCases <;> simp

lemma shiftR_comp {n m l : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋l⦌) :
    shiftR (α ≫ β) = shiftR α ≫ shiftR β :=
  hom_ext' fun k => by induction k using Fin.lastCases <;> simp

/-- `(δ^i)^+ = δ^{i+1}`. -/
lemma shiftL_δ {n : ℕ} (i : Fin (n + 2)) : shiftL (δ i) = δ i.succ :=
  hom_ext' fun k => by
    induction k using Fin.cases with
    | zero => simp [δ]
    | succ k => simp [δ]

/-- `(σ^i)^+ = σ^{i+1}`. -/
lemma shiftL_σ {n : ℕ} (i : Fin (n + 1)) : shiftL (σ i) = σ i.succ :=
  hom_ext' fun k => by
    induction k using Fin.cases with
    | zero => simp [σ]
    | succ k => simp [σ]

/-- `(δ^i)^- = δ^i`. -/
lemma shiftR_δ {n : ℕ} (i : Fin (n + 2)) : shiftR (δ i) = δ i.castSucc :=
  hom_ext' fun k => by
    induction k using Fin.lastCases with
    | last => simp [δ]
    | cast k => simp [δ]

/-- `(σ^i)^- = σ^i`. -/
lemma shiftR_σ {n : ℕ} (i : Fin (n + 1)) : shiftR (σ i) = σ i.castSucc :=
  hom_ext' fun k => by
    induction k using Fin.lastCases with
    | last => simp [σ]
    | cast k => simp [σ]

/-! ### The maps `κ_n` -/

/-- Pointwise `κL`: `(t, v) ↦ (j ↦ 0 if t j = 0, v j + 1 otherwise)`. -/
def κLfun {k : SimplexCategory} {n : ℕ} (t : k ⟶ ⦋1⦌) (v : k ⟶ ⦋n⦌) : k ⟶ ⦋n + 1⦌ :=
  Hom.mk ⟨fun j => if t.toOrderHom j = 0 then 0 else (v.toOrderHom j).succ, by
    intro a b h
    have ht := t.toOrderHom.monotone h
    have hv := v.toOrderHom.monotone h
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (h2 ▸ ht) (by
        intro h'
        exact h1 (nonpos_iff_eq_zero.mp h'))
    · exact Fin.succ_le_succ_iff.mpr hv⟩

/-- Pointwise `κR`: `(t, v) ↦ (j ↦ v j if t j = 0, n + 1 otherwise)`. -/
def κRfun {k : SimplexCategory} {n : ℕ} (t : k ⟶ ⦋1⦌) (v : k ⟶ ⦋n⦌) : k ⟶ ⦋n + 1⦌ :=
  Hom.mk ⟨fun j => if t.toOrderHom j = 0 then (v.toOrderHom j).castSucc else Fin.last _, by
    intro a b h
    have ht := t.toOrderHom.monotone h
    have hv := v.toOrderHom.monotone h
    dsimp only
    split_ifs with h1 h2 h2
    · exact Fin.castSucc_le_castSucc_iff.mpr hv
    · exact Fin.le_last _
    · exact absurd (h2 ▸ ht) (by
        intro h'
        exact h1 (nonpos_iff_eq_zero.mp h'))
    · exact le_rfl⟩

/-- `κL n : Δ[1] ⊗ Δ[n] ⟶ Δ[n+1]`, `κ(0, k) = 0`, `κ(1, k) = k + 1`, applied pointwise. -/
def κL (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n + 1] where
  app _ := TypeCat.ofHom fun x =>
    stdSimplex.objEquiv.symm (κLfun (stdSimplex.objEquiv x.1) (stdSimplex.objEquiv x.2))
  naturality _ _ _ := rfl

/-- `κR n : Δ[1] ⊗ Δ[n] ⟶ Δ[n+1]`, `κ(0, k) = k`, `κ(1, k) = n + 1`, applied pointwise. -/
def κR (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n + 1] where
  app _ := TypeCat.ofHom fun x =>
    stdSimplex.objEquiv.symm (κRfun (stdSimplex.objEquiv x.1) (stdSimplex.objEquiv x.2))
  naturality _ _ _ := rfl

/-! ### Pointwise evaluation -/

lemma hom_ext_stdSimplex {X : SSet.{u}} {N : ℕ} {f g : X ⟶ Δ[N]}
    (h : ∀ (k : SimplexCategoryᵒᵖ) (x : X.obj k) (j : Fin (k.unop.len + 1)),
      (stdSimplex.objEquiv (f.app k x)).toOrderHom j =
        (stdSimplex.objEquiv (g.app k x)).toOrderHom j) : f = g := by
  refine NatTrans.ext (funext fun k => ?_)
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact stdSimplex.objEquiv.injective (Hom.ext _ _ (OrderHom.ext _ _ (funext (h k x))))

lemma objEquiv_comp_map {X : SSet.{u}} {a b : ℕ} (f : X ⟶ Δ[a]) (β : ⦋a⦌ ⟶ ⦋b⦌)
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) (j : Fin (k.unop.len + 1)) :
    (stdSimplex.objEquiv ((f ≫ stdSimplex.map β).app k x)).toOrderHom j =
      β.toOrderHom ((stdSimplex.objEquiv (f.app k x)).toOrderHom j) := rfl

lemma objEquiv_lift_κL {X : SSet.{u}} {n : ℕ} (a : X ⟶ Δ[1]) (b : X ⟶ Δ[n])
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) (j : Fin (k.unop.len + 1)) :
    (stdSimplex.objEquiv ((lift a b ≫ κL n).app k x)).toOrderHom j =
      if (stdSimplex.objEquiv (a.app k x)).toOrderHom j = 0 then 0
      else ((stdSimplex.objEquiv (b.app k x)).toOrderHom j).succ := rfl

lemma objEquiv_lift_κR {X : SSet.{u}} {n : ℕ} (a : X ⟶ Δ[1]) (b : X ⟶ Δ[n])
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) (j : Fin (k.unop.len + 1)) :
    (stdSimplex.objEquiv ((lift a b ≫ κR n).app k x)).toOrderHom j =
      if (stdSimplex.objEquiv (a.app k x)).toOrderHom j = 0 then
        ((stdSimplex.objEquiv (b.app k x)).toOrderHom j).castSucc
      else Fin.last _ := rfl

lemma objEquiv_const_app {X : SSet.{u}} (e : Fin 2) (k : SimplexCategoryᵒᵖ) (x : X.obj k)
    (j : Fin (k.unop.len + 1)) :
    (stdSimplex.objEquiv ((const (stdSimplex.obj₀Equiv.symm e) : X ⟶ Δ[1]).app k x)).toOrderHom j =
      e := rfl

lemma lift_fst_snd_eq {X Y : SSet.{u}} : lift (fst X Y) (snd X Y) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

lemma κL_shift {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) :
    κL.{u} n ≫ stdSimplex.map (shiftL α) = (Δ[1] ◁ stdSimplex.map α) ≫ κL m := by
  have h1 : (Δ[1] ◁ stdSimplex.map α) ≫ κL.{u} m =
      lift (fst _ _) (snd _ _ ≫ stdSimplex.map α) ≫ κL m := by
    congr 1
  rw [h1, ← Category.id_comp (κL n), ← lift_fst_snd_eq]
  refine hom_ext_stdSimplex fun k x j => ?_
  rw [objEquiv_comp_map, objEquiv_lift_κL, objEquiv_lift_κL, objEquiv_comp_map]
  split_ifs <;> simp

lemma κR_shift {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) :
    κR.{u} n ≫ stdSimplex.map (shiftR α) = (Δ[1] ◁ stdSimplex.map α) ≫ κR m := by
  have h1 : (Δ[1] ◁ stdSimplex.map α) ≫ κR.{u} m =
      lift (fst _ _) (snd _ _ ≫ stdSimplex.map α) ≫ κR m := by
    congr 1
  rw [h1, ← Category.id_comp (κR n), ← lift_fst_snd_eq]
  refine hom_ext_stdSimplex fun k x j => ?_
  rw [objEquiv_comp_map, objEquiv_lift_κR, objEquiv_lift_κR, objEquiv_comp_map]
  split_ifs <;> simp

lemma const_one_κL {X : SSet.{u}} {n : ℕ} (g : X ⟶ Δ[n]) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) g ≫ κL n = g ≫ stdSimplex.map (δ 0) := by
  refine hom_ext_stdSimplex fun k x j => ?_
  rw [objEquiv_lift_κL, objEquiv_comp_map, objEquiv_const_app]
  simp [δ]

lemma const_zero_κL {X : SSet.{u}} {n : ℕ} (g : X ⟶ Δ[n]) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) g ≫ κL n =
      g ≫ stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) := by
  refine hom_ext_stdSimplex fun k x j => ?_
  rw [objEquiv_lift_κL, objEquiv_comp_map, objEquiv_const_app]
  simp

lemma const_zero_κR {X : SSet.{u}} {n : ℕ} (g : X ⟶ Δ[n]) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) g ≫ κR n =
      g ≫ stdSimplex.map (δ (Fin.last (n + 1))) := by
  refine hom_ext_stdSimplex fun k x j => ?_
  rw [objEquiv_lift_κR, objEquiv_comp_map, objEquiv_const_app]
  simp [δ]

lemma const_one_κR {X : SSet.{u}} {n : ℕ} (g : X ⟶ Δ[n]) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) g ≫ κR n =
      g ≫ stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫
        SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) := by
  refine hom_ext_stdSimplex fun k x j => ?_
  rw [objEquiv_lift_κR, objEquiv_comp_map, objEquiv_const_app]
  simp

end StableAdams.ArithmeticFractureSquare.SplitAugmentedTot
