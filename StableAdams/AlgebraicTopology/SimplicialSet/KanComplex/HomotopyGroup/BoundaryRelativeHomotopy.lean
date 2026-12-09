module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Pointed simplices: `RelStruct₀` versus homotopies relative to the boundary

For a Kan complex `X`, two pointed simplices `p q : X.PtSimplex n x` are related by `RelStruct₀`
if and only if they are homotopic relative to `∂Δ[n]` in the sense of Mathlib's
`SSet.RelativeMorphism.Homotopy` (`relStruct₀OfHomotopy`, `homotopyOfRelStruct₀`). Hence this
project's `KanCx.π X n x` (quotient by `RelStruct₀`) is naturally equivalent to Riou's convention,
the type `RelativeMorphism.HomotopyClass (∂Δ[n]) (ofSimplex x) _` of homotopy classes relative to
the boundary (`piHomotopyEquiv`, natural for postcomposition: `piHomotopyEquiv_naturality`).

The homotopy-to-relation direction cuts the prism `Δ[n] ⊗ Δ[1]` into its `n + 1` nondegenerate
`(n+1)`-simplices `ιP i` (consecutive `RelStruct · · i` between the staircase simplices `cP j`),
as in J. Riou, `TopCatModelCategory/SSet/PtSimplex.lean` (`Homotopy.relStruct₀`, Apache-2.0,
commit `6c0c356`); the converse uses the prism collapse `Φ : Δ[n] ⊗ Δ[1] ⟶ Δ[n+1]` induced by the
monotone map `[n] × [1] → [n+1]` (instead of Riou's gluing of prism simplices).
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory
namespace PrismRel
open SSet
variable {n : ℕ}

/-- The vertex map `[n] × [1] → [n+1]`. -/
def φv (n : ℕ) (a : Fin (n + 1) × Fin 2) : Fin (n + 2) :=
  if a.2 = 1 ∧ a.1 = Fin.last n then Fin.last (n + 1) else a.1.castSucc

lemma φv_mono (n : ℕ) : Monotone (φv n) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
  simp only at ha hb
  unfold φv
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; obtain ⟨rfl, rfl⟩ := h1
    apply h2
    refine ⟨?_, le_antisymm (Fin.le_last _) ha⟩
    exact le_antisymm (Fin.le_last _) hb
  · exact Fin.le_last _
  · exact Fin.castSucc_le_castSucc_iff.2 ha

/-- The prism collapse `Δ[n] ⊗ Δ[1] ⟶ Δ[n+1]`. -/
def Φ (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app U := ↾fun s => stdSimplex.objMk (n := ⦋n + 1⦌) (m := U)
    ⟨fun t => φv n ((stdSimplex.objEquiv s.1).toOrderHom t, (stdSimplex.objEquiv s.2).toOrderHom t),
      fun t t' h => φv_mono n ⟨(stdSimplex.objEquiv s.1).toOrderHom.monotone h,
        (stdSimplex.objEquiv s.2).toOrderHom.monotone h⟩⟩
  naturality U V f := by
    ext s
    rfl

lemma Φ_app_apply {d : ℕ} (s : (Δ[n] ⊗ Δ[1] : SSet.{u}) _⦋d⦌) (t : Fin (d + 1)) :
    ((Φ n).app _ s) t = φv n (s.1 t, s.2 t) := rfl

lemma δ_app_apply {d : ℕ} (i : Fin (n + 2)) (s : (Δ[n] : SSet.{u}) _⦋d⦌) (t : Fin (d + 1)) :
    ((stdSimplex.δ i).app _ s) t = i.succAbove (s t) := rfl

lemma map_app_apply {m d : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (s : (Δ[n] : SSet.{u}) _⦋d⦌) (t : Fin (d + 1)) :
    ((stdSimplex.map f).app _ s) t = f.toOrderHom (s t) := rfl

lemma lift_app_fst {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : X ⟶ Z) {U : SimplexCategoryᵒᵖ} (s : X.obj U) :
    ((lift f g).app U s).1 = f.app U s := rfl

lemma lift_app_snd {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : X ⟶ Z) {U : SimplexCategoryᵒᵖ} (s : X.obj U) :
    ((lift f g).app U s).2 = g.app U s := rfl

lemma ι₀_Φ : ι₀ ≫ Φ.{u} n = stdSimplex.δ (Fin.last (n + 1)) := by
  ext U s
  induction U using Opposite.rec with | op U => ?_
  induction U using SimplexCategory.rec with | _ d => ?_
  refine stdSimplex.ext _ _ fun t => ?_
  change φv n (s t, 0) = (Fin.last (n + 1)).succAbove (s t)
  rw [Fin.succAbove_last]
  simp [φv]

lemma ι₁_Φ : ι₁ ≫ Φ.{u} n = stdSimplex.δ (Fin.last n).castSucc := by
  ext U s
  induction U using Opposite.rec with | op U => ?_
  induction U using SimplexCategory.rec with | _ d => ?_
  refine stdSimplex.ext _ _ fun t => ?_
  change φv n (s t, 1) = (Fin.last n).castSucc.succAbove (s t)
  simp only [φv, true_and]
  split_ifs with h
  · rw [h, Fin.succAbove_castSucc_self]; rfl
  · rw [Fin.succAbove_of_castSucc_lt]
    rw [Fin.castSucc_lt_castSucc_iff]
    exact lt_of_le_of_ne (Fin.le_last _) h


/-- A simplex of `Δ[m+1]` missing the vertex `k` is a face. -/
lemma exists_face_preimage {m d : ℕ} (k : Fin (m + 2)) (y : (Δ[m + 1] : SSet.{u}) _⦋d⦌)
    (hy : ∀ t, y t ≠ k) : ∃ w : (Δ[m] : SSet.{u}) _⦋d⦌, (stdSimplex.δ k).app _ w = y := by
  choose g hg using fun t => Fin.exists_succAbove_eq (hy t)
  have hmono : Monotone g := fun t t' htt' => by
    rw [← Fin.succAbove_le_succAbove_iff (p := k), hg, hg]
    exact stdSimplex.monotone_apply y htt'
  refine ⟨stdSimplex.objMk (n := ⦋m⦌) (m := op ⦋d⦌) ⟨g, hmono⟩, ?_⟩
  refine stdSimplex.ext _ _ fun t => ?_
  exact hg t

open KanCx in
/-- **A `RelStruct` in the last direction gives a homotopy relative to the boundary.** -/
noncomputable def homotopyOfRelStructLast {X : SSet.{u}} {x : X _⦋0⦌} {p q : X.PtSimplex n x}
    (r : PtSimplex.RelStruct q p (Fin.last n)) :
    RelativeMorphism.Homotopy p q where
  h := Φ n ≫ r.map
  h₀ := by rw [← Category.assoc, ι₀_Φ]; exact r.δ_succ_map
  h₁ := by rw [← Category.assoc, ι₁_Φ]; exact r.δ_castSucc_map
  rel := by
    ext U ⟨a, b⟩
    induction U using Opposite.rec with | op U => ?_
    induction U using SimplexCategory.rec with | _ d => ?_
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range a.1).1 a.2
    change r.map.app _ ((Φ n).app _ (a.1, b)) = X.map _ x
    by_cases hjl : j = Fin.last n
    · subst hjl
      have hval : (Φ n).app _ (a.1, b) = (stdSimplex.δ (Fin.last (n + 1))).app _ a.1 := by
        refine stdSimplex.ext _ _ fun t => ?_
        change φv n (a.1 t, b t) = (Fin.last (n + 1)).succAbove (a.1 t)
        have ht : a.1 t ≠ Fin.last n := fun h => hj ⟨t, h⟩
        rw [Fin.succAbove_last]
        simp [φv, ht]
      rw [hval]
      have e1 := ConcreteCategory.congr_hom (NatTrans.congr_app r.δ_succ_map (op ⦋d⦌)) a.1
      change (stdSimplex.δ (Fin.last (n + 1)) ≫ r.map).app _ a.1 = _
      refine e1.trans ?_
      exact p.map_coe a
    · obtain ⟨w, hw⟩ := exists_face_preimage (m := n) j.castSucc ((Φ n).app _ (a.1, b)) (by
        intro t ht
        change φv n (a.1 t, b t) = j.castSucc at ht
        unfold φv at ht
        split_ifs at ht with h
        · exact (Fin.castSucc_lt_last j).ne' ht
        · exact hj ⟨t, Fin.castSucc_injective _ ht⟩)
      rw [← hw]
      have hlt : j.castSucc < (Fin.last n).castSucc :=
        Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_ne (Fin.le_last _) hjl)
      have e1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (r.δ_map_of_lt j.castSucc hlt) (op ⦋d⦌)) w
      exact e1


/-! ### The prism decomposition of `Δ[n] ⊗ Δ[1]` -/

/-- The second coordinate of the `i`-th prism simplex: `k ↦ [i < k]`. -/
def τ (i : Fin (n + 1)) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun k => if k ≤ i.castSucc then 0 else 1, fun k k' h => by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (h.trans h2) h1
    · exact le_rfl⟩

/-- The second coordinate of the `j`-th staircase simplex: `k ↦ [j ≤ k]`. -/
def κ (j : Fin (n + 2)) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun k => if k.castSucc < j then 0 else 1, fun k k' h => by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.2 h) h2) h1
    · exact le_rfl⟩

/-- The `i`-th nondegenerate `(n+1)`-simplex of the prism. -/
noncomputable def ιP (i : Fin (n + 1)) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.σ i)) (stdSimplex.map (τ i))

/-- The `j`-th staircase `n`-simplex of the prism. -/
noncomputable def cP (j : Fin (n + 2)) : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
  lift (𝟙 _) (stdSimplex.map (κ j))

lemma hom_ext_prod {m : ℕ} {f g : (Δ[m] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1]}
    (h1 : ∀ t, (yonedaEquiv f).1 t = (yonedaEquiv g).1 t)
    (h2 : ∀ t, (yonedaEquiv f).2 t = (yonedaEquiv g).2 t) : f = g :=
  yonedaEquiv.injective (Prod.ext (stdSimplex.ext _ _ h1) (stdSimplex.ext _ _ h2))

lemma δ_ιP_castSucc (i : Fin (n + 1)) : stdSimplex.δ i.castSucc ≫ ιP.{u} i = cP i.castSucc := by
  refine hom_ext_prod (fun t => ?_) (fun t => ?_)
  · change i.predAbove (i.castSucc.succAbove t) = t
    exact Fin.predAbove_succAbove _ _
  · change (if i.castSucc.succAbove t ≤ i.castSucc then 0 else 1 : Fin 2) =
      if t.castSucc < i.castSucc then 0 else 1
    simp only [Fin.succAbove, Fin.le_def, Fin.lt_def]
    split_ifs <;> simp_all <;> omega

lemma δ_ιP_succ (i : Fin (n + 1)) : stdSimplex.δ i.succ ≫ ιP.{u} i = cP i.succ := by
  refine hom_ext_prod (fun t => ?_) (fun t => ?_)
  · change i.predAbove (i.succ.succAbove t) = t
    exact SimplexCategory.congr_toOrderHom_apply SimplexCategory.δ_comp_σ_succ t
  · change (if i.succ.succAbove t ≤ i.castSucc then 0 else 1 : Fin 2) =
      if t.castSucc < i.succ then 0 else 1
    simp only [Fin.succAbove, Fin.le_def, Fin.lt_def]
    split_ifs <;> simp_all; omega

lemma cP_zero : cP.{u} (0 : Fin (n + 2)) = ι₁ := by
  refine hom_ext_prod (fun t => rfl) (fun t => ?_)
  change (if t.castSucc < 0 then 0 else 1 : Fin 2) = 1
  simp

lemma cP_last : cP.{u} (Fin.last (n + 1)) = ι₀ := by
  refine hom_ext_prod (fun t => rfl) (fun t => ?_)
  change (if t.castSucc < Fin.last (n + 1) then 0 else 1 : Fin 2) = 0
  simp [Fin.castSucc_lt_last]


lemma val_succAbove {N : ℕ} (j : Fin (N + 1)) (t : Fin N) :
    (j.succAbove t : ℕ) = if (t : ℕ) < (j : ℕ) then (t : ℕ) else (t : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

lemma val_predAbove {N : ℕ} (i : Fin N) (v : Fin (N + 1)) :
    (i.predAbove v : ℕ) = if (i : ℕ) < (v : ℕ) then (v : ℕ) - 1 else (v : ℕ) := by
  by_cases h : i.castSucc < v
  · have h' : (i : ℕ) < v := by simpa [Fin.lt_def] using h
    rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.val_pred]
    simp [h']
  · have h' : ¬ (i : ℕ) < v := by simpa [Fin.lt_def] using h
    rw [Fin.predAbove_of_le_castSucc _ _ (not_lt.1 h), Fin.coe_castPred]
    simp [h']

variable {X : SSet.{u}} {x : X _⦋0⦌} {p q : X.PtSimplex n x}

/-- A map into the prism whose first coordinate misses a vertex lands in `∂Δ[n] ⊗ Δ[1]`, where a
homotopy relative to the boundary is constant. -/
lemma comp_h_eq_const (h : RelativeMorphism.Homotopy p q) {m : ℕ}
    (g : (Δ[m] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1]) (k : Fin (n + 1))
    (hk : ∀ t, (yonedaEquiv g).1 t ≠ k) : g ≫ h.h = SSet.const x := by
  have hmem : (yonedaEquiv g).1 ∈ (boundary n).obj (op ⦋m⦌) :=
    (mem_boundary_iff_notMem_range _).2 ⟨k, fun ⟨t, ht⟩ => hk t ht⟩
  obtain ⟨z, hz⟩ : ∃ z : (boundary n : SSet.{u}).obj (op ⦋m⦌), z.1 = (yonedaEquiv g).1 :=
    ⟨⟨_, hmem⟩, rfl⟩
  have hg : g = lift (yonedaEquiv.symm z) (yonedaEquiv.symm (yonedaEquiv g).2) ≫
      ((boundary n).ι ▷ Δ[1]) := by
    rw [lift_whiskerRight]
    apply yonedaEquiv.injective
    refine Prod.ext ?_ ?_
    · change _ = yonedaEquiv (yonedaEquiv.symm z ≫ (boundary n).ι)
      rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
      exact hz.symm
    · change _ = yonedaEquiv (yonedaEquiv.symm (yonedaEquiv g).2)
      rw [Equiv.apply_symm_apply]
  rw [hg, Category.assoc, h.rel, lift_fst_assoc, Subcomplex.ofSimplex_ι, comp_const, comp_const]


/-- The staircase pointed simplices of a homotopy. -/
noncomputable def Pj (h : RelativeMorphism.Homotopy p q) (j : Fin (n + 2)) : X.PtSimplex n x where
  map := cP j ≫ h.h
  comm := by
    cases n with
    | zero => exact boundary.hom_ext₀
    | succ m =>
      refine boundary.hom_ext fun k => ?_
      rw [← Category.assoc, boundary.ι_ι, Subcomplex.ofSimplex_ι, comp_const, comp_const,
        ← Category.assoc]
      exact comp_h_eq_const h _ k fun t ht => Fin.succAbove_ne k t ht

/-- The prism simplices of a homotopy are `RelStruct`s between consecutive staircases. -/
noncomputable def ρ (h : RelativeMorphism.Homotopy p q) (i : Fin (n + 1)) :
    PtSimplex.RelStruct (Pj h i.castSucc) (Pj h i.succ) i where
  map := ιP i ≫ h.h
  δ_castSucc_map := by rw [← Category.assoc, δ_ιP_castSucc]; rfl
  δ_succ_map := by rw [← Category.assoc, δ_ιP_succ]; rfl
  δ_map_of_lt j hj := by
    rw [← Category.assoc]
    refine comp_h_eq_const h _ ⟨j, by
      have := Fin.lt_def.1 hj; simp at this; omega⟩ fun t ht => ?_
    have hv := congrArg Fin.val ht
    change (i.predAbove (j.succAbove t) : ℕ) = j at hv
    have hj' := Fin.lt_def.1 hj
    simp only [Fin.val_castSucc] at hj'
    rw [val_predAbove, val_succAbove] at hv
    split_ifs at hv <;> simp_all <;> omega
  δ_map_of_gt j hj := by
    rw [← Category.assoc]
    refine comp_h_eq_const h _ ⟨j - 1, by omega⟩ fun t ht => ?_
    have hv := congrArg Fin.val ht
    change (i.predAbove (j.succAbove t) : ℕ) = j - 1 at hv
    have hj' := Fin.lt_def.1 hj
    simp only [Fin.val_succ] at hj'
    rw [val_predAbove, val_succAbove] at hv
    split_ifs at hv <;> simp_all <;> omega

lemma Pj_zero (h : RelativeMorphism.Homotopy p q) : Pj h 0 = q := by
  ext : 1
  change cP 0 ≫ h.h = q.map
  rw [cP_zero, h.h₁]

lemma Pj_last (h : RelativeMorphism.Homotopy p q) : Pj h (Fin.last (n + 1)) = p := by
  ext : 1
  change cP _ ≫ h.h = p.map
  rw [cP_last, h.h₀]

open KanCx in
/-- **A homotopy relative to the boundary gives a `RelStruct₀`** (Kan target). -/
noncomputable def relStruct₀OfHomotopy [KanComplex X] (h : RelativeMorphism.Homotopy p q) :
    RelStruct₀ p q := by
  have key : ∀ i : Fin (n + 1), RelStruct₀ (Pj h 0) (Pj h i.succ) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have := Rel.toZero (ρ h 0)
      rwa [Fin.castSucc_zero] at this
    | succ i ih =>
      have := Rel.toZero (ρ h i.succ)
      rw [← Fin.succ_castSucc] at this
      exact Rel.trans ih this
  have := key (Fin.last n)
  rw [Fin.succ_last, Pj_zero, Pj_last] at this
  exact Rel.symm this

open KanCx in
/-- **A `RelStruct₀` gives a homotopy relative to the boundary** (Kan target). -/
noncomputable def homotopyOfRelStruct₀ [KanComplex X] (r : RelStruct₀ p q) :
    RelativeMorphism.Homotopy p q :=
  homotopyOfRelStructLast (Rel.ofZero (Rel.symm r) (Fin.last n))


end PrismRel

namespace KanCx

open SSet PrismRel

variable (X : SSet.{u}) (n : ℕ) (x : X _⦋0⦌)

/-- Riou's homotopy-group model: homotopy classes of pointed simplices relative to `∂Δ[n]`. -/
abbrev HoClass : Type u :=
  RelativeMorphism.HomotopyClass (boundary n) (Subcomplex.ofSimplex x)
    (SSet.const ⟨x, Subcomplex.mem_ofSimplex_obj x⟩)

variable {X n x}

variable (X n x) in
/-- **The two homotopy-group models agree**: `π X n x ≃ HoClass X n x`, `π.mk p ↦ [p]`. -/
noncomputable def piHomotopyEquiv [KanComplex X] : π X n x ≃ HoClass X n x where
  toFun := Quotient.lift (s := relSetoid X n x) (fun p => p.homotopyClass)
    fun _ _ ⟨r⟩ => (homotopyOfRelStruct₀ r).eq
  invFun := Quot.lift (fun p => π.mk p) fun _ _ ⟨h⟩ => π.mk_eq_mk_iff.2 ⟨relStruct₀OfHomotopy h⟩
  left_inv a := by
    obtain ⟨p, rfl⟩ := π.mk_surjective a
    rfl
  right_inv c := by
    obtain ⟨p, rfl⟩ := RelativeMorphism.HomotopyClass.eq_homotopyClass c
    rfl

@[simp] lemma piHomotopyEquiv_mk [KanComplex X] (p : X.PtSimplex n x) :
    piHomotopyEquiv X n x (π.mk p) = p.homotopyClass := rfl

/-- **Naturality**: `piHomotopyEquiv` intertwines `mapπ f h` with postcomposition by the pointed
map `ofSimplex₀ f x y h`. -/
theorem piHomotopyEquiv_naturality {Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    {y : Y _⦋0⦌} (h : f.app _ x = y) (a : π X n x) :
    piHomotopyEquiv Y n y (mapπ f h a) =
      (piHomotopyEquiv X n x a).postcomp (RelativeMorphism.ofSimplex₀ f x y h) (comp_const _ _) := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  rfl

end KanCx

end StableAdams.GammaSpaceHomotopyTheory
