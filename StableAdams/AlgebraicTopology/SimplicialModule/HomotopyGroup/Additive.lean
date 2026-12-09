module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The group structure on the homotopy groups of a simplicial module is the module addition

For a simplicial `R`-module `G` with underlying Kan complex `U G`, the homotopy group structure
of `π_{n+1}(U G, a)` (the `StableAdams.GammaSpaceHomotopyTheory.KanCx` group, multiplication through `MulStruct` in the last
direction) corresponds to the addition of `H_{n+1}(N G)` under `homotopyEquiv`/`vertexEquiv`:

* `mul_mk_eq_add`: for pointed simplices `p q` at zero, `[p] * [q]` is the class of the simplex
  `p + q`, witnessed by the explicit `MulStruct` simplex `s_n q + s_{n+1} p`;
* `homotopyEquiv_mul`, `vertexEquiv_mul`: additivity;
* `homotopyMulEquiv`, `vertexMulEquiv` (`≃* Multiplicative H`), `vertexAddEquiv`
  (`Additive π ≃+ H`): the bijections as group isomorphisms.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u v

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet SSet.PtSimplex StableAdams.GammaSpaceHomotopyTheory KanCx StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology

variable {R : Type u} [Ring R]

/-! ### Additivity of elementwise homology classes -/

section Cls

variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} R) c) (j : ι)

lemma cls_add (x y : K.X j) (hx : (K.d j (c.next j)).hom x = 0)
    (hy : (K.d j (c.next j)).hom y = 0) (hxy : (K.d j (c.next j)).hom (x + y) = 0) :
    cls K j (x + y) hxy = cls K j x hx + cls K j y hy := by
  unfold cls
  have e : (⟨x + y, LinearMap.mem_ker.2 hxy⟩ : LinearMap.ker (K.sc j).g.hom) =
      ⟨x, LinearMap.mem_ker.2 hx⟩ + ⟨y, LinearMap.mem_ker.2 hy⟩ := rfl
  rw [e, map_add]
  exact map_add (ModuleCat.Hom.hom (K.sc j).moduleCatHomologyIso.inv) _ _

end Cls

section Simplicial

variable {G : SimplicialObject (ModuleCat.{v} R)}

lemma mc_add {n : ℕ} (y y' : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 1), (G.δ i.succ).hom y = 0)
    (hy' : ∀ i : Fin (n + 1), (G.δ i.succ).hom y' = 0)
    (hyy : ∀ i : Fin (n + 1), (G.δ i.succ).hom (y + y') = 0) :
    mc G (y + y') hyy = mc G y hy + mc G y' hy' := by
  rw [mc_eq_iff, map_add, mooreIncl_mc, mooreIncl_mc]

lemma clsOf_add {n : ℕ} (y y' : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0)
    (hy' : ∀ i : Fin (n + 2), (G.δ i).hom y' = 0)
    (hyy : ∀ i : Fin (n + 2), (G.δ i).hom (y + y') = 0) :
    clsOf G (y + y') hyy = clsOf G y hy + clsOf G y' hy' := by
  unfold clsOf
  have h := mc_add y y' (fun i => hy i.succ) (fun i => hy' i.succ) (fun i => hyy i.succ)
  rw [← cls_add _ _ _ _ _ _ (by rw [← h]; exact mc_d_eq_zero G _ hyy)]
  exact cls_congr _ _ h _ _

/-- Faces of a degeneracy of a simplex with vanishing faces, away from the two indices where
`δ_j σ_k = id`. -/
lemma δ_σ_eq_zero {n : ℕ} (x : G _⦋n + 1⦌) (hx : ∀ i : Fin (n + 2), (G.δ i).hom x = 0)
    (k : Fin (n + 2)) (j : Fin (n + 3)) (hj : j ≠ k.castSucc) (hj' : j ≠ k.succ) :
    (G.δ j).hom ((G.σ k).hom x) = 0 := by
  rcases lt_or_gt_of_ne hj with h | h
  · -- `j < k`: `δ_j σ_k = σ_{k-1} δ_j`
    obtain ⟨j', rfl⟩ : ∃ j' : Fin (n + 2), j = j'.castSucc :=
      ⟨j.castPred (Fin.ne_last_of_lt h), (Fin.castSucc_castPred _ _).symm⟩
    obtain ⟨k', rfl⟩ : ∃ k' : Fin (n + 1), k = k'.succ := by
      have hk : k ≠ 0 := by
        rintro rfl
        exact absurd h (Fin.not_lt_zero _)
      exact Fin.eq_succ_of_ne_zero hk
    have hle : j' ≤ k'.castSucc := by
      rw [Fin.castSucc_lt_castSucc_iff] at h
      exact Fin.le_castSucc_iff.2 h
    have := congrArg (fun φ => φ.hom x) (SimplicialObject.δ_comp_σ_of_le (X := G) hle)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hx, map_zero]
  · -- `j > k + 1`: `δ_j σ_k = σ_k δ_{j-1}`
    have hv : (k.succ : Fin _).val ≠ j.val := fun e => hj' (Fin.ext e.symm)
    have h2 : k.succ < j := by
      rw [Fin.lt_def] at h ⊢
      simp only [Fin.val_castSucc, Fin.val_succ] at h hv ⊢
      omega
    obtain ⟨j', rfl⟩ : ∃ j' : Fin (n + 2), j = j'.succ := by
      have : j ≠ 0 := by
        rintro rfl
        exact absurd h2 (Fin.not_lt_zero _)
      exact Fin.eq_succ_of_ne_zero this
    obtain ⟨k', rfl⟩ : ∃ k' : Fin (n + 1), k = k'.castSucc :=
      ⟨k.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.1 h2)),
        (Fin.castSucc_castPred _ _).symm⟩
    have hlt : k'.castSucc < j' := by
      rw [Fin.succ_lt_succ_iff] at h2
      exact h2
    have := congrArg (fun φ => φ.hom x) (SimplicialObject.δ_comp_σ_of_gt (X := G) hlt)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, hx, map_zero]

end Simplicial

/-! ### The product of two pointed simplices at zero -/

section Mul

variable (G : SimplicialObject (ModuleCat.{v} R)) (n : ℕ)

/-- The `MulStruct` simplex `s_n y + s_{n+1} x` (faces `y`, `x + y`, `x` at `n`, `n+1`, `n+2`). -/
noncomputable def mulSimplex (x y : G _⦋n + 1⦌) : G _⦋n + 2⦌ :=
  (G.σ (Fin.last n).castSucc).hom y + (G.σ (Fin.last (n + 1))).hom x

variable {G n}

lemma face_mulSimplex (x y : G _⦋n + 1⦌) (hx : ∀ i : Fin (n + 2), (G.δ i).hom x = 0)
    (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0) (j : Fin (n + 3)) :
    (G.δ j).hom (mulSimplex G n x y) =
      if j = (Fin.last n).castSucc.castSucc then y
      else if j = (Fin.last n).castSucc.succ then x + y
      else if j = (Fin.last n).succ.succ then x else 0 := by
  have hA : (G.δ (Fin.last n).castSucc.castSucc).hom ((G.σ (Fin.last n).castSucc).hom y) = y :=
    δ_σ_self _ y
  have hB : (G.δ (Fin.last n).castSucc.succ).hom ((G.σ (Fin.last n).castSucc).hom y) = y :=
    δ_σ_succ _ y
  have e1 : (Fin.last n).castSucc.succ = (Fin.last (n + 1)).castSucc := by
    ext; simp
  have e2 : (Fin.last n).succ.succ = (Fin.last (n + 1)).succ := by
    ext; simp
  have hC : (G.δ (Fin.last n).castSucc.succ).hom ((G.σ (Fin.last (n + 1))).hom x) = x := by
    have := congrArg (fun φ => φ.hom x) (SimplicialObject.δ_comp_σ_self' (X := G) e1)
    simpa using this
  have hD : (G.δ (Fin.last n).succ.succ).hom ((G.σ (Fin.last (n + 1))).hom x) = x := by
    have := congrArg (fun φ => φ.hom x) (SimplicialObject.δ_comp_σ_succ' (X := G) e2)
    simpa using this
  unfold mulSimplex
  rw [map_add]
  split_ifs with h1 h2 h3
  · subst h1
    rw [hA, δ_σ_eq_zero x hx _ _ (by intro h; simp [Fin.ext_iff] at h)
      (by intro h; simp [Fin.ext_iff] at h; omega), add_zero]
  · subst h2
    rw [hB, hC]
    exact add_comm y x
  · subst h3
    rw [δ_σ_eq_zero y hy _ _ (by intro h; simp [Fin.ext_iff] at h; omega)
      (by intro h; simp [Fin.ext_iff] at h), hD, zero_add]
  · rw [δ_σ_eq_zero y hy _ _ h1 h2, δ_σ_eq_zero x hx _ _ (fun h => h2 (h.trans e1.symm))
      (fun h => h3 (h.trans e2.symm)),
      add_zero]

variable (G n)

lemma cyc_add_face (p q : (U G).PtSimplex (n + 1) (zeroV G)) (i : Fin (n + 2)) :
    (G.δ i).hom (cyc p + cyc q) = 0 := by
  rw [map_add, cyc_face, cyc_face, add_zero]

/-- The pointed simplex `p + q` at zero. -/
noncomputable def addPt (p q : (U G).PtSimplex (n + 1) (zeroV G)) :
    (U G).PtSimplex (n + 1) (zeroV G) :=
  ofCyc (cyc p + cyc q) (cyc_add_face G n p q)

variable {G n}

lemma yoneda_δ_symm {m : ℕ} (j : Fin (m + 2)) (w : G _⦋m + 1⦌) (f : Δ[m] ⟶ U G)
    (h : (G.δ j).hom w = SSet.yonedaEquiv f) :
    stdSimplex.δ j ≫ SSet.yonedaEquiv.symm (w : (U G) _⦋m + 1⦌) = f := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact h

/-- **The explicit product structure**: `s_n q + s_{n+1} p` witnesses `[p] * [q] = [p + q]`. -/
noncomputable def addMulStruct (p q : (U G).PtSimplex (n + 1) (zeroV G)) :
    MulStruct p q (addPt G n p q) (Fin.last n) where
  map := SSet.yonedaEquiv.symm (mulSimplex G n (cyc p) (cyc q) : (U G) _⦋n + 2⦌)
  δ_castSucc_castSucc_map := yoneda_δ_symm _ _ _ (by
    rw [face_mulSimplex _ _ (cyc_face p) (cyc_face q), ite_eq_left rfl]; rfl)
  δ_succ_castSucc_map := yoneda_δ_symm _ _ _ (by
    rw [face_mulSimplex _ _ (cyc_face p) (cyc_face q), ite_eq_right (by simp [Fin.ext_iff]),
      ite_eq_left rfl]
    exact (cyc_ofCyc _ _).symm)
  δ_succ_succ_map := yoneda_δ_symm _ _ _ (by
    rw [face_mulSimplex _ _ (cyc_face p) (cyc_face q), ite_eq_right (by simp [Fin.ext_iff]; omega),
      ite_eq_right (by simp [Fin.ext_iff]), ite_eq_left rfl]; rfl)
  δ_map_of_lt j hj := yoneda_δ_symm _ _ _ (by
    rw [face_mulSimplex _ _ (cyc_face p) (cyc_face q), ite_eq_right (ne_of_lt hj),
      ite_eq_right (fun h => by rw [h] at hj; simp [Fin.lt_def] at hj),
      ite_eq_right (fun h => by rw [h] at hj; simp [Fin.lt_def] at hj; omega)]
    exact (yoneda_const_zero G).symm)
  δ_map_of_gt j hj := yoneda_δ_symm _ _ _ (by
    rw [face_mulSimplex _ _ (cyc_face p) (cyc_face q),
      ite_eq_right (fun h => by rw [h] at hj; simp [Fin.lt_def] at hj; omega),
      ite_eq_right (fun h => by rw [h] at hj; simp [Fin.lt_def] at hj), ite_eq_right (ne_of_gt hj)]
    exact (yoneda_const_zero G).symm)

variable (G n)

/-- **`[p] * [q] = [p + q]`** in `π_{n+1}(U G, 0)`. -/
theorem mul_mk_eq_add (p q : (U G).PtSimplex (n + 1) (zeroV G)) :
    π.mk p * π.mk q = π.mk (addPt G n p q) :=
  mulAt_eq_of_mulStruct (addMulStruct p q)

/-- **Additivity of `homotopyEquiv`.** -/
theorem homotopyEquiv_mul (a b : π (U G) (n + 1) (zeroV G)) :
    homotopyEquiv G n (a * b) = homotopyEquiv G n a + homotopyEquiv G n b := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  obtain ⟨q, rfl⟩ := π.mk_surjective b
  rw [mul_mk_eq_add, homotopyEquiv_mk, homotopyEquiv_mk, homotopyEquiv_mk,
    ← clsOf_add (hyy := cyc_add_face G n p q)]
  exact clsOf_congr (cyc_ofCyc _ _) _ _

/-- **Additivity of `vertexEquiv`** at every vertex. -/
theorem vertexEquiv_mul (a : (U G) _⦋0⦌) (s t : π (U G) (n + 1) a) :
    vertexEquiv G n a (s * t) = vertexEquiv G n a s + vertexEquiv G n a t := by
  change homotopyEquiv G n (mapπ _ _ (s * t)) =
    homotopyEquiv G n (mapπ _ _ s) + homotopyEquiv G n (mapπ _ _ t)
  rw [mul_def, mapπ_mulAt, ← mul_def, homotopyEquiv_mul]

/-- `vertexEquiv` as a group isomorphism. -/
noncomputable def vertexMulEquiv (a : (U G) _⦋0⦌) :
    π (U G) (n + 1) a ≃* Multiplicative ((moore G).homology (n + 1)) where
  toEquiv := (vertexEquiv G n a).trans Multiplicative.ofAdd
  map_mul' s t := by
    exact congrArg Multiplicative.ofAdd (vertexEquiv_mul G n a s t)

/-- **`π_{n+1}(U G, a) ≃+ H_{n+1}(N G)`**, additive form. -/
noncomputable def vertexAddEquiv (a : (U G) _⦋0⦌) :
    Additive (π (U G) (n + 1) a) ≃+ (moore G).homology (n + 1) where
  toEquiv := Additive.toMul.trans (vertexEquiv G n a)
  map_add' s t := vertexEquiv_mul G n a s.toMul t.toMul

@[simp] lemma vertexAddEquiv_apply (a : (U G) _⦋0⦌) (s : Additive (π (U G) (n + 1) a)) :
    vertexAddEquiv G n a s = vertexEquiv G n a s.toMul := rfl

end Mul

end StableAdams.ArithmeticFractureSquare.BKCompleteness
