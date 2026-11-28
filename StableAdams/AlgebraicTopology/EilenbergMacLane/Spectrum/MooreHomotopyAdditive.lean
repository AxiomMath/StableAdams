module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Moore identification of the homotopy groups of a simplicial module is additive

For a simplicial module `G` and Moore cycles `p, q ∈ G_{n+1}` (all faces zero) the `(n+2)`-simplex
`s_n q + s_{n+1} p` is a multiplication structure `MulStruct p q (p + q) (Fin.last n)` (`addMulStruct`), which is
exactly the product of `π_{n+1}` (`KanCx.mul_def`). Hence the bijection
`homotopyEquiv G n : π_{n+1}(U G, 0) ≃ H_{n+1}(N G)` is a homomorphism (**`homotopyEquiv_mul`**) and
**`homotopyAddEquiv G n : Additive π_{n+1}(U G, 0) ≃+ H_{n+1}(N G)`**.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology SSet

variable {R : Type} [Ring R] {G : SimplicialObject (ModuleCat.{0} R)}

/-- `d_b s_a y = 0` for a cycle `y` when `b ∉ {a, a + 1}`. -/
theorem face_degen_of_cycle {k : ℕ} (y : G _⦋k + 1⦌) (hy : ∀ i, (G.δ i).hom y = 0) (a : Fin (k + 2))
    (b : Fin (k + 3)) (h1 : (b : ℕ) ≠ a) (h2 : (b : ℕ) ≠ a + 1) : (G.δ b).hom ((G.σ a).hom y) = 0 := by
  have ha := a.isLt
  have hb' := b.isLt
  rcases Nat.lt_or_gt_of_ne h1 with hb | hb
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (k + 1), j.succ = a :=
      Fin.exists_succ_eq.2 (fun h => by
        have e := congrArg Fin.val h; simp only [Fin.val_zero] at e; omega)
    obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 2), i.castSucc = b :=
      Fin.exists_castSucc_eq.2 (fun h => by
        have e := congrArg Fin.val h; simp only [Fin.val_last] at e; omega)
    have H : i ≤ j.castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]; simp only [Fin.val_castSucc, Fin.val_succ] at hb; omega
    have := congrArg (fun φ => φ.hom y) (SimplicialObject.δ_comp_σ_of_le (X := G) H)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
    rw [this, hy, map_zero]
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (k + 1), j.castSucc = a :=
      Fin.exists_castSucc_eq.2 (fun h => by
        have e := congrArg Fin.val h; simp only [Fin.val_last] at e; omega)
    obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 2), i.succ = b :=
      Fin.exists_succ_eq.2 (fun h => by
        have e := congrArg Fin.val h; simp only [Fin.val_zero] at e; omega)
    have H : j.castSucc < i := by
      rw [Fin.lt_def, Fin.val_castSucc]; simp only [Fin.val_castSucc, Fin.val_succ] at hb h2; omega
    have := congrArg (fun φ => φ.hom y) (SimplicialObject.δ_comp_σ_of_gt (X := G) H)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
    rw [this, hy, map_zero]

variable (G) in
/-- The Moore sum of two pointed simplices at zero. -/
def ptAdd {n : ℕ} (p q : (U G).PtSimplex (n + 1) (zeroV G)) : (U G).PtSimplex (n + 1) (zeroV G) :=
  ofCyc (cyc p + cyc q) (fun i => by rw [map_add, cyc_face, cyc_face, add_zero])

open SSet.PtSimplex in
/-- **The filler `s_n q + s_{n+1} p`**: a multiplication structure for the Moore sum. -/
def addMulStruct {n : ℕ} (p q : (U G).PtSimplex (n + 1) (zeroV G)) :
    MulStruct p q (ptAdd G p q) (Fin.last n) where
  map := SSet.yonedaEquiv.symm ((G.σ (⟨n, by omega⟩ : Fin (n + 2))).hom (cyc q) +
    (G.σ (Fin.last (n + 1))).hom (cyc p))
  δ_castSucc_castSucc_map := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    change (G.δ _).hom (_ + _) = cyc q
    rw [show (Fin.last n).castSucc.castSucc = (⟨n, by omega⟩ : Fin (n + 2)).castSucc from Fin.ext rfl,
      map_add, δ_σ_self, face_degen_of_cycle (cyc p) (cyc_face p) _ _ (by simp <;> omega) (by simp <;> omega), add_zero]
  δ_succ_castSucc_map := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    change (G.δ _).hom (_ + _) = cyc (ptAdd G p q)
    rw [map_add, show (Fin.last n).castSucc.succ = (⟨n, by omega⟩ : Fin (n + 2)).succ from Fin.ext rfl,
      δ_σ_succ, show (⟨n, by omega⟩ : Fin (n + 2)).succ = (Fin.last (n + 1)).castSucc from Fin.ext rfl,
      δ_σ_self, ptAdd, cyc_ofCyc]
    exact add_comm _ _
  δ_succ_succ_map := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    change (G.δ _).hom (_ + _) = cyc p
    rw [show (Fin.last n).succ.succ = (Fin.last (n + 1)).succ from Fin.ext rfl, map_add, δ_σ_succ,
      show (Fin.last (n + 1)).succ = (Fin.last (n + 2)) from Fin.ext rfl,
      face_degen_of_cycle (cyc q) (cyc_face q) _ _ (by simp <;> omega) (by simp <;> omega), zero_add]
  δ_map_of_lt j hj := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yoneda_const_zero]
    change (G.δ _).hom (_ + _) = 0
    have hj' : (j : ℕ) < n := by simpa [Fin.lt_def] using hj
    rw [map_add, face_degen_of_cycle (cyc q) (cyc_face q) _ _ (by simp; omega) (by simp; omega),
      face_degen_of_cycle (cyc p) (cyc_face p) _ _ (by simp; omega) (by simp; omega), add_zero]
  δ_map_of_gt j hj := by
    exfalso
    have := j.isLt
    simp [Fin.lt_def] at hj
    omega

theorem cls_add {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{0} R) c) (j : ι)
    (x x' : K.X j) (hx) (hx') (hxx') : cls K j (x + x') hxx' = cls K j x hx + cls K j x' hx' := by
  simp only [cls]
  erw [← map_add, ← map_add]
  rfl

theorem clsOf_add {n : ℕ} (y y' : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0)
    (hy' : ∀ i : Fin (n + 2), (G.δ i).hom y' = 0) (hyy' : ∀ i : Fin (n + 2), (G.δ i).hom (y + y') = 0) :
    clsOf G (y + y') hyy' = clsOf G y hy + clsOf G y' hy' := by
  unfold clsOf
  have hm : mc G (y + y') (fun i => hyy' i.succ) = mc G y (fun i => hy i.succ) + mc G y' (fun i => hy' i.succ) :=
    (mc_eq_iff G _ _ _).2 (by rw [map_add, mooreIncl_mc, mooreIncl_mc])
  have hd : ((moore G).d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom
      (mc G y (fun i => hy i.succ) + mc G y' (fun i => hy' i.succ)) = 0 := by
    rw [map_add, mc_d_eq_zero G y hy, mc_d_eq_zero G y' hy', add_zero]
  exact (cls_congr (moore G) (n + 1) hm _ hd).trans (cls_add (moore G) (n + 1) _ _ _ _ hd)

/-- **The Moore identification is a homomorphism.** -/
theorem homotopyEquiv_mul (n : ℕ) (a b : KanCx.π (U G) (n + 1) (zeroV G)) :
    homotopyEquiv G n (a * b) = homotopyEquiv G n a + homotopyEquiv G n b := by
  obtain ⟨p, rfl⟩ := KanCx.π.mk_surjective a
  obtain ⟨q, rfl⟩ := KanCx.π.mk_surjective b
  rw [KanCx.mul_def, KanCx.mulAt_eq_of_mulStruct (addMulStruct p q), homotopyEquiv_mk, homotopyEquiv_mk,
    homotopyEquiv_mk]
  rw [← clsOf_add (cyc p) (cyc q) (cyc_face p) (cyc_face q)
    (fun i => by rw [map_add, cyc_face, cyc_face, add_zero])]
  exact clsOf_congr (cyc_ofCyc _ _) _ _

variable (G) in
/-- **`Additive π_{n+1}(U G, 0) ≃+ H_{n+1}(N G)`.** -/
def homotopyAddEquiv (n : ℕ) : Additive (KanCx.π (U G) (n + 1) (zeroV G)) ≃+ (moore G).homology (n + 1) where
  toEquiv := (Additive.toMul).trans (homotopyEquiv G n)
  map_add' a b := homotopyEquiv_mul n (Additive.toMul a) (Additive.toMul b)

end StableAdams.ConnectiveComplexKTheory.HZ
