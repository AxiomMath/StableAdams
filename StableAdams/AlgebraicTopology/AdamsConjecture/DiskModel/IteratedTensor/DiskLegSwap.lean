module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.LabelTensorBlockSum
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relabelling the first two blocks and the leg `a`: the realized symmetry

* **`glPt_sigR`**: on complex points the realized symmetry label `sigR x y` of the `(𝒟, GL)` data (positive ranks) is
  the block-swap permutation matrix (`sigR_mk`, `DModel.glEquiv_sig`);
* `heq_actR`, `heq_tXR`, `heq_label`, `heq_monoGL`: heterogeneous congruences across grade identities;
* `swE`, `swX`: the dims and realized blocks with the first two blocks exchanged;
* `swPerm`: the coordinate permutation exchanging the coordinate blocks of the first two blocks (identity on the rest);
* **`tensN_swap01`**: exchanging the first two blocks changes the actual iterated tensor by the realized action of the
  permutation matrix of `swPerm` (`sigR_tgt`, `tXR_assoc`, `tXR_act`, `glPtMulEquiv_tGAn`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories GradedPermCat
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval Matrix Opposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

theorem monoMat_one_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (π : Equiv.Perm (Fin n)) :
    (monoMat π fun _ => (1 : R)).map f = monoMat π fun _ => (1 : S) := by
  ext i j
  simp only [Matrix.map_apply, monoMat, Matrix.of_apply]
  split_ifs
  · exact map_one f
  · exact map_zero f

/-- **The realized symmetry label of `(𝒟, GL)` is the block-swap permutation matrix on complex points.** -/
theorem glPt_sigR (m k : ℕ) (x : dglBlock.Xr (m + 1)) (y : dglBlock.Xr (k + 1)) :
    glPtMulEquiv (m + 1 + (k + 1)) (dglBlock.sigR (m + 1) (k + 1) x y) =
      monoGL (blockSwap (m + 1) (k + 1)) fun _ => 1 := by
  obtain ⟨s, t, x', y', rfl, rfl⟩ := BlockPres.common2 (B := dglBlock) x y
  rw [BlockPres.sigR_mk]
  have h1 := DModel.glEquiv_sig (B := SpecC) (T := 𝟙_ (Over SpecC)) (i := m + 1) (j := k + 1) (s := op s)
    (lift (ptE _ x') (ptE _ y'))
  apply Units.ext
  show ((glEquiv _ (ptHomEquiv _ ((ptE _).symm (lift (ptE _ x') (ptE _ y') ≫ PDGL.sig (m + 1) (k + 1) (op s))))).1).map
    _ = _
  rw [Equiv.apply_symm_apply]
  erw [h1]
  exact monoMat_one_map _ _

theorem heq_actR {i i' : ℕ} (h : i = i') {a : dglBlock.Xr i} {a' : dglBlock.Xr i'} {g : PDGL.GP i}
    {g' : PDGL.GP i'} (ha : HEq a a') (hg : HEq g g') : HEq (dglBlock.actR i a g) (dglBlock.actR i' a' g') := by
  subst h
  cases ha
  cases hg
  rfl

theorem heq_tXR {i i' k : ℕ} (h : i = i') {a : dglBlock.Xr i} {a' : dglBlock.Xr i'} (R : dglBlock.Xr k)
    (ha : HEq a a') : HEq (dglBlock.tXR i k a R) (dglBlock.tXR i' k a' R) := by
  subst h
  cases ha
  rfl

theorem heq_label {k k' : ℕ} (h : k = k') (g : PDGL.GP (k + 1)) (g' : PDGL.GP (k' + 1))
    (hm : HEq (glPtMulEquiv (k + 1) g) (glPtMulEquiv (k' + 1) g')) : HEq g g' := by
  subst h
  exact heq_of_eq ((glPtMulEquiv (k + 1)).injective (eq_of_heq hm))

theorem heq_monoGL {a b : ℕ} (h : a = b) (ρ : Equiv.Perm (Fin a)) :
    HEq (monoGL ρ (fun _ => (1 : ℂˣ)) : GL (Fin a) ℂ)
      (monoGL (Equiv.permCongr (finCongr h) ρ) (fun _ => (1 : ℂˣ)) : GL (Fin b) ℂ) := by
  subst h
  have : Equiv.permCongr (finCongr rfl) ρ = ρ := Equiv.ext fun k => by simp
  rw [this]

variable {n : ℕ}

/-- The dims with the first two blocks exchanged. -/
def swE (e : Fin (n + 2) → ℕ) : Fin (n + 2) → ℕ := Fin.cons (e 1) (Fin.cons (e 0) fun i => e i.succ.succ)

/-- The realized blocks with the first two exchanged. -/
def swX {e : Fin (n + 2) → ℕ} (X : ∀ b, dglBlock.Xr (e b + 1)) : ∀ b, dglBlock.Xr (swE e b + 1) :=
  Fin.cons (α := fun b => dglBlock.Xr (swE e b + 1)) (X 1)
    (Fin.cons (α := fun b : Fin (n + 1) => dglBlock.Xr (swE e b.succ + 1)) (X 0) fun i => X i.succ.succ)

/-- The coordinate permutation exchanging the coordinate blocks of the first two blocks. -/
def swPerm : (n : ℕ) → (e : Fin (n + 2) → ℕ) → Equiv.Perm (Fin (gradeN (n + 1) e + 1))
  | 0, e => blockSwap (e 0 + 1) (e 1 + 1)
  | m + 1, e => Equiv.permCongr (finCongr (Nat.add_assoc (e 0 + 1) (e 1 + 1) (gradeN m (fun i => e i.succ.succ) + 1)))
      (Equiv.Perm.blockSum₂ (blockSwap (e 0 + 1) (e 1 + 1))
        (1 : Equiv.Perm (Fin (gradeN m (fun i => e i.succ.succ) + 1))))

/-- The block-swap coordinate permutation of `(a+1) + (b+1)` coordinates followed by `g+1` fixed ones. -/
def swPerm3 (a b g : ℕ) : Equiv.Perm (Fin (a + 1 + (b + 1 + (g + 1)))) :=
  Equiv.permCongr (finCongr (Nat.add_assoc (a + 1) (b + 1) (g + 1)))
    (Equiv.Perm.blockSum₂ (blockSwap (a + 1) (b + 1)) (1 : Equiv.Perm (Fin (g + 1))))

/-- **The realized symmetry on the first two of three tensor factors.** -/
theorem swap_core (a b g : ℕ) (x : dglBlock.Xr (a + 1)) (y : dglBlock.Xr (b + 1)) (R : dglBlock.Xr (g + 1)) :
    HEq (dglBlock.tXR (b + 1) (a + 1 + (g + 1)) y (dglBlock.tXR (a + 1) (g + 1) x R))
      (dglBlock.actR (a + 1 + (b + 1 + (g + 1))) (dglBlock.tXR (a + 1) (b + 1 + (g + 1)) x
        (dglBlock.tXR (b + 1) (g + 1) y R)) ((glPtMulEquiv (a + 1 + (b + 1 + g) + 1)).symm (monoGL (swPerm3 a b g) fun _ => 1))) := by
  have s1 : HEq (dglBlock.tXR (b + 1) (a + 1 + (g + 1)) y (dglBlock.tXR (a + 1) (g + 1) x R))
      (dglBlock.tXR (b + 1 + (a + 1)) (g + 1) (dglBlock.tXR (b + 1) (a + 1) y x) R) := by
    rw [← BlockPres.tXR_assoc (B := dglBlock)]
    exact eqRec_heq _ _
  have s2 : HEq (dglBlock.tXR (b + 1) (a + 1) y x)
      (dglBlock.actR (a + 1 + (b + 1)) (dglBlock.tXR (a + 1) (b + 1) x y) (dglBlock.sigR (a + 1) (b + 1) x y)) := by
    rw [BlockPres.sigR_tgt]
    exact (eqRec_heq _ _).symm
  have s3 := heq_tXR (Nat.add_comm (b + 1) (a + 1)) R s2
  have s4 : dglBlock.tXR (a + 1 + (b + 1)) (g + 1)
      (dglBlock.actR (a + 1 + (b + 1)) (dglBlock.tXR (a + 1) (b + 1) x y) (dglBlock.sigR (a + 1) (b + 1) x y)) R =
      dglBlock.actR (a + 1 + (b + 1) + (g + 1)) (dglBlock.tXR (a + 1 + (b + 1)) (g + 1) (dglBlock.tXR (a + 1) (b + 1) x y) R)
        (tGAn (dglBlock.sigR (a + 1) (b + 1) x y) (1 : PDGL.GP (g + 1))) := by
    conv_lhs => rw [← BlockPres.actR_one (B := dglBlock) (g + 1) R]
    exact BlockPres.tXR_act (B := dglBlock) _ _ _ _ _ _
  have s5 : HEq (dglBlock.tXR (a + 1 + (b + 1)) (g + 1) (dglBlock.tXR (a + 1) (b + 1) x y) R)
      (dglBlock.tXR (a + 1) (b + 1 + (g + 1)) x (dglBlock.tXR (b + 1) (g + 1) y R)) := by
    rw [← BlockPres.tXR_assoc (B := dglBlock)]
    exact (eqRec_heq _ _).symm
  have hb : (StableAdams.AlgebraicPermutativeCategories.blockGL (monoGL (blockSwap (a + 1) (b + 1)) (fun _ => (1 : ℂˣ)), (1 : GL (Fin (g + 1)) ℂ)) :
      GL (Fin (a + 1 + (b + 1) + (g + 1))) ℂ) =
      monoGL (Equiv.Perm.blockSum₂ (blockSwap (a + 1) (b + 1)) (1 : Equiv.Perm (Fin (g + 1))))
        fun _ => 1 := by
    apply Units.ext
    show StableAdams.AlgebraicPermutativeCategories.blockMat (monoMat (blockSwap (a + 1) (b + 1)) fun _ => (1 : ℂ))
      (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) = _
    rw [one_eq_monoMat, blockMat_monoMat_one]
    rfl
  have hL : glPtMulEquiv (a + 1 + (b + 1) + g + 1)
      (tGAn (dglBlock.sigR (a + 1) (b + 1) x y) (1 : PDGL.GP (g + 1))) =
      monoGL (Equiv.Perm.blockSum₂ (blockSwap (a + 1) (b + 1)) (1 : Equiv.Perm (Fin (g + 1))))
        fun _ => 1 := by
    erw [glPtMulEquiv_tGAn, glPt_sigR, map_one]
    exact hb
  have hR : glPtMulEquiv (a + 1 + (b + 1 + g) + 1)
      ((glPtMulEquiv (a + 1 + (b + 1 + g) + 1)).symm (monoGL (swPerm3 a b g) fun _ => 1)) =
      monoGL (swPerm3 a b g) fun _ => 1 := MulEquiv.apply_symm_apply _ _
  have s6 : HEq (tGAn (dglBlock.sigR (a + 1) (b + 1) x y) (1 : PDGL.GP (g + 1)))
      ((glPtMulEquiv (a + 1 + (b + 1 + g) + 1)).symm (monoGL (swPerm3 a b g) fun _ => 1)) :=
    heq_label (k := a + 1 + (b + 1) + g) (k' := a + 1 + (b + 1 + g)) (by omega) _ _
      ((heq_of_eq hL).trans ((heq_monoGL (Nat.add_assoc (a + 1) (b + 1) (g + 1)) _).trans (heq_of_eq hR.symm)))
  exact s1.trans (s3.trans ((heq_of_eq s4).trans (heq_actR (Nat.add_assoc (a + 1) (b + 1) (g + 1)) s5 s6)))

/-- **Exchanging the first two blocks: the realized symmetry.** -/
theorem tensN_swap01 : ∀ (n : ℕ) (e : Fin (n + 2) → ℕ) (X : ∀ b, dglBlock.Xr (e b + 1)),
    HEq (tensN (n + 1) (swE e) (swX X))
      (dglBlock.actR _ (tensN (n + 1) e X) ((glPtMulEquiv _).symm (monoGL (swPerm n e) fun _ => 1)))
  | 0, e, X => by
    show HEq (dglBlock.tXR (e 1 + 1) (e 0 + 1) (X 1) (X 0)) _
    have h1 : ((glPtMulEquiv (e 0 + 1 + (e 1 + 1))).symm (monoGL (blockSwap (e 0 + 1) (e 1 + 1)) fun _ => 1) :
        PDGL.GP (e 0 + 1 + (e 1 + 1))) = dglBlock.sigR (e 0 + 1) (e 1 + 1) (X 0) (X 1) := by
      apply (glPtMulEquiv (e 0 + 1 + (e 1 + 1))).injective
      erw [MulEquiv.apply_symm_apply, glPt_sigR]
    show HEq _ (dglBlock.actR (e 0 + 1 + (e 1 + 1)) (dglBlock.tXR (e 0 + 1) (e 1 + 1) (X 0) (X 1))
      ((glPtMulEquiv (e 0 + 1 + (e 1 + 1))).symm (monoGL (blockSwap (e 0 + 1) (e 1 + 1)) fun _ => 1)))
    rw [h1, BlockPres.sigR_tgt]
    exact (eqRec_heq _ _).symm
  | m + 1, e, X =>
    swap_core (e 0) (e 1) (gradeN m (fun i => e i.succ.succ)) (X 0) (X 1)
      (tensN m (fun i => e i.succ.succ) fun i => X i.succ.succ)

end StableAdams.ArithmeticFractureSquare.Coherent
