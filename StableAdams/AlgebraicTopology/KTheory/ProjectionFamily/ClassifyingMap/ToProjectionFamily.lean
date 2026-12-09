module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.GrassmannianPath
import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classifying maps to `MS` as finite continuous projection families

The geometric half of a comparison between `VectS X = [X, MS]` and the projection-family model
(`StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionFamily`):

* `continuous_ms_entry`: the matrix entries `MS → ℂ` are continuous;
* `Good f N`: every value of `f` is a padded rank-`n` projection at the stage `N`; **`exists_good`**: over a compact
  space some stage is good for all points (rank pieces, `exists_liftG_of_compact`, finitely many ranks);
  `good_mono`, `good_comp`;
* `matF f N x`, the `N × N` truncation, and **`famOf f N h : ProjectionFamily X (Fin N)`**;
* `good_homotopy`: if a homotopy (`homR`) is good at a stage, so are its ends, and its truncation
  restricts to theirs (`matF_homR_zero`, `matF_homR_one`);
* `matF_hopfLine`: the Hopf line is the tautological family `P ↦ P` on `G(1, 2)` (`good_hopfLine`).
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap

/-! ### Entries -/

theorem continuous_ginf_entry (n i j : ℕ) : Continuous fun z : Ginf n => z.1 i j := by
  refine Union.continuous_of_stg (X := fun N => ↥(Grass n N)) (pad := padG n)
    (f := fun z : Ginf n => z.1 i j) fun N => ?_
  exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_padG n N))

theorem continuous_ms_entry (i j : ℕ) : Continuous fun p : MS => p.2.1 i j :=
  continuous_sigma fun n => continuous_ginf_entry n i j

theorem padG_fin {n N : ℕ} (Q : Grass n N) (i j : Fin N) : padG n N Q i j = Q.1 i j := by
  simp [padG, i.2, j.2]

/-! ### Stages -/

theorem exists_raise {n N : ℕ} (P : Grass n N) : ∀ k, ∃ Q : Grass n (N + k), padG n (N + k) Q = padG n N P
  | 0 => ⟨P, rfl⟩
  | k + 1 => by
    obtain ⟨Q, hQ⟩ := exists_raise P k
    exact ⟨aG Q, (padG_aG Q).trans hQ⟩

theorem exists_raise_le {n N M : ℕ} (h : N ≤ M) (P : Grass n N) : ∃ Q : Grass n M, padG n M Q = padG n N P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact exists_raise P k

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every value is a padded rank-`n` projection at the stage `N`. -/
def Good (f : C(X, MS)) (N : ℕ) : Prop :=
  ∀ x n, (f x).1 = n → ∃ Q : Grass n N, (f x).2.1 = padG n N Q

theorem good_mono {f : C(X, MS)} {N M : ℕ} (h : Good f N) (hNM : N ≤ M) : Good f M := fun x n hx => by
  obtain ⟨Q, hQ⟩ := h x n hx
  obtain ⟨Q', hQ'⟩ := exists_raise_le hNM Q
  exact ⟨Q', hQ.trans hQ'.symm⟩

theorem good_comp {f : C(X, MS)} {N : ℕ} (h : Good f N) (φ : C(Y, X)) : Good (f.comp φ) N :=
  fun y n hy => h (φ y) n hy

theorem good_piece [CompactSpace X] (f : C(X, MS)) (n : ℕ) :
    ∃ M, ∀ x, (f x).1 = n → ∃ Q : Grass n M, (f x).2.1 = padG n M Q := by
  let U : Set X := rankLocus f n
  have hU : IsClopen U := isClopen_rankLocus f n
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  let g := rankPart f n U fun z hz => hz
  obtain ⟨M, h, hh⟩ := exists_liftG_of_compact g
  refine ⟨M, fun x hx => ⟨h ⟨x, hx⟩, ?_⟩⟩
  have e : f x = ⟨n, g ⟨x, hx⟩⟩ := rankPart_spec f n U (fun z hz => hz) ⟨x, hx⟩
  rw [e]
  exact (congrArg Subtype.val (hh ⟨x, hx⟩)).symm

/-- **Over a compact space some stage is good.** -/
theorem exists_good [CompactSpace X] (f : C(X, MS)) : ∃ N, Good f N := by
  classical
  have hfin : (Set.range fun x => (f x).1).Finite :=
    (isCompact_range (continuous_rankMS f)).finite_of_discrete
  choose M hM using good_piece f
  refine ⟨hfin.toFinset.sup M, fun x n hx => ?_⟩
  have hn : n ∈ hfin.toFinset := by rw [Set.Finite.mem_toFinset]; exact ⟨x, hx⟩
  obtain ⟨Q, hQ⟩ := hM n x hx
  obtain ⟨Q', hQ'⟩ := exists_raise_le (Finset.le_sup (f := M) hn) Q
  exact ⟨Q', hQ.trans hQ'.symm⟩

/-! ### The families -/

/-- The `N × N` truncation. -/
def matF (f : C(X, MS)) (N : ℕ) (x : X) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => (f x).2.1 i j

theorem matF_eq {f : C(X, MS)} {N : ℕ} {x : X} {n : ℕ} {Q : Grass n N} (h : (f x).2.1 = padG n N Q) :
    matF f N x = Q.1 := by
  ext i j
  simp only [matF, Matrix.of_apply, h, padG_fin]

theorem isStarProjection_matF {f : C(X, MS)} {N : ℕ} (h : Good f N) (x : X) : IsStarProjection (matF f N x) := by
  obtain ⟨Q, hQ⟩ := h x _ rfl
  rw [matF_eq hQ]
  exact Q.2.1

theorem continuous_matF (f : C(X, MS)) (N : ℕ) : Continuous (matF f N) :=
  continuous_matrix fun i j => (continuous_ms_entry i j).comp f.continuous

/-- **The projection family of a classifying map at a stage.** -/
def famOfP (f : C(X, MS)) (N : ℕ) (hP : ∀ x, IsStarProjection (matF f N x)) : ProjectionFamily X (Fin N) where
  toFun := matF f N
  continuous_toFun := continuous_matF f N
  isProjection := hP

/-- **The projection family at a good stage.** -/
def famOf (f : C(X, MS)) (N : ℕ) (h : Good f N) : ProjectionFamily X (Fin N) :=
  famOfP f N (isStarProjection_matF h)

theorem famOf_apply (f : C(X, MS)) (N : ℕ) (h : Good f N) (x : X) : famOf f N h x = matF f N x := rfl

/-- The homotopy as a map on `X × I`. -/
def homR {f g : C(X, MS)} (H : f.Homotopy g) : C(X × unitInterval, MS) :=
  ⟨fun p => H (p.2, p.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩

theorem good_homotopy {f g : C(X, MS)} (H : f.Homotopy g) {N : ℕ} (h : Good (homR H) N) :
    Good f N ∧ Good g N :=
  ⟨fun x n hx => by
    have e : homR H (x, 0) = f x := H.apply_zero x
    obtain ⟨Q, hQ⟩ := h (x, 0) n (by rw [e]; exact hx)
    exact ⟨Q, by rw [← e]; exact hQ⟩,
   fun x n hx => by
    have e : homR H (x, 1) = g x := H.apply_one x
    obtain ⟨Q, hQ⟩ := h (x, 1) n (by rw [e]; exact hx)
    exact ⟨Q, by rw [← e]; exact hQ⟩⟩

theorem matF_homR_zero {f g : C(X, MS)} (H : f.Homotopy g) (N : ℕ) (x : X) :
    matF (homR H) N (x, 0) = matF f N x := by
  unfold matF; rw [show homR H (x, 0) = f x from H.apply_zero x]

theorem matF_homR_one {f g : C(X, MS)} (H : f.Homotopy g) (N : ℕ) (x : X) :
    matF (homR H) N (x, 1) = matF g N x := by
  unfold matF; rw [show homR H (x, 1) = g x from H.apply_one x]

/-! ### The Hopf line -/

theorem good_hopfLine : Good Hopf.hopfLine 2 := fun P n hn => by
  subst hn
  exact ⟨P, rfl⟩

/-- **The Hopf line is the tautological family** `P ↦ P` on `G(1, 2)`. -/
theorem matF_hopfLine (P : Grass 1 2) : matF Hopf.hopfLine 2 P = P.1 := matF_eq (n := 1) rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap
