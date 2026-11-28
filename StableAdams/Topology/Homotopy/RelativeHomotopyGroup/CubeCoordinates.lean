module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.GroupStructure
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Relative cube conventions

The relative cube groups are
`π_rel d X A a = StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup d X A a`; this file states
their conventions by explicit equalities:

* coordinates: `I^(Fin (e + 1))` is `I^e × I` with the distinguished coordinate `t` LAST,
  `Cube.splitAtLastComm.symm (x, t) = Fin.snoc x t`;
* a relative cube is a map `b : I^e × I → X` with `b (x, 1) ∈ A` (last top face) and
  `b (x, t) = a` on the jar `(∂I^e × I) ∪ (I^e × {0})` (`relCube_mem_iff_prod`); homotopies are
  those through cubes with the same constraints (`relCube_homotopic_iff`);
* `j` regards an absolute cube as relative (`jStarGen_val`, `jStar_mk_eq`).
-/

open scoped unitInterval Topology Topology.Homotopy

universe u v

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

/-! ### Coordinates: the distinguished coordinate is last -/

theorem splitAtLastComm_symm_apply {e : ℕ} (x : I^ Fin e) (t : I) :
    (Cube.splitAtLastComm (n := e)).symm (x, t) = Fin.snoc x t := by
  funext i
  change Cube.splitAtLast.symm (t, x) i = _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    exact Cube.splitAtLast_symm_apply_last t x
  · rw [Fin.snoc_castSucc, Cube.splitAtLast_symm_apply_eq_of_neq_last t x _ (Fin.castSucc_ne_last j)]
    rfl

/-- The top-face inclusion is `x ↦ (x, 1)`. -/
theorem inclToTop_eq_snoc {e : ℕ} (x : I^ Fin e) : Cube.inclToTop x = Fin.snoc x 1 := by
  rw [← splitAtLastComm_symm_apply]
  rfl

/-- Boundary of `I^e × I` in product coordinates. -/
theorem snoc_mem_boundary_iff {e : ℕ} (x : I^ Fin e) (t : I) :
    (Fin.snoc x t : I^ Fin (e + 1)) ∈ Cube.boundary (Fin (e + 1)) ↔
      x ∈ (∂I^e) ∨ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases ?_ (fun j hj => ?_) i hi
    · intro h; simp only [Fin.snoc_last] at h; exact Or.inr h
    · simp only [Fin.snoc_castSucc] at hj; exact Or.inl ⟨j, hj⟩
  · rintro (⟨j, hj⟩ | h)
    · exact ⟨j.castSucc, by simpa only [Fin.snoc_castSucc] using hj⟩
    · exact ⟨Fin.last e, by simpa only [Fin.snoc_last] using h⟩

/-- The jar of `I^e × I` in product coordinates: `(∂I^e × I) ∪ (I^e × {0})`. -/
theorem snoc_mem_boundaryJar_iff {e : ℕ} (x : I^ Fin e) (t : I) :
    (Fin.snoc x t : I^ Fin (e + 1)) ∈ Cube.boundaryJar (e + 1) ↔ x ∈ (∂I^e) ∨ t = 0 := by
  rw [Cube.mem_boundaryJar_iff_splitAtLast]
  have h1 : (Cube.splitAtLast (Fin.snoc x t : I^ Fin (e + 1))).fst = t := by
    rw [Cube.splitAtLast_fst_eq, Fin.snoc_last]
  have h2 : (Cube.splitAtLast (Fin.snoc x t : I^ Fin (e + 1))).snd = x := by
    funext j
    rw [Cube.splitAtLast_snd_apply_eq, Fin.snoc_castSucc]
  rw [h1, h2, or_comm]

/-! ### Relative cubes in product form -/

section Pair

variable {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

/-- The product-form constraints on `b : I^e × I → X`: last top face in `A`, jar at `a`. -/
def ProdRelCube (e : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (a : A) :
    Set C((I^ Fin e) × I, X) :=
  {b | (∀ x, b (x, 1) ∈ A) ∧ (∀ x ∈ ∂I^e, ∀ t, b (x, t) = a) ∧ ∀ x, b (x, 0) = a}

/-- Product form of a cube on `I^(e+1)`. -/
def toProd {e : ℕ} (f : C(I^ Fin (e + 1), X)) : C((I^ Fin e) × I, X) :=
  f.comp ((Cube.splitAtLastComm (n := e)).symm : C((I^ Fin e) × I, I^ Fin (e + 1)))

theorem toProd_apply {e : ℕ} (f : C(I^ Fin (e + 1), X)) (x : I^ Fin e) (t : I) :
    toProd f (x, t) = f (Fin.snoc x t) := by
  change f ((Cube.splitAtLastComm (n := e)).symm (x, t)) = _
  rw [splitAtLastComm_symm_apply]

/-- **Relative cubes**: `f ∈ RelGenLoop (e+1) X A a` iff, in coordinates `(x, t)` with `t`
last, `f (x, 1) ∈ A` and `f` sends the jar `(∂I^e × I) ∪ (I^e × {0})` to `a`. -/
theorem relCube_mem_iff_prod {e : ℕ} (f : C(I^ Fin (e + 1), X)) :
    f ∈ RelGenLoop (e + 1) X A a ↔ toProd f ∈ ProdRelCube e X A a := by
  simp only [ProdRelCube, Set.mem_ofPred_eq, toProd_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => h1 _ ((snoc_mem_boundary_iff x 1).2 (Or.inr (Or.inr rfl))),
      fun x hx t => h2 _ ((snoc_mem_boundaryJar_iff x t).2 (Or.inl hx)),
      fun x => h2 _ ((snoc_mem_boundaryJar_iff x 0).2 (Or.inr rfl))⟩
  · rintro ⟨h1, h2, h3⟩
    refine RelGenLoop.mem_of_boundaryLid_and_boundaryJar f (fun y hy => ?_) (fun y hy => ?_)
    · rw [← Fin.snoc_init_self y]
      have : y (Fin.last e) = 1 := hy
      rw [this]; exact h1 _
    · rw [← Fin.snoc_init_self y] at hy ⊢
      rcases (snoc_mem_boundaryJar_iff _ _).1 hy with h | h
      · exact h2 _ h _
      · rw [h]; exact h3 _

/-- Homotopies of relative cubes are homotopies all of whose stages are relative cubes,
i.e. satisfy the same product-form constraints. -/
theorem relCube_homotopic_iff {e : ℕ} (f g : RelGenLoop (e + 1) X A a) :
    RelGenLoop.Homotopic f g ↔
      ∃ H : ContinuousMap.Homotopy (f : C(I^ Fin (e + 1), X)) g,
        ∀ s, toProd (H.curry s) ∈ ProdRelCube e X A a := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toHomotopy, fun s => (relCube_mem_iff_prod _).1 (H.prop s)⟩
  · rintro ⟨H, hH⟩
    exact ⟨⟨H, fun s => (relCube_mem_iff_prod _).2 (hH s)⟩⟩

/-- **`j`** regards an absolute boundary-based cube as a relative cube (same map). -/
theorem jStarGen_val {d : ℕ} (c : Ω^ (Fin d) X (a : X)) :
    ((RelHomotopyGroup.jStarGen (A := A) c : RelGenLoop d X A a) : C(I^ Fin d, X)) = c :=
  rfl

theorem jStar_mk_eq {d : ℕ} (c : Ω^ (Fin d) X (a : X)) :
    StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup.jStar d X A a ⟦c⟧ =
      (⟦RelHomotopyGroup.jStarGen c⟧ : π_rel d X A a) :=
  rfl

end Pair

end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
