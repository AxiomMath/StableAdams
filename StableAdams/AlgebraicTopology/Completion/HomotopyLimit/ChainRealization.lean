module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.AcyclicCone
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realizing homology maps by chain maps and simplicial maps over a field

Over a field `k`, any family of linear maps `H_i(C) → H_i(D)` for `i ≤ m` between the homology of
chain complexes of `k`-vector spaces is induced by a chain map: extend the class map
`Z_i(C) → H_i(C)` to `p_i : C_i → H_i(C)`, choose a section `s_i : H_i(D) → Z_i(D)`, and take
`g_i = s_i ∘ h_i ∘ p_i` (zero above `m`). Since every `g_i` lands in cycles and kills boundaries,
the `g_i` form a chain map.

* `clsL`: the class map as a linear map, with `clsL_apply`, `clsL_surjective`;
* **`exists_chainMap_realizing`**: the chain map;
* **`exists_simplicial_realizing`**: the simplicial map between simplicial `k`-vector spaces with
  prescribed Moore homology maps in degrees `≤ m` (through the full faithfulness of the normalized
  Moore complex functor, part of the Dold–Kan equivalence).
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology

variable {k : Type u} [Field k]

section chain

variable (C : ChainComplex (ModuleCat.{u} k) ℕ) (i : ℕ)

/-- The cycles in degree `i`. -/
abbrev cycK : Submodule k (C.X i) := LinearMap.ker (C.d i ((ComplexShape.down ℕ).next i)).hom

/-- **The class map `Z_i → H_i` as a linear map.** -/
def clsL : cycK C i →ₗ[k] C.homology i :=
  (C.sc i).moduleCatHomologyIso.inv.hom ∘ₗ (LinearMap.range (C.sc i).moduleCatToCycles).mkQ

lemma clsL_apply (x : cycK C i) : clsL C i x = cls C i x.1 (LinearMap.mem_ker.1 x.2) := rfl

lemma clsL_surjective : Function.Surjective (clsL C i) := fun h => by
  obtain ⟨x, hx, rfl⟩ := cls_surjective C i h
  exact ⟨⟨x, LinearMap.mem_ker.2 hx⟩, rfl⟩

variable {C}

lemma dd_zero (D : ChainComplex (ModuleCat.{u} k) ℕ) (j l : ℕ) (x : D.X (j + 1)) :
    (D.d j l).hom ((D.d (j + 1) j).hom x) = 0 :=
  d_d_apply D (j + 1) j l x

lemma cls_d_eq_zero {D : ChainComplex (ModuleCat.{u} k) ℕ} (j : ℕ) (x : D.X (j + 1)) :
    cls D j ((D.d (j + 1) j).hom x)
      (dd_zero D j _ x) = 0 := by
  have h := (cls_eq_cls_iff D j (ChainComplex.prev ℕ j) ((D.d (j + 1) j).hom x) 0
    (dd_zero D j _ x)
    (map_zero _)).2 ⟨x, (sub_zero _).symm⟩
  rw [h]
  have : (⟨0, LinearMap.mem_ker.2 (map_zero _)⟩ : cycK D j) = 0 := rfl
  have h0 := (clsL D j).map_zero
  rw [← this] at h0
  exact h0

end chain

/-- **Homology maps in degrees `≤ m` are induced by a chain map.** -/
theorem exists_chainMap_realizing (C D : ChainComplex (ModuleCat.{u} k) ℕ) (m : ℕ)
    (h : ∀ i : Fin (m + 1), C.homology i →ₗ[k] D.homology i) :
    ∃ g : C ⟶ D, ∀ i : Fin (m + 1), (HomologicalComplex.homologyMap g i).hom = h i := by
  classical
  have hp := fun i : ℕ => LinearMap.exists_extend (clsL C i)
  choose p hp using hp
  have hs := fun i : ℕ => (clsL D i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (clsL_surjective D i))
  choose s hs using hs
  let h' : ∀ i : ℕ, C.homology i →ₗ[k] D.homology i := fun i =>
    if hi : i < m + 1 then h ⟨i, hi⟩ else 0
  let g : ∀ i : ℕ, C.X i →ₗ[k] D.X i := fun i =>
    (cycK D i).subtype ∘ₗ s i ∘ₗ h' i ∘ₗ p i
  have hpcls : ∀ i (x : C.X i) (hx : (C.d i ((ComplexShape.down ℕ).next i)).hom x = 0),
      p i x = cls C i x hx := fun i x hx =>
    LinearMap.congr_fun (hp i) ⟨x, LinearMap.mem_ker.2 hx⟩
  have hscls : ∀ i (y : D.homology i), cls D i (s i y).1 (LinearMap.mem_ker.1 (s i y).2) = y :=
    fun i y => LinearMap.congr_fun (hs i) y
  have hcomm : ∀ j (x : C.X (j + 1)), (D.d (j + 1) j).hom (g (j + 1) x) =
      g j ((C.d (j + 1) j).hom x) := fun j x => by
    have h1 : (D.d (j + 1) j).hom (g (j + 1) x) = 0 := by
      rw [← d_next_eq_zero_iff D (j + 1) (ChainComplex.next_nat_succ j)]
      exact LinearMap.mem_ker.1 (s (j + 1) _).2
    rw [h1]
    change 0 = ((s j) (h' j (p j ((C.d (j + 1) j).hom x)))).1
    rw [hpcls j _ (dd_zero C j _ x),
      cls_d_eq_zero, map_zero, map_zero]
    rfl
  let G : C ⟶ D := ChainComplex.ofHom (fun i => ModuleCat.ofHom (g i)) fun i => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact hcomm i x
  refine ⟨G, fun i => LinearMap.ext fun c => ?_⟩
  obtain ⟨x, hx, rfl⟩ := cls_surjective C i c
  rw [cls_naturality]
  have hG : (G.f i).hom x = (s i (h' i (p i x))).1 := rfl
  rw [cls_congr D i hG _ (LinearMap.mem_ker.1 (s i _).2), hscls, hpcls i x hx]
  simp [h', Nat.lt_succ_iff.1 i.2]

/-- **Moore homology maps in degrees `≤ m` between simplicial `k`-vector spaces are induced by a
simplicial map.** -/
theorem exists_simplicial_realizing (M M' : SimplicialObject (ModuleCat.{u} k)) (m : ℕ)
    (h : ∀ i : Fin (m + 1), (moore M).homology i →ₗ[k] (moore M').homology i) :
    ∃ G : M ⟶ M', ∀ i : Fin (m + 1), Hm G i = h i := by
  obtain ⟨g, hg⟩ := exists_chainMap_realizing (moore M) (moore M') m h
  refine ⟨(dkE (R := k)).functor.preimage g, fun i => ?_⟩
  have : (normalizedMooreComplex (ModuleCat.{u} k)).map ((dkE (R := k)).functor.preimage g) = g :=
    (dkE (R := k)).functor.map_preimage g
  rw [Hm, this, hg]

end HolimTot

end StableAdams.EtaleHomotopyType
