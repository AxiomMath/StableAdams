module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.TruncatedCoendMap
public import StableAdams.Topology.Homotopy.DoubleMappingCylinder.WeakEquivalenceGluing
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Pushout
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Stages
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The skeletal induction for a levelwise map

For `f : W ⟶ Z` between simplicial CGWH spaces:

* `attachMap f n : P_n(W) → P_n(Z)`, `(z, t) ↦ (f z, t)`;
* `phi_natural`: the attaching maps are natural (via normal forms and `mk_eq_iff_nf`);
* `skel_square`: under the skeletal pushout homeomorphisms, `Q_n(f)` is the induced map of pushouts;
* **`isWeak_mapT`**: for proper `W`, `Z`, if `f` is levelwise weak and every `P_n(f)` is weak, then
  every stage map `Q_n(f)` is weak (induction from `Q_{-1} = ∅`, closed-HEP pushout gluing).
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval
open StableAdams.ArithmeticFractureSquare.NDR

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {W Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (f : W ⟶ Z)

theorem f_degenUnion {n : ℕ} {z : W.obj (op (SimplexCategory.mk n))} (hz : z ∈ degenUnion W n) :
    f.app _ z ∈ degenUnion Z n := by
  obtain ⟨α, y, rfl⟩ := Set.mem_iUnion.1 hz
  refine Set.mem_iUnion.2 ⟨α, f.app _ y, ?_⟩
  exact (ConcreteCategory.congr_hom (f.naturality α.hom.op) y).symm

theorem attachMap_mem (n : ℕ) (p : attachSet W n) :
    ((f.app _ p.1.1, p.1.2) : Z.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)) ∈
      attachSet Z n := by
  rcases mem_attachSet.1 p.2 with h | h
  · exact mem_attachSet.2 (Or.inl (f_degenUnion f h))
  · exact mem_attachSet.2 (Or.inr h)

/-- The induced map of attaching subspaces. -/
def attachMap (n : ℕ) : C(attachSet W n, attachSet Z n) :=
  ⟨fun p => ⟨(f.app _ p.1.1, p.1.2), attachMap_mem f n p⟩,
    Continuous.subtype_mk ((((f.app _).hom.continuous.comp continuous_fst).prodMk
      continuous_snd).comp continuous_subtype_val) _⟩

theorem nf_map (g : Gen W) {k : SimplexCategory} (w : W.obj (op k)) (v : Δ.{u} k)
    (h : mk (Z := W) g.1 g.2.1 g.2.2 = mk k w v) :
    nf (Z := Z) ⟨g.1, f.app _ g.2.1, g.2.2⟩ = nf ⟨k, f.app _ w, v⟩ := by
  rw [← mk_eq_iff_nf]
  have := congrArg (map f) h
  exact this

/-- **Naturality of the attaching map.** -/
theorem phi_natural (n : ℕ) (p : attachSet W n) :
    mapT f _ (phiFun n p) = phiFun n (attachMap f n p) := by
  set g : Gen W := ⟨SimplexCategory.mk n, p.1.1, p.1.2⟩
  have hk : ((SimplexCategory.mk (nf g).1).len : ℤ) ≤ (n : ℤ) - 1 := by
    have h := nf_lt_attach p.2
    change (nf g).1 < n at h
    simp only [SimplexCategory.len_mk]; omega
  symm
  refine phi_eq (attachMap f n p) (SimplexCategory.mk (nf g).1) hk _ _ ?_
  exact nf_map f g (nf g).2.1 (nf g).2.2 (mk_nf g)

variable (hW : IsCGWHSimplicial W) (hZ : IsCGWHSimplicial Z)

theorem skel_square (n : ℕ) :
    (mapT f n).comp ⟨skelHomeo hW n, (skelHomeo hW n).continuous⟩ =
      (⟨skelHomeo hZ n, (skelHomeo hZ n).continuous⟩ : C(_, _)).comp
        (pushMap (phi hW n) (phi hZ n) (mapT f _) ((f.app _).hom.prodMap (ContinuousMap.id _))
          (fun p hp => (attachMap f n ⟨p, hp⟩).2) fun p => phi_natural f n p) := by
  ext q
  induction q using Pushout.ind with
  | hB b => rfl
  | hX x => exact (truncMap_mapT f (by omega : (n : ℤ) - 1 ≤ n) x).symm

variable (hPW : IsProperSimplicialSpace W) (hPZ : IsProperSimplicialSpace Z)

theorem isWeak_of_isEmpty {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty Y]
    (g : C(X, Y)) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence g :=
  isWeak_of_clp fun k h _ _ => isEmptyElim (h (fun _ => 0))

include hW hZ hPW hPZ in
theorem isWeak_mapT_succ (hf : ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f.app n).hom) (n : ℕ)
    (hPn : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (attachMap f n))
    (ih : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (mapT f ((n : ℤ) - 1))) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (mapT f n) := by
  have hpush := isWeak_pushMap (phi hW n) (phi hZ n) (mapT f _)
    ((f.app _).hom.prodMap (ContinuousMap.id _)) (fun p hp => (attachMap f n ⟨p, hp⟩).2)
    (fun p => phi_natural f n p) (isClosed_attachSet hW n) (isClosed_attachSet hZ n) ih hPn
    (isWeak_prodMap (hf _) StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id)
    (isClosedHEP_attachSet hW hPW n) (isClosedHEP_attachSet hZ hPZ n)
  exact isWeak_of_square (skel_square f hW hZ n) (isWeak_of_homeomorph _)
    (isWeak_of_homeomorph _) hpush

include hW hZ hPW hPZ in
/-- **The skeletal induction**: all stage maps are weak equivalences. -/
theorem isWeak_mapT (hf : ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f.app n).hom)
    (hP : ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (attachMap f n)) :
    ∀ n : ℕ, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (mapT f n) := by
  intro n
  induction n with
  | zero =>
    refine isWeak_mapT_succ f hW hZ hPW hPZ hf 0 (hP 0) ?_
    haveI : IsEmpty (QT Z (((0 : ℕ) : ℤ) - 1)) := isEmpty_QT_of_neg (by omega)
    exact isWeak_of_isEmpty _
  | succ n ih =>
    refine isWeak_mapT_succ f hW hZ hPW hPZ hf (n + 1) (hP (n + 1)) ?_
    have : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    rw [this]
    exact ih

end StableAdams.SimplicialSpaceRealization
