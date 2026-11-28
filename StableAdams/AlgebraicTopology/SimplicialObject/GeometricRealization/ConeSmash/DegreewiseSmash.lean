module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.FiniteSmashProduct
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.IntervalCone
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd

@[expose] public section

/-!
# The degreewise smash of split interval cones and the forward comparison

For a family `fⱼ : Uⱼ → Aⱼ` indexed by any type `ι`:

* `coneSmash f : SimplexCategoryᵒᵖ ⥤ TopCat`, the **degreewise smash** of the cones `C(fⱼ)`:
  in degree `s` the `k`-product smash `⋀ⱼ C(fⱼ)_s` (`DPt`);
* **`smashFwd f : C(Q (coneSmash f), KSmash (MCone ∘ f))`**, the forward coordinate map, sending a
  generator `(x, t)` to `(fwdⱼ(xⱼ, t))ⱼ`: all interval coordinates `t_j = ∑_{a_j(r)=1} t_r` at once.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {ι : Type} {U A : ι → Type u} [∀ j, TopologicalSpace (U j)]
  [∀ j, TopologicalSpace (A j)] (f : ∀ j, C(U j, A j))

/-- The cone point type of factor `j`. -/
abbrev CP (j : ι) (s : SimplexCategory) : Type u := ConePt (U := U j) (A := A j) s

/-- Degree `s` of the degreewise smash. -/
abbrev DPt (s : SimplexCategory) : Type u :=
  KSmash (fun j => CP (U := U) (A := A) j s) fun _ => Sum.inl ()

/-- The operator of the degreewise smash. -/
def dMap {s s' : SimplexCategory} (θ : s' ⟶ s) : C(DPt (U := U) (A := A) s, DPt (U := U) (A := A) s') :=
  smashMap (fun j => ⟨coneMapFun (f j) θ, continuous_coneMapFun (f j) θ⟩) fun _ => rfl

@[simp] theorem dMap_smashOf {s s' : SimplexCategory} (θ : s' ⟶ s) (x : ∀ j, CP (U := U) (A := A) j s) :
    dMap f θ (smashOf x) = smashOf fun j => coneMapFun (f j) θ (x j) := rfl

/-- **The degreewise smash `⋀ⱼ C(fⱼ)`** as a simplicial space. -/
def coneSmash : SimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj s := TopCat.of (DPt (U := U) (A := A) s.unop)
  map θ := TopCat.ofHom (dMap f θ.unop)
  map_id s := by
    ext d
    obtain ⟨x, rfl⟩ := smashOf_surjective d
    change smashOf (fun j => coneMapFun (f j) (𝟙 s.unop) (x j)) = smashOf x
    simp only [coneMapFun_id, id]
  map_comp θ θ' := by
    ext d
    obtain ⟨x, rfl⟩ := smashOf_surjective d
    change smashOf (fun j => coneMapFun (f j) (θ'.unop ≫ θ.unop) (x j)) =
      smashOf (fun j => coneMapFun (f j) θ'.unop (coneMapFun (f j) θ.unop (x j)))
    simp only [coneMapFun_comp, Function.comp_apply]

theorem coneSmash_map_smashOf {s s' : SimplexCategory} (θ : s' ⟶ s)
    (x : ∀ j, CP (U := U) (A := A) j s) :
    (coneSmash f).map θ.op (smashOf x) = smashOf fun j => coneMapFun (f j) θ (x j) := rfl

/-- The right side: the `k`-product smash of the mapping cones. -/
abbrev MSmash : Type u := KSmash (fun j => MCone (f j)) fun _ => mcBase

/-- The forward map on kified tuples. -/
def fwd0 (s : SimplexCategory) (p : kify.{u} (∀ j, CP (U := U) (A := A) j s) × Δ.{u} s) : MSmash f :=
  smashOf fun j => fwdFun (f j) s (WithGeneratedByTopology.equiv p.1 j, p.2)

theorem continuous_fwd0 (s : SimplexCategory) : Continuous (fwd0 f s) := by
  haveI : IsGeneratedBy tests.{u} (kify.{u} (∀ j, CP (U := U) (A := A) j s) × Δ.{u} s) :=
    isGeneratedBy_prod (Δ.{u} s)
  refine smashMk.continuous.comp (continuous_kifyPi_of fun j => ?_)
  exact (continuous_fwdFun (f j) s).comp
    (((continuous_kifyPi_apply j).comp continuous_fst).prodMk continuous_snd)

theorem fwd0_wedge (s : SimplexCategory) (p : kify.{u} (∀ j, CP (U := U) (A := A) j s))
    (hp : p ∈ fatWedge _ (fun _ => Sum.inl ())) (t : Δ.{u} s) : fwd0 f s (p, t) = smashBase _ _ := by
  obtain ⟨j, hj⟩ := hp
  refine smashOf_of_mem (j := j) ?_
  change fwdFun (f j) s (WithGeneratedByTopology.equiv p j, t) = mcBase
  rw [hj]; rfl

/-- The forward map in degree `s`. -/
def fwdS (s : SimplexCategory) : C(DPt (U := U) (A := A) s × Δ.{u} s, MSmash f) where
  toFun q := Quot.lift (fun p => fwd0 f s (p, q.2)) (fun p p' h => by
      rw [fwd0_wedge f s p h.1, fwd0_wedge f s p' h.2]) q.1
  continuous_toFun := by
    refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id (isQuotientMap_smashMk (X := fun j => CP (U := U)
      (A := A) j s) (b := fun _ => Sum.inl ())) _ ?_
    exact continuous_fwd0 f s

@[simp] theorem fwdS_smashOf (s : SimplexCategory) (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s) :
    fwdS f s (smashOf x, t) = smashOf fun j => fwdFun (f j) s (x j, t) := rfl

/-- **The forward comparison** `Q(⋀ⱼ C(fⱼ)) → ⋀ⱼ M(fⱼ)`. -/
def smashFwd : C(Q (coneSmash f), MSmash f) :=
  lift (Z := coneSmash f) (fun s => fwdS f s) fun {m s} θ d t => by
    obtain ⟨x, rfl⟩ := smashOf_surjective d
    change fwdS f m (smashOf fun j => coneMapFun (f j) θ (x j), t) = fwdS f s (smashOf x, simplexMap θ t)
    simp only [fwdS_smashOf]
    congr 1
    funext j
    exact fwdFun_compat (f j) θ (x j) t

@[simp] theorem smashFwd_mk (s : SimplexCategory) (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s) :
    smashFwd f (mk (Z := coneSmash f) s (smashOf x) t) = smashOf fun j => fwdFun (f j) s (x j, t) :=
  rfl

end StableAdams.SimplicialSpaceRealization
