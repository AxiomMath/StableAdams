module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.WeakEquivalence
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extending maps from boundaries into simplicial modules

For a simplicial module `G` with underlying Kan complex `U G`:

* `addH`, `subH`: the pointwise sum and difference of maps `K ⟶ U G` (natural since the
  simplicial operators of `G` are linear), compatible with precomposition and with
  postcomposition by `U` of linear maps;
* **`exists_extension_boundary`**: if `π_m(U G, 0)` is trivial (e.g. `H_m(N G) = 0`), every map
  `∂Δ[m+1] ⟶ U G` extends to `Δ[m+1]`. Proof: fill the horn `Λ[m+1, 0]` (Kan), subtract, and the
  remaining face is a sphere at `0`, null by a `RelStruct₀`;
* **`hasLiftingProperty_boundary_U`**: `U G ⟶ *` lifts against `∂Δ[d] ⟶ Δ[d]` when
  `H_{d-1}(N G) = 0` (and for `d = 0` always).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor StableAdams.ArithmeticFractureSquare.SimplicialModel

variable {R : Type u} [Ring R] {G H : SimplicialObject (ModuleCat.{u} R)}

/-! ### Pointwise operations on maps into `U G` -/

section Ops

variable {K K' : SSet.{u}}

/-- Pointwise sum of maps into a simplicial module. -/
def addH (f g : K ⟶ U G) : K ⟶ U G where
  app n := TypeCat.ofHom fun x => (f.app n x : G.obj n) + (g.app n x : G.obj n)
  naturality n n' θ := by
    ext x
    change (f.app n' (K.map θ x) : G.obj n') + g.app n' (K.map θ x) =
      (G.map θ).hom ((f.app n x : G.obj n) + g.app n x)
    rw [map_add]
    congr 1
    · exact congrArg (fun φ => φ x) (f.naturality θ)
    · exact congrArg (fun φ => φ x) (g.naturality θ)

/-- Pointwise difference of maps into a simplicial module. -/
def subH (f g : K ⟶ U G) : K ⟶ U G where
  app n := TypeCat.ofHom fun x => (f.app n x : G.obj n) - (g.app n x : G.obj n)
  naturality n n' θ := by
    ext x
    change (f.app n' (K.map θ x) : G.obj n') - g.app n' (K.map θ x) =
      (G.map θ).hom ((f.app n x : G.obj n) - g.app n x)
    rw [map_sub]
    congr 1
    · exact congrArg (fun φ => φ x) (f.naturality θ)
    · exact congrArg (fun φ => φ x) (g.naturality θ)

@[simp] lemma addH_app (f g : K ⟶ U G) (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (addH f g).app n x = (f.app n x : G.obj n) + (g.app n x : G.obj n) := rfl

@[simp] lemma subH_app (f g : K ⟶ U G) (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (subH f g).app n x = (f.app n x : G.obj n) - (g.app n x : G.obj n) := rfl

lemma comp_addH (φ : K' ⟶ K) (f g : K ⟶ U G) : φ ≫ addH f g = addH (φ ≫ f) (φ ≫ g) := rfl

lemma comp_subH (φ : K' ⟶ K) (f g : K ⟶ U G) : φ ≫ subH f g = subH (φ ≫ f) (φ ≫ g) := rfl

lemma const_zeroV_app (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (SSet.const (zeroV G) : K ⟶ U G).app n x = (0 : G.obj n) := by
  rw [SSet.const_app]
  exact map_zero (G.map _).hom

lemma subH_self (f : K ⟶ U G) : subH f f = SSet.const (zeroV G) := by
  ext n x
  change (f.app n x : G.obj n) - f.app n x = (SSet.const (zeroV G) : K ⟶ U G).app n x
  rw [sub_self, const_zeroV_app]

lemma addH_const_zero (f : K ⟶ U G) : addH f (SSet.const (zeroV G)) = f := by
  ext n x
  change (f.app n x : G.obj n) + (SSet.const (zeroV G) : K ⟶ U G).app n x = f.app n x
  rw [const_zeroV_app, add_zero]

lemma addH_subH (f g : K ⟶ U G) : addH g (subH f g) = f := by
  ext n x
  change (g.app n x : G.obj n) + ((f.app n x : G.obj n) - g.app n x) = f.app n x
  rw [add_sub_cancel]

lemma addH_comp_Umap (f g : K ⟶ U G) (ψ : G ⟶ H) :
    addH f g ≫ Umap ψ = addH (f ≫ Umap ψ) (g ≫ Umap ψ) := by
  ext n x
  exact map_add (ψ.app n).hom _ _

lemma subH_comp_Umap (f g : K ⟶ U G) (ψ : G ⟶ H) :
    subH f g ≫ Umap ψ = subH (f ≫ Umap ψ) (g ≫ Umap ψ) := by
  ext n x
  exact map_sub (ψ.app n).hom _ _

end Ops

/-! ### Faces of maps out of the boundary -/

lemma δ_comp_boundary_ι {n : ℕ} (j k : Fin (n + 3)) (hjk : j < k) :
    stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ boundary.ι.{u} j =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ boundary.ι k := by
  rw [← cancel_mono (∂Δ[n + 2]).ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
  have h : j.castPred (Fin.ne_last_of_lt hjk) ≤ k.pred (Fin.ne_zero_of_lt hjk) := by
    rw [Fin.le_def]; simp; omega
  have := stdSimplex.δ_comp_δ (n := n) h
  rw [Fin.succ_pred, Fin.castSucc_castPred] at this
  exact this.symm

/-! ### Extension from the boundary -/

/-- **Extension from the boundary.** If `π_m(U G, 0)` is trivial, every map `∂Δ[m+1] ⟶ U G`
extends to `Δ[m+1]`. -/
theorem exists_extension_boundary (m : ℕ) (hG : Subsingleton (KanCx.π (U G) m (zeroV G)))
    (t : (∂Δ[m + 1] : SSet.{u}) ⟶ U G) :
    ∃ f : Δ[m + 1] ⟶ U G, (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ f = t := by
  -- fill the horn at `0`
  let F : ∀ (j : Fin (m + 2)) (_ : j ≠ 0), Δ[m] ⟶ U G := fun j _ => boundary.ι j ≫ t
  have hF : horn.IsCompatible F := by
    obtain _ | m := m
    · trivial
    · rw [horn.isCompatible_iff]
      intro j k _ _ hjk
      simp only [F]
      rw [← Category.assoc, ← Category.assoc, δ_comp_boundary_ι j k hjk]
  let h := hF.liftOfKanComplex
  have hh : ∀ (j : Fin (m + 2)) (hj : j ≠ 0), stdSimplex.δ j ≫ h = boundary.ι j ≫ t :=
    fun j hj => hF.δ_liftOfKanComplex j hj
  -- the difference vanishes away from face `0`
  let t' := subH t ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ h)
  have ht' : ∀ j : Fin (m + 2), boundary.ι j ≫ t' =
      subH (boundary.ι j ≫ t) (stdSimplex.δ j ≫ h) := fun j => by
    rw [comp_subH, boundary.ι_ι_assoc]
  have ht'0 : ∀ (j : Fin (m + 2)) (hj : j ≠ 0), boundary.ι j ≫ t' = SSet.const (zeroV G) :=
    fun j hj => by rw [ht', hh j hj, subH_self]
  -- the remaining face is a sphere at `0`
  have hy : (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ (boundary.ι 0 ≫ t') =
      SSet.const (zeroV G) := by
    obtain _ | m := m
    · exact boundary.hom_ext₀
    · refine boundary.hom_ext fun i => ?_
      rw [boundary.ι_ι_assoc, comp_const]
      have e := δ_comp_boundary_ι (n := m) 0 i.succ (Fin.succ_pos i)
      rw [Fin.pred_succ] at e
      rw [← Category.assoc, e]
      rw [Category.assoc, ht'0 _ (Fin.succ_ne_zero i), comp_const]
  let y : (U G).PtSimplex m (zeroV G) := mkPt (zeroV G) (boundary.ι 0 ≫ t') hy
  obtain ⟨r⟩ := KanCx.π.mk_eq_mk_iff.1 (hG.elim (KanCx.π.mk y) (KanCx.π.mk RelativeMorphism.const))
  refine ⟨addH h r.map, boundary.hom_ext fun j => ?_⟩
  rw [boundary.ι_ι_assoc, comp_addH]
  by_cases hj : j = 0
  · subst hj
    have e : stdSimplex.δ 0 ≫ r.map = boundary.ι 0 ≫ t' := r.δ_castSucc_map
    rw [e, ht', addH_subH]
  · have e : stdSimplex.δ j ≫ r.map = SSet.const (zeroV G) := by
      by_cases hj1 : j = 1
      · subst hj1; exact r.δ_succ_map
      · exact r.δ_map_of_gt j (by
          have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext (by rw [h]; simp))
          rw [Fin.lt_def]; simp; omega)
    rw [e, hh j hj, addH_const_zero]

/-- Trivial `π_m(U G, 0)` from vanishing Moore homology `H_m(N G) = 0`. -/
lemma subsingleton_π_U (m : ℕ) (h : Subsingleton ((moore G).homology m)) :
    Subsingleton (KanCx.π (U G) m (zeroV G)) := by
  obtain _ | n := m
  · exact ((π0Equiv (zeroV G)).trans (piZeroEquiv G)).subsingleton
  · exact (vertexEquiv G n (zeroV G)).subsingleton

/-- **`U G ⟶ *` lifts against `∂Δ[d] ⟶ Δ[d]`** when `H_{d-1}(N G) = 0`. -/
theorem hasLiftingProperty_boundary_U (d : ℕ)
    (hd : ∀ m, m + 1 = d → Subsingleton ((moore G).homology m)) :
    HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι (terminal.from (U G)) := by
  refine ⟨fun {t b} sq => ?_⟩
  obtain _ | m := d
  · exact ⟨⟨{ l := SSet.const (zeroV G)
              fac_left := boundary.hom_ext₀
              fac_right := terminal.hom_ext _ _ }⟩⟩
  · obtain ⟨f, hf⟩ := exists_extension_boundary m (subsingleton_π_U m (hd m rfl)) t
    exact ⟨⟨{ l := f, fac_left := hf, fac_right := terminal.hom_ext _ _ }⟩⟩

end StableAdams.ArithmeticFractureSquare.BKCompleteness
