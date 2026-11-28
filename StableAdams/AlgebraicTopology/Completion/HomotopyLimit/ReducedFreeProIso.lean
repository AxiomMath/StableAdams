module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ChainRealization
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProInverse
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.Truncation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced free functor preserves uniform pro-isomorphisms on Moore homology

`ΦF : M ↦ KMod k (U M)` as an endofunctor of simplicial `k`-vector spaces. For a map `β : D ⟶ E`
of diagrams over a thin cofiltered index whose Moore homology is a uniform pro-isomorphism in every
degree (`ProKerZero ∧ ProCokerZero`), `whiskerRight β ΦF` is again one in every degree.

Proof for degree `n`: one refinement `f : j' ⟶ j` carries homology pro-inverses `h_i` in all
degrees `i ≤ n + 1` (`exists_proInverse_upTo`), realized by a simplicial map `G : E j' ⟶ D j`
(`exists_simplicial_realizing`). Then `β_{j'} ≫ G` and `D f`, and `G ≫ β_j` and `E f`, agree on
Moore homology through degree `n + 1`, so `Φ` of them agree in degree `n`
(`ΦH_eq_of_Hm_eq_upTo`); and `Φ G` is the pro-inverse of `Φ β`.

* `ΦF`; **`proZero_ΦF_of_proIso`**.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution

variable {k : Type u} [Field k]

variable (k) in
/-- **The reduced free functor** `M ↦ KMod k (U M)`. -/
def ΦF : SimplicialObject (ModuleCat.{u} k) ⥤ SimplicialObject (ModuleCat.{u} k) where
  obj M := KMod k (U M)
  map f := KMap (R := k) (Umap f)
  map_id M := by
    rw [show Umap (𝟙 M) = 𝟙 (U M) from rfl]
    exact KMap_id (R := k) _
  map_comp f g := by
    rw [show Umap (f ≫ g) = Umap f ≫ Umap g from rfl]
    exact KMap_comp (R := k) _ _

variable {I : Type u₁} [Category.{v₁} I] [Quiver.IsThin I] [IsCofiltered I]
  {D E : I ⥤ SimplicialObject (ModuleCat.{u} k)} (β : D ⟶ E)

/-- **The reduced free functor preserves uniform pro-isomorphisms on Moore homology.** -/
theorem proZero_ΦF_of_proIso (hβ : ∀ i, ProKerZero β i ∧ ProCokerZero β i) (n : ℕ) :
    ProKerZero (Functor.whiskerRight β (ΦF k)) n ∧ ProCokerZero (Functor.whiskerRight β (ΦF k)) n := by
  have key : ∀ j : I, ∃ (j' : I) (f : j' ⟶ j) (G : E.obj j' ⟶ D.obj j),
      ΦH (β.app j' ≫ G) n = ΦH (D.map f) n ∧ ΦH (G ≫ β.app j) n = ΦH (E.map f) n := fun j => by
    obtain ⟨j', f, h, hh⟩ := exists_proInverse_upTo β (n + 1) (fun i _ => hβ i) j
    obtain ⟨G, hG⟩ := exists_simplicial_realizing (E.obj j') (D.obj j) (n + 1) h
    refine ⟨j', f, G, ΦH_eq_of_Hm_eq_upTo _ _ (n + 1) (fun i hi => ?_) n (by omega),
      ΦH_eq_of_Hm_eq_upTo _ _ (n + 1) (fun i hi => ?_) n (by omega)⟩
    · rw [Hm_comp, show i = ((⟨i, by omega⟩ : Fin (n + 2)) : ℕ) from rfl, hG]
      exact (hh ⟨i, by omega⟩).1
    · rw [Hm_comp, show i = ((⟨i, by omega⟩ : Fin (n + 2)) : ℕ) from rfl, hG]
      exact (hh ⟨i, by omega⟩).2
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨j', f, G, h1, -⟩ := key j
    refine ⟨j', f, fun (c : (moore (KMod k (U (D.obj j')))).homology n) hc => ?_⟩
    change ΦH (D.map f) n c = 0
    change ΦH (β.app j') n c = 0 at hc
    rw [← h1, ΦH_comp, LinearMap.comp_apply, hc, map_zero]
  · obtain ⟨j', f, G, -, h2⟩ := key j
    refine ⟨j', f, fun (d : (moore (KMod k (U (E.obj j')))).homology n) => ⟨ΦH G n d, ?_⟩⟩
    change ΦH (β.app j) n (ΦH G n d) = ΦH (E.map f) n d
    rw [← h2, ΦH_comp, LinearMap.comp_apply]

end HolimTot

end StableAdams.EtaleHomotopyType
