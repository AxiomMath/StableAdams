/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberExact
public import Mathlib.Order.CompletePartialOrder
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite pushforward preserves bijective germ maps on evenly covered opens

Let `f : X ⟶ Y` be closed with finite, fibre-separated fibres (`IsFiniteClosed`), `F` an abelian sheaf on
`X`, and `U ∋ y` an open of `Y` whose preimage is the disjoint union of sheets `V x`, one through each point `x` of
the fibre over `y`. Suppose each germ map `F(V x) ⟶ F_x` is bijective. Then:

* **`push_germ_bijective`**: the germ map `(f_* F)(U) ⟶ (f_* F)_y` is bijective.

The proof goes through the stalk product `(f_* F)_y ≅ ∏_{x} F_x` (`stalkProd`). Sections over `f⁻¹ U` are
determined by their restrictions to the sheets, and families of sections on the disjoint sheets glue.

This is the stability of the local-system condition (`presheafLocSys`: germ maps bijective on a
basis) under finite pushforward along the covering locus of a finite map. In the base induction over the bad locus
it carries the `i'`-part `ν_* i'^* F` to `ℂ^{m'}` along `ν : {δ = 0} → ℂ^{m'}`, with no
curve-family structure on the restricted algebra.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (F : TopCat.Sheaf AddCommGrpCat.{0} X)

/-- **Germ maps of a finite pushforward are bijective on evenly covered opens with bijective sheets.** -/
theorem push_germ_bijective (hf : IsFiniteClosed f) (U : Opens Y) (y : Y) (hy : y ∈ U)
    (V : Fib f y → Opens X) (hxV : ∀ x, x.1 ∈ V x) (hVU : ∀ x, V x ≤ (Opens.map f).obj U)
    (hcov : ∀ z ∈ (Opens.map f).obj U, ∃ x, z ∈ V x)
    (hdisj : ∀ a b, a ≠ b → Disjoint (V a : Set X) (V b))
    (hbij : ∀ x, Function.Bijective (F.presheaf.germ (V x) x.1 (hxV x))) :
    Function.Bijective ((f _* F.presheaf).germ U y hy) := by
  have := hf.finite_fib y
  let W : Opens X := (Opens.map f).obj U
  let ψ : ToType (F.presheaf.obj (op W)) → ∀ x : Fib f y, ToType (F.presheaf.stalk x.1) :=
    fun s x => F.presheaf.germ W x.1 (hVU x (hxV x)) s
  have hres : ∀ x (s : ToType (F.presheaf.obj (op W))),
      F.presheaf.germ (V x) x.1 (hxV x) (F.presheaf.map (homOfLE (hVU x)).op s) = ψ s x :=
    fun x s => F.presheaf.germ_res_apply (homOfLE (hVU x)) x.1 (hxV x) s
  have hψ : Function.Bijective ψ := by
    constructor
    · intro s t hst
      refine F.eq_of_locally_eq' V W (fun x => homOfLE (hVU x)) (fun z hz => ?_) s t fun x => ?_
      · obtain ⟨x, hx⟩ := hcov z hz
        exact Opens.mem_iSup.2 ⟨x, hx⟩
      · apply (hbij x).1
        rw [hres, hres, hst]
    · intro e
      choose t ht using fun x => (hbij x).2 (e x)
      have hcompat : TopCat.Presheaf.IsCompatible F.1 V t := by
        intro a b
        by_cases hab : a = b
        · subst hab
          rfl
        · apply sheaf_sec_eq_of_empty
          intro z hz
          exact Set.disjoint_left.1 (hdisj a b hab) hz.1 hz.2
      obtain ⟨g, hg, -⟩ := F.existsUnique_gluing V t hcompat
      have hWO : W ≤ ⨆ x, V x := fun z hz => by
        obtain ⟨x, hx⟩ := hcov z hz
        exact Opens.mem_iSup.2 ⟨x, hx⟩
      refine ⟨F.1.map (homOfLE hWO).op g, funext fun x => ?_⟩
      have e1 := F.presheaf.germ_res_apply (homOfLE hWO) x.1 (hVU x (hxV x)) g
      have e2 := F.presheaf.germ_res_apply (Opens.leSupr V x) x.1 (hxV x) g
      change F.presheaf.germ W x.1 _ (F.presheaf.map (homOfLE hWO).op g) = e x
      rw [e1, ← e2, hg x, ht x]
  have hP : Function.Bijective (stalkProd f F y) :=
    stalkProd_bijective f F y hf.isClosedMap hf.fibreSeparated
  have hE : Function.Bijective (Concrete.productEquiv (fun x : Fib f y => F.presheaf.stalk x.1)) :=
    (Concrete.productEquiv _).bijective
  have hcomp : (Concrete.productEquiv (fun x : Fib f y => F.presheaf.stalk x.1)) ∘ (stalkProd f F y) ∘
      ((f _* F.presheaf).germ U y hy) = ψ := by
    funext s
    funext x
    change (Concrete.productEquiv _) (stalkProd f F y ((f _* F.presheaf).germ U y hy s)) x = _
    rw [Concrete.productEquiv_apply_apply, germ_stalkProd_π_apply]
  rw [← hcomp] at hψ
  have h2 : Function.Bijective ((Concrete.productEquiv (fun x : Fib f y => F.presheaf.stalk x.1)) ∘
      (stalkProd f F y)) := hE.comp hP
  exact (Function.Bijective.of_comp_iff' h2 _).1 hψ

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
