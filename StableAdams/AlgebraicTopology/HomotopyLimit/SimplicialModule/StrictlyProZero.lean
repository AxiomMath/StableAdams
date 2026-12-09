module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.CofilteredWeaklyContractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strictly pro-zero diagrams have acyclic homotopy limits

Let `J` be a thin cofiltered category and `K : J ⥤ SimplicialObject (ModuleCat R)` be **strictly
pro-zero**: every `j` receives an arrow `g : j' ⟶ j` with `K.map g = 0`.

* `zeroArr K`: the full subcategory of `J × J` on the pairs `(j', j)` admitting such an arrow, with
  the source and target functors `zsrc`, `ztgt` and the tautological `zθ : zsrc ⟶ ztgt`.
* `isCofiltered_costructuredArrow_ztgt`: every comma `ztgt / j` is cofiltered (zero arrows are
  closed under composition on either side), so restriction along `ztgt` is a weak equivalence.
* The natural transformation `zθ` makes `res ztgt` homotopic to `res zsrc ≫ holim(K zθ)`
  (`HoLim.natHomotopy`), and `holim(K zθ)` is the underlying map of the **zero** map of module-valued
  homotopy limits (`holimMIso`). A weak equivalence that is the zero map of simplicial modules forces
  the source to be acyclic.
* **`holimM_acyclic_of_strictProZero`**: `holimM K` has vanishing normalized Moore homology in every
  degree; **`mooreAcyclic_of_strictProZero`**: equivalently `MooreAcyclic (holimM K)`.

This is the strict (chain-level) form of "pro-zero diagrams have trivial derived limits". The
homology-level form needed for the actual kernel diagrams (pro-zero homology only) is not claimed.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory Limits

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

variable {R : Type u} [Ring R] {J : Type u₁} [Category.{v₁} J]
  (K : J ⥤ SimplicialObject (ModuleCat.{w} R))

/-- The pairs `(j', j)` joined by an arrow killed by `K`. -/
def zeroArrProp : ObjectProperty (J × J) := fun p => ∃ g : p.1 ⟶ p.2, K.map g = 0

/-- The category of arrows killed by `K` (as a full subcategory of `J × J`). -/
abbrev zeroArr := (zeroArrProp K).FullSubcategory

/-- The source functor. -/
abbrev zsrc : zeroArr K ⥤ J := (zeroArrProp K).ι ⋙ CategoryTheory.Prod.fst J J

/-- The target functor. -/
abbrev ztgt : zeroArr K ⥤ J := (zeroArrProp K).ι ⋙ CategoryTheory.Prod.snd J J

/-- The zero map induces the zero map on Moore homology. -/
lemma Hm_zero (A B : SimplicialObject (ModuleCat.{w} R)) (n : ℕ) (c : (moore A).homology n) :
    Hm (0 : A ⟶ B) n c = 0 := by
  cases n with
  | zero =>
    obtain ⟨a, rfl⟩ := clsOf₀_surjective c
    rw [homologyMap_clsOf₀, ← clsOf₀_zero]
    rfl
  | succ n =>
    obtain ⟨y, hy, rfl⟩ := clsOf_surjective c
    rw [homologyMap_clsOf _ y hy (cyc_map _ hy), ← clsOf_zero]
    exact clsOf_congr rfl _ _

variable [Quiver.IsThin J]

/-- The tautological transformation. -/
def zθ : zsrc K ⟶ ztgt K where
  app a := a.property.choose
  naturality _ _ _ := Subsingleton.elim _ _

lemma K_map_zθ (a : zeroArr K) : K.map ((zθ K).app a) = 0 := a.property.choose_spec

instance (A B : zeroArr K) : Subsingleton (A ⟶ B) :=
  ⟨fun f g => by
    apply ObjectProperty.hom_ext
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

variable [IsCofiltered J] (hK : ∀ j : J, ∃ (j' : J) (g : j' ⟶ j), K.map g = 0)

include hK in
/-- **The commas of the target functor are cofiltered.** -/
theorem isCofiltered_costructuredArrow_ztgt (j : J) : IsCofiltered (CostructuredArrow (ztgt K) j) := by
  have hsub : ∀ (A B : CostructuredArrow (ztgt K) j), Subsingleton (A ⟶ B) := fun A B =>
    ⟨fun f g => CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  have hne : Nonempty (CostructuredArrow (ztgt K) j) := by
    obtain ⟨j', g, hg⟩ := hK j
    exact ⟨CostructuredArrow.mk (show (ztgt K).obj ⟨(j', j), g, hg⟩ ⟶ j from 𝟙 j)⟩
  refine { cone_objs := fun A B => ?_, cone_maps := fun A B f f' => ⟨A, 𝟙 A, Subsingleton.elim _ _⟩,
           nonempty := hne }
  let y := IsCofiltered.min A.left.obj.2 B.left.obj.2
  obtain ⟨x₀, g₀, hg₀⟩ := hK y
  let x := IsCofiltered.min x₀ (IsCofiltered.min A.left.obj.1 B.left.obj.1)
  let gx : x ⟶ y := IsCofiltered.minToLeft _ _ ≫ g₀
  have hgx : K.map gx = 0 := by simp only [gx, K.map_comp, hg₀, comp_zero]
  let C : CostructuredArrow (ztgt K) j :=
    CostructuredArrow.mk (show (ztgt K).obj ⟨(x, y), gx, hgx⟩ ⟶ j from
      IsCofiltered.minToLeft _ _ ≫ A.hom)
  let xA : x ⟶ A.left.obj.1 := IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToLeft _ _
  let xB : x ⟶ B.left.obj.1 := IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToRight _ _
  exact ⟨C,
    CostructuredArrow.homMk (ObjectProperty.homMk (xA, IsCofiltered.minToLeft _ _))
      (Subsingleton.elim _ _),
    CostructuredArrow.homMk (ObjectProperty.homMk (xB, IsCofiltered.minToRight _ _))
      (Subsingleton.elim _ _), trivial⟩

include hK in
/-- **The homotopy limit of a strictly pro-zero diagram of simplicial modules is acyclic.** -/
theorem holimM_acyclic_of_strictProZero (n : ℕ) :
    Subsingleton ((moore ((holimM R J).obj K)).homology n) := by
  have : ∀ j, IsCofiltered (CostructuredArrow (ztgt K) j) :=
    isCofiltered_costructuredArrow_ztgt K hK
  have : ∀ a, SSet.KanComplex ((underD K).obj a) := fun a => kanComplex_U (K.obj a)
  have hres := holimRestrict_isWeakEquivalence_of_comma_cofiltered (ztgt K) (underD K)
  have hc := isWeakEquivalence_of_homotopy'
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences (natHomotopy (zθ K) (underD K)) hres
  -- the homotopic map is the zero map of module-valued homotopy limits
  have e : (holimMIso K).hom ≫ (holimRestrict (zsrc K) (underD K) ≫
      (holim (zeroArr K)).map (Functor.whiskerRight (zθ K) (underD K))) =
        Umap (0 : (holimM R J).obj K ⟶ (holimM R (zeroArr K)).obj (ztgt K ⋙ K)) ≫
          (holimMIso (ztgt K ⋙ K)).hom := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun l =>
      ConcreteCategory.hom_ext _ _ fun q => ?_))
    apply ULift.ext
    change ((K.map ((zθ K).app a)).app l).hom _ = 0
    rw [K_map_zθ]
    rfl
  have hF := @SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom (holimMIso K))
  have hG := @SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom (holimMIso (ztgt K ⋙ K)))
  have h0 : SSetW.IsWeakEquivalence
      (Umap (0 : (holimM R J).obj K ⟶ (holimM R (zeroArr K)).obj (ztgt K ⋙ K))) := by
    have h2 : SSetW.IsWeakEquivalence
        (Umap (0 : (holimM R J).obj K ⟶ (holimM R (zeroArr K)).obj (ztgt K ⋙ K)) ≫
          (holimMIso (ztgt K ⋙ K)).hom) := by
      rw [← e]; exact hF.comp hc
    exact SSetW.IsWeakEquivalence.of_comp_left hG h2
  have hiso := (umap_isWeak_iff_homology _).1 h0 n
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 hiso
  refine ⟨fun c c' => hb.1 ((Hm_zero _ _ n c).trans (Hm_zero _ _ n c').symm)⟩

include hK in
/-- **Strictly pro-zero diagrams have Moore-acyclic homotopy limits.** -/
theorem mooreAcyclic_of_strictProZero : MooreAcyclic ((holimM R J).obj K) :=
  (mooreAcyclic_iff_subsingleton _).2 (holimM_acyclic_of_strictProZero K hK)

end HolimTot

end StableAdams.EtaleHomotopyType
