module

public import StableAdams.Topology.Sheaves.SingularCohomology.CochainResolution
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeZero
import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochainNaturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular 0-cocycle sheaf is the constant sheaf

On a space all of whose opens are paracompact normal and whose
points have arbitrarily small open neighbourhoods `N` with every point of `N` joined to the centre inside `N`, the
sheaf `zSheaf0 = ker(Q⁰ ⟶ Q¹)` of singular 0-cocycles modulo locally zero cochains is Mathlib's constant sheaf
of `k`: constants define a map of presheaves `constZ : k ⟶ zSheaf0` which is locally injective (a constant cochain
locally zero at a point is zero) and locally surjective (a 0-cochain with locally zero coboundary is constant on
such neighbourhoods, `kerZero_joined`), hence a sheafification.

* `constQ`, `constQ_d`, `constZ`, `constZ_kIncl`, `kIncl_app_injective`;
* `isLocallyInjective_constZ`, `isLocallySurjective_constZ`;
* **`constantSheafIsoZ0`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Simplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable (k : Type) [Field k] {X : TopCat.{0}} (hX : OpensParaNormal X)

local notation "J" => Opens.grothendieckTopology X

/-- The constant `0`-cochain. -/
def constCoch (U : Opens X) : k →+ (cochPre (X := X) k 0).obj (op U) where
  toFun c := fun _ => c
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Constants as sections of `Q⁰`.** -/
def constQ : (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of k) ⟶ (qSheaf k hX 0).obj where
  app U := AddCommGrpCat.ofHom (((qMk (X := X) k 0).app U).hom.comp (constCoch k U.unop))
  naturality _ _ _ := rfl

lemma constQ_app (U : Opens X) (c : k) :
    (constQ k hX).app (op U) c = (qMk (X := X) k 0).app (op U) (constCoch k U c) := rfl

lemma simpD_const (S : SSet.{0}) (c : k) : simpD k S 0 (fun _ => c) = 0 := by
  funext s
  rw [Diag.simpD_apply', Fin.sum_univ_two]
  simp

lemma constQ_d : constQ k hX ≫ (qSheafD k hX 0).hom = 0 := by
  ext U c
  change (QuotientAddGroup.mk (simpD k _ 0 (fun _ => c)) : _ ⧸ locZero k 1 U.unop) = 0
  rw [simpD_const]
  rfl

/-- **Constants as sections of the 0-cocycle sheaf.** -/
def constZ : (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of k) ⟶ (zSheaf0 k hX).obj :=
  kernel.lift ((sheafToPresheaf J AddCommGrpCat.{0}).map (qSheafD k hX 0)) (constQ k hX) (constQ_d k hX) ≫
    (PreservesKernel.iso (sheafToPresheaf J AddCommGrpCat.{0}) (qSheafD k hX 0)).inv

lemma constZ_kIncl : constZ k hX ≫ (kIncl k hX).hom = constQ k hX := by
  unfold constZ kIncl
  change (_ ≫ _) ≫ (sheafToPresheaf J AddCommGrpCat.{0}).map (kernel.ι (qSheafD k hX 0)) = _
  rw [Category.assoc]
  erw [PreservesKernel.iso_inv_ι]
  exact kernel.lift_ι _ _ _

lemma kIncl_app_injective (U : Opens X) : Function.Injective ((kIncl k hX).hom.app (op U)) := by
  have : Mono (kIncl k hX) := mono_kIncl k hX
  have h1 : Mono ((sheafToPresheaf J AddCommGrpCat.{0}).map (kIncl k hX)) := inferInstance
  have h2 : Mono ((kIncl k hX).hom.app (op U)) := (NatTrans.mono_iff_mono_app _).1 h1 (op U)
  exact (AddCommGrpCat.mono_iff_injective _).1 h2

lemma kIncl_d_app (U : Opens X) (s : (zSheaf0 k hX).obj.obj (op U)) :
    (qD k 0).app (op U) ((kIncl k hX).hom.app (op U) s) = 0 := by
  have h := congrArg (fun φ => φ.hom.app (op U) s) (kernel.condition (qSheafD k hX 0))
  exact h

lemma constZ_app_kIncl (U : Opens X) (c : k) :
    (kIncl k hX).hom.app (op U) ((constZ k hX).app (op U) c) = (constQ k hX).app (op U) c := by
  rw [← constZ_kIncl k hX]
  rfl

/-- The vertex of a point. -/
abbrev vert {W : Opens X} (y : W) : (TopCat.toSSet.obj (TopCat.of W)) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm y

lemma vert_incl {V W : Opens X} (h : V ⟶ W) (y : V) :
    (TopCat.toSSet.map (inclOp h)).app _ (vert y) = vert ⟨y.1, leOfHom h y.2⟩ := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

lemma eq_vert {W : Opens X} (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋0⦌) :
    σ = vert (TopCat.toSSetObj₀Equiv σ) := (Equiv.symm_apply_apply _ _).symm

instance isLocallyInjective_constZ : Presheaf.IsLocallyInjective J (constZ k hX) where
  equalizerSieve_mem {U} c c' hcc := by
    intro x hx
    refine ⟨U.unop, 𝟙 _, ?_, hx⟩
    change c = c'
    have h1 := congrArg ((kIncl k hX).hom.app U) hcc
    rw [constZ_app_kIncl, constZ_app_kIncl, constQ_app, constQ_app] at h1
    have h2 := (QuotientAddGroup.eq_iff_sub_mem).1 h1
    obtain ⟨W, h, hxW, e⟩ := h2 x hx
    have := congrFun e (vert ⟨x, hxW⟩)
    change c - c' = 0 at this
    exact sub_eq_zero.1 this

variable (hpath : ∀ (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
    ∀ y ∈ N, JoinedIn (N : Set X) x y)

include hpath in
theorem isLocallySurjective_constZ : Presheaf.IsLocallySurjective J (constZ k hX) where
  imageSieve_mem {U} s := by
    intro x hx
    obtain ⟨f, hf⟩ := QuotientAddGroup.mk_surjective ((kIncl k hX).hom.app (op U) s)
    have hd := kIncl_d_app k hX U s
    rw [← hf] at hd
    have hd' : (QuotientAddGroup.mk (simpD k _ 0 f) : (cochPre (X := X) k 1).obj (op U) ⧸ locZero k 1 U) = 0 := hd
    have hloc := (QuotientAddGroup.eq_zero_iff _).1 hd'
    obtain ⟨W, hW, hxW, e⟩ := hloc x hx
    obtain ⟨N, hxN, hNW, hj⟩ := hpath x W hxW
    let g : (TopCat.toSSet.obj (TopCat.of W)) _⦋0⦌ → k := (cochPre k 0).map hW.op f
    have hg : simpD k _ 0 g = 0 := by
      have := simpD_naturality k (TopCat.toSSet.map (inclOp hW)) 0 f
      exact this.symm.trans e
    let c := f (vert ⟨x, hx⟩)
    refine ⟨N, homOfLE (hNW.trans (leOfHom hW)), ⟨c, ?_⟩, hxN⟩
    apply kIncl_app_injective k hX
    rw [constZ_app_kIncl, constQ_app]
    have nat := congrArg (fun φ => φ s) (congrArg ConcreteCategory.hom
      ((kIncl k hX).hom.naturality (homOfLE (hNW.trans (leOfHom hW))).op))
    simp only [ConcreteCategory.comp_apply] at nat
    rw [nat, ← hf]
    change (QuotientAddGroup.mk (constCoch k N c) : _ ⧸ locZero k 0 N) =
      QuotientAddGroup.mk ((cochPre k 0).map (homOfLE (hNW.trans (leOfHom hW))).op f)
    congr 1
    funext σ
    obtain ⟨γ, hγ⟩ := hj _ (TopCat.toSSetObj₀Equiv σ).2
    let γW : Path (⟨x, hxW⟩ : W) ⟨(TopCat.toSSetObj₀Equiv σ).1, hNW (TopCat.toSSetObj₀Equiv σ).2⟩ :=
      { toFun := fun t => ⟨γ t, hNW (hγ t)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have hk := Artin.kerZero_joined k g hg γW
    change c = f ((TopCat.toSSet.map (inclOp (homOfLE (hNW.trans (leOfHom hW))))).app _ σ)
    rw [eq_vert σ, vert_incl]
    have e1 : g (vert ⟨x, hxW⟩) = f (vert ⟨x, hx⟩) := by
      change f ((TopCat.toSSet.map (inclOp hW)).app _ (vert ⟨x, hxW⟩)) = _
      rw [vert_incl]
    have e2 : g (vert ⟨(TopCat.toSSetObj₀Equiv σ).1, hNW (TopCat.toSSetObj₀Equiv σ).2⟩) =
        f (vert ⟨(TopCat.toSSetObj₀Equiv σ).1, leOfHom (homOfLE (hNW.trans (leOfHom hW)))
          (TopCat.toSSetObj₀Equiv σ).2⟩) := by
      change f ((TopCat.toSSet.map (inclOp hW)).app _ _) = _
      rw [vert_incl]
    change f (vert ⟨x, hx⟩) = _
    rw [← e1, ← e2]
    exact hk

include hpath in
/-- **The constant sheaf of `k` is the sheaf of singular 0-cocycles.** -/
def constantSheafIsoZ0 :
    (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of k) ≅ zSheaf0 k hX :=
  have := isLocallySurjective_constZ k hX hpath
  @asIso _ _ _ _ ((presheafToSheaf J AddCommGrpCat.{0}).map (constZ k hX))
    (((Opens.grothendieckTopology X).W_iff (constZ k hX)).1 (((Opens.grothendieckTopology X).W_iff_isLocallyBijective (constZ k hX)).2 ⟨inferInstance, inferInstance⟩)) ≪≫
    (sheafificationIso (zSheaf0 k hX)).symm

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
