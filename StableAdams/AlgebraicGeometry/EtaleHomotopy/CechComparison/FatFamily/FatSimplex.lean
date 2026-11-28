module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.KanQuillen
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.Gluing
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fat simplex

The fat simplex `‖Δ[k]‖` is the fat (semi-simplicial) realization of the simplicial set `Δ[k]`:
its `m`-simplices are the pairs `(θ : [i] ⟶ [k], s : [m] ↠ [i])`, and an operator `φ` acts by the
image factorization of `φ ≫ s`. Equivalently, it is the left Kan extension along the inclusion of
injective maps of the restriction of `Δ[•]`.

* `fatΔ k`, functorial in `k` along all maps of `SimplexCategory` (`fatMap`);
* `fatπ k : ‖Δ[k]‖ ⟶ Δ[k]`, `(θ, s) ↦ s ≫ θ`, with the section `fatσ k`;
* `fatBd k`, the preimage of `∂Δ[k]`: the fat simplices with non-surjective `θ`;
* `fatCone k`, the cone homotopy from the vertex `0` to the identity; hence `fatΔ k` is
  contractible (`isWeakEquivalence_fatΔ_toPt`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace FatReal

/-- Raw fat simplices `(i, θ : [i] ⟶ [k], s : m ⟶ [i])`. -/
abbrev RS (k : ℕ) (m : SimplexCategory) : Type := Σ i : ℕ, (⦋i⦌ ⟶ ⦋k⦌) × (m ⟶ ⦋i⦌)

/-- **Fat simplices**: raw fat simplices with `s` surjective. -/
def FS (k : ℕ) (m : SimplexCategory) : Type := {x : RS k m // Epi x.2.2}

namespace FS

variable {k k' : ℕ} {m m' m'' : SimplexCategory}

/-- The level of a fat simplex. -/
abbrev i (x : FS k m) : ℕ := x.1.1

/-- The face part of a fat simplex. -/
abbrev θ (x : FS k m) : ⦋x.i⦌ ⟶ ⦋k⦌ := x.1.2.1

/-- The surjective part of a fat simplex. -/
abbrev s (x : FS k m) : m ⟶ ⦋x.i⦌ := x.1.2.2

instance (x : FS k m) : Epi x.s := x.2

/-- The fat simplex of a surjective `s`. -/
def mk' {i : ℕ} (θ : ⦋i⦌ ⟶ ⦋k⦌) (s : m ⟶ ⦋i⦌) [Epi s] : FS k m := ⟨⟨i, θ, s⟩, inferInstance⟩

@[simp] lemma mk'_θ_s (x : FS k m) : mk' x.θ x.s = x := rfl

/-- **Normalization** of `(θ, g)` along the image factorization of `g`. -/
def nf {i : ℕ} (θ : ⦋i⦌ ⟶ ⦋k⦌) (g : m ⟶ ⦋i⦌) : FS k m :=
  ⟨⟨(image g).len, image.ι g ≫ θ, factorThruImage g⟩, inferInstance⟩

lemma nf_eq {i q : ℕ} (θ : ⦋i⦌ ⟶ ⦋k⦌) (g : m ⟶ ⦋i⦌) (e : m ⟶ ⦋q⦌) [Epi e]
    (μ : ⦋q⦌ ⟶ ⦋i⦌) [Mono μ] (h : e ≫ μ = g) : nf θ g = mk' (μ ≫ θ) e :=
  Subtype.ext (Fat.fac_indep (fun q e μ => (⟨q, μ ≫ θ, e⟩ : RS k m)) (factorThruImage g)
    (image.ι g) e μ (by rw [image.fac, h]))

lemma nf_epi {i : ℕ} (θ : ⦋i⦌ ⟶ ⦋k⦌) (g : m ⟶ ⦋i⦌) [Epi g] : nf θ g = mk' θ g := by
  rw [nf_eq θ g g (𝟙 _) (Category.comp_id g), Category.id_comp]

lemma nf_comp_mono {i j : ℕ} (θ : ⦋j⦌ ⟶ ⦋k⦌) (g : m ⟶ ⦋i⦌) (β : ⦋i⦌ ⟶ ⦋j⦌) [Mono β] :
    nf θ (g ≫ β) = nf (β ≫ θ) g := by
  rw [nf_eq θ (g ≫ β) (factorThruImage g) (image.ι g ≫ β) (by rw [← Category.assoc, image.fac])]
  simp only [nf, mk', Category.assoc]
  rfl

/-- The simplicial action. -/
def act (φ : m' ⟶ m) (x : FS k m) : FS k m' := nf x.θ (φ ≫ x.s)

lemma act_nf {i : ℕ} (φ : m' ⟶ m) (θ : ⦋i⦌ ⟶ ⦋k⦌) (g : m ⟶ ⦋i⦌) :
    act φ (nf θ g) = nf θ (φ ≫ g) := by
  change nf (image.ι g ≫ θ) (φ ≫ factorThruImage g) = _
  rw [← nf_comp_mono, Category.assoc, image.fac]

lemma act_mk' {i : ℕ} (φ : m' ⟶ m) (θ : ⦋i⦌ ⟶ ⦋k⦌) (s : m ⟶ ⦋i⦌) [Epi s] :
    act φ (mk' θ s) = nf θ (φ ≫ s) := rfl

lemma act_id (x : FS k m) : act (𝟙 m) x = x := by
  rw [act, Category.id_comp, nf_epi]
  rfl

lemma act_comp (φ' : m'' ⟶ m') (φ : m' ⟶ m) (x : FS k m) :
    act (φ' ≫ φ) x = act φ' (act φ x) := by
  change nf x.θ ((φ' ≫ φ) ≫ x.s) = act φ' (nf x.θ (φ ≫ x.s))
  rw [act_nf, Category.assoc]

/-- Postcomposition of the face part. -/
def post (α : ⦋k⦌ ⟶ ⦋k'⦌) (x : FS k m) : FS k' m := mk' (x.θ ≫ α) x.s

lemma post_nf {i : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) (θ : ⦋i⦌ ⟶ ⦋k⦌) (g : m ⟶ ⦋i⦌) :
    post α (nf θ g) = nf (θ ≫ α) g := by
  apply Subtype.ext
  dsimp only [post, nf, mk', FS.θ, FS.s, FS.i]
  rw [Category.assoc]

lemma post_act (α : ⦋k⦌ ⟶ ⦋k'⦌) (φ : m' ⟶ m) (x : FS k m) :
    post α (act φ x) = act φ (post α x) := by
  rw [act, post_nf]
  rfl

end FS

open FS

/-- **The fat simplex** `‖Δ[k]‖`. -/
def fatΔ (k : ℕ) : SSet.{u} where
  obj m := ULift.{u} (FS k m.unop)
  map φ := TypeCat.ofHom fun x => ⟨act φ.unop x.down⟩
  map_id m := by ext x; exact act_id x.down
  map_comp φ φ' := by ext x; exact act_comp _ _ x.down

lemma fatΔ_map_apply {k : ℕ} {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (x : (fatΔ.{u} k).obj m) :
    (fatΔ k).map φ x = ⟨act φ.unop x.down⟩ := rfl

/-- **Functoriality** of the fat simplex along all maps of `SimplexCategory`. -/
def fatMap {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) : fatΔ.{u} k ⟶ fatΔ k' where
  app _ := TypeCat.ofHom fun x => ⟨post α x.down⟩
  naturality _ _ φ := by ext x; exact ULift.ext (post_act α φ.unop x.down)

lemma fatMap_apply {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) {m : SimplexCategoryᵒᵖ} (x : (fatΔ.{u} k).obj m) :
    (fatMap α).app m x = ⟨post α x.down⟩ := rfl

lemma fatMap_id (k : ℕ) : fatMap.{u} (𝟙 ⦋k⦌) = 𝟙 _ := by
  ext m x
  refine ULift.ext ?_
  change post (𝟙 _) x.down = x.down
  simp only [post, Category.comp_id]
  rfl

lemma fatMap_comp {k k' k'' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) (β : ⦋k'⦌ ⟶ ⦋k''⦌) :
    fatMap.{u} (α ≫ β) = fatMap α ≫ fatMap β := by
  ext m x
  refine ULift.ext ?_
  change post (α ≫ β) x.down = post β (post α x.down)
  rfl

/-- **The projection** `‖Δ[k]‖ ⟶ Δ[k]`, `(θ, s) ↦ s ≫ θ`. -/
def fatπ (k : ℕ) : fatΔ.{u} k ⟶ Δ[k] where
  app _ := TypeCat.ofHom fun x => stdSimplex.objEquiv.symm (x.down.s ≫ x.down.θ)
  naturality _ _ φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change stdSimplex.objEquiv.symm ((act φ.unop x.down).s ≫ (act φ.unop x.down).θ) =
      stdSimplex.objEquiv.symm (φ.unop ≫ x.down.s ≫ x.down.θ)
    change stdSimplex.objEquiv.symm (factorThruImage (φ.unop ≫ x.down.s) ≫
      image.ι _ ≫ x.down.θ) = _
    rw [image.fac_assoc, Category.assoc]

lemma fatπ_apply {k : ℕ} {m : SimplexCategoryᵒᵖ} (x : (fatΔ.{u} k).obj m) :
    (fatπ k).app m x = stdSimplex.objEquiv.symm (x.down.s ≫ x.down.θ) := rfl

@[reassoc]
lemma fatMap_fatπ {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) :
    fatMap.{u} α ≫ fatπ k' = fatπ k ≫ SSet.stdSimplex.map α := by
  ext m x
  change stdSimplex.objEquiv.symm (x.down.s ≫ x.down.θ ≫ α) = _
  rfl

/-- **The section** `Δ[k] ⟶ ‖Δ[k]‖`, `s ↦ nf (𝟙) s`. -/
def fatσ (k : ℕ) : (Δ[k] : SSet.{u}) ⟶ fatΔ k where
  app _ := TypeCat.ofHom fun s => ⟨nf (𝟙 _) (stdSimplex.objEquiv s)⟩
  naturality _ _ φ := by
    ext s
    refine ULift.ext ?_
    change nf (𝟙 _) (φ.unop ≫ stdSimplex.objEquiv s) = act φ.unop (nf (𝟙 _) _)
    rw [act_nf]

lemma fatσ_apply {k : ℕ} {m : SimplexCategoryᵒᵖ} (s : (Δ[k] : SSet.{u}).obj m) :
    (fatσ k).app m s = ⟨nf (𝟙 _) (stdSimplex.objEquiv s)⟩ := rfl

@[reassoc (attr := simp)]
lemma fatσ_fatπ (k : ℕ) : fatσ.{u} k ≫ fatπ k = 𝟙 _ := by
  ext m s
  change stdSimplex.objEquiv.symm (factorThruImage _ ≫ image.ι _ ≫ 𝟙 _) = s
  rw [Category.comp_id, image.fac]
  rfl

/-- **The fat boundary** `‖∂Δ[k]‖`, the preimage of `∂Δ[k]`. -/
abbrev fatBd (k : ℕ) : (fatΔ.{u} k).Subcomplex := (∂Δ[k]).preimage (fatπ k)

lemma mem_fatBd_iff {k : ℕ} {m : SimplexCategoryᵒᵖ} (x : (fatΔ.{u} k).obj m) :
    x ∈ (fatBd k).obj m ↔ ¬ Function.Surjective x.down.θ.toOrderHom := by
  change ¬ Function.Surjective (x.down.s ≫ x.down.θ).toOrderHom ↔ _
  have hs : Function.Surjective x.down.s.toOrderHom :=
    SimplexCategory.epi_iff_surjective.1 inferInstance
  constructor
  · intro h h'
    exact h (h'.comp hs)
  · intro h h'
    exact h fun y => by obtain ⟨z, hz⟩ := h' y; exact ⟨_, hz⟩

/-! ### The cone contraction -/

/-- The cone `0 ⋆ θ : [i + 1] ⟶ [k]` on a map `θ : [i] ⟶ [k]`, sending `0` to `0`. -/
def cone {i k : ℕ} (θ : ⦋i⦌ ⟶ ⦋k⦌) : ⦋i + 1⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.mkHom ⟨Matrix.vecCons 0 θ.toOrderHom,
    monotone_vecCons.2 ⟨Fin.zero_le _, θ.toOrderHom.monotone⟩⟩

/-- `0 ⋆ μ : [i + 1] ⟶ [j + 1]`. -/
abbrev coneMap {i j : ℕ} (μ : ⦋i⦌ ⟶ ⦋j⦌) : ⦋i + 1⦌ ⟶ ⦋j + 1⦌ :=
  cone (μ ≫ SimplexCategory.δ 0)

lemma cone_apply_zero {i k : ℕ} (θ : ⦋i⦌ ⟶ ⦋k⦌) : (cone θ).toOrderHom 0 = 0 := rfl

lemma cone_apply_succ {i k : ℕ} (θ : ⦋i⦌ ⟶ ⦋k⦌) (j : Fin (i + 1)) :
    (cone θ).toOrderHom j.succ = θ.toOrderHom j := by
  simp [cone, SimplexCategory.mkHom]

lemma coneMap_cone {i j k : ℕ} (μ : ⦋i⦌ ⟶ ⦋j⦌) (θ : ⦋j⦌ ⟶ ⦋k⦌) :
    coneMap μ ≫ cone θ = cone (μ ≫ θ) := by
  ext a : 3
  refine Fin.cases ?_ (fun a => ?_) a
  · rfl
  · change (cone θ).toOrderHom ((cone (μ ≫ SimplexCategory.δ 0)).toOrderHom a.succ) =
      (cone (μ ≫ θ)).toOrderHom a.succ
    rw [cone_apply_succ, cone_apply_succ]
    change (cone θ).toOrderHom (Fin.succAbove 0 (μ.toOrderHom a)) = _
    rw [Fin.succAbove_zero, cone_apply_succ]
    rfl

lemma δ_cone {i k : ℕ} (θ : ⦋i⦌ ⟶ ⦋k⦌) : SimplexCategory.δ 0 ≫ cone θ = θ := by
  ext a : 3
  change (cone θ).toOrderHom (Fin.succAbove 0 a) = θ.toOrderHom a
  rw [Fin.succAbove_zero, cone_apply_succ]

instance {i j : ℕ} (μ : ⦋i⦌ ⟶ ⦋j⦌) [Mono μ] : Mono (coneMap μ) := by
  rw [SimplexCategory.mono_iff_injective]
  have hμ : Function.Injective μ.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  intro a b h
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ b =>
      rw [cone_apply_zero, cone_apply_succ] at h
      exact absurd h.symm (Fin.succ_ne_zero _)
  | succ a =>
    induction b using Fin.cases with
    | zero =>
      rw [cone_apply_zero, cone_apply_succ] at h
      exact absurd h (Fin.succ_ne_zero _)
    | succ b =>
      rw [cone_apply_succ, cone_apply_succ] at h
      exact congrArg Fin.succ (hμ (Fin.succ_injective _ h))

/-- The cone height `h(s, t)`: `0` where `t = 0`, `s + 1` where `t = 1`. -/
def hgt {m : SimplexCategory} {i : ℕ} (s : m ⟶ ⦋i⦌) (t : m ⟶ ⦋1⦌) : m ⟶ ⦋i + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun a => if t.toOrderHom a = 0 then 0 else (s.toOrderHom a).succ,
    fun a b hab => by
      have ht := t.toOrderHom.monotone hab
      have hs := s.toOrderHom.monotone hab
      dsimp only
      by_cases ha : t.toOrderHom a = 0
      · simp only [ha, ite_true]; exact Fin.zero_le _
      · have hb : t.toOrderHom b ≠ 0 := by
          intro hb
          rw [hb] at ht
          exact ha (Fin.le_zero_iff.1 ht)
        simp only [ha, hb, ite_false]
        exact Fin.succ_le_succ_iff.2 hs⟩

lemma hgt_apply {m : SimplexCategory} {i : ℕ} (s : m ⟶ ⦋i⦌) (t : m ⟶ ⦋1⦌) (a : Fin (m.len + 1)) :
    (hgt s t).toOrderHom a = if t.toOrderHom a = 0 then 0 else (s.toOrderHom a).succ := rfl

lemma comp_hgt {m m' : SimplexCategory} {i : ℕ} (φ : m' ⟶ m) (s : m ⟶ ⦋i⦌) (t : m ⟶ ⦋1⦌) :
    φ ≫ hgt s t = hgt (φ ≫ s) (φ ≫ t) := rfl

lemma hgt_comp {m : SimplexCategory} {i j : ℕ} (s : m ⟶ ⦋i⦌) (μ : ⦋i⦌ ⟶ ⦋j⦌) (t : m ⟶ ⦋1⦌) :
    hgt (s ≫ μ) t = hgt s t ≫ coneMap μ := by
  ext a : 3
  change (if t.toOrderHom a = 0 then 0 else (μ.toOrderHom (s.toOrderHom a)).succ) =
    (cone (μ ≫ SimplexCategory.δ 0)).toOrderHom (if t.toOrderHom a = 0 then 0 else _)
  split_ifs
  · rfl
  · rw [cone_apply_succ]
    change _ = Fin.succAbove 0 _
    rw [Fin.succAbove_zero]
    rfl

/-- **The cone homotopy** `‖Δ[k]‖ ⊗ Δ[1] ⟶ ‖Δ[k]‖`, `((θ, s), t) ↦ nf (0 ⋆ θ) h(s, t)`. -/
def fatCone (k : ℕ) : fatΔ.{u} k ⊗ Δ[1] ⟶ fatΔ k where
  app _ := TypeCat.ofHom fun x =>
    ⟨nf (cone x.1.down.θ) (hgt x.1.down.s (stdSimplex.objEquiv x.2))⟩
  naturality _ _ φ := by
    ext ⟨⟨y⟩, t⟩
    refine ULift.ext ?_
    change nf (cone (act φ.unop y).θ) (hgt (act φ.unop y).s (φ.unop ≫ stdSimplex.objEquiv t)) =
      act φ.unop (nf (cone y.θ) (hgt y.s (stdSimplex.objEquiv t)))
    rw [act_nf, comp_hgt]
    change nf (cone (image.ι (φ.unop ≫ y.s) ≫ y.θ))
      (hgt (factorThruImage (φ.unop ≫ y.s)) (φ.unop ≫ stdSimplex.objEquiv t)) = _
    rw [← coneMap_cone, ← nf_comp_mono, ← hgt_comp, image.fac]

/-- The map `m ⟶ [0]`. -/
abbrev toV (m : SimplexCategory) : m ⟶ ⦋0⦌ := SimplexCategory.const m ⦋0⦌ 0

instance (m : SimplexCategory) : Epi (toV m) :=
  SimplexCategory.epi_iff_surjective.2 fun _ => ⟨0, Subsingleton.elim _ _⟩

lemma comp_toV {m m' : SimplexCategory} (φ : m' ⟶ m) : φ ≫ toV m = toV m' := by
  ext a : 3
  exact Subsingleton.elim _ _

/-- The vertex `0` of `‖Δ[k]‖`. -/
def fatV (k : ℕ) : (Δ[0] : SSet.{u}) ⟶ fatΔ k where
  app m := TypeCat.ofHom fun _ => ⟨mk' (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0) (toV m.unop)⟩
  naturality _ _ φ := by
    ext x
    refine ULift.ext ?_
    change mk' _ (toV _) = nf (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0) (φ.unop ≫ toV _)
    rw [comp_toV, nf_epi]

instance {i : ℕ} (a : Fin (i + 1)) : Mono (SimplexCategory.const ⦋0⦌ ⦋i⦌ a) :=
  SimplexCategory.mono_iff_injective.2 fun _ _ _ => Subsingleton.elim _ _

lemma ι₀_fatCone (k : ℕ) :
    ι₀ ≫ fatCone.{u} k = stdSimplex.isTerminalObj₀.from _ ≫ fatV k := by
  ext m x
  refine ULift.ext ?_
  change nf (cone x.down.θ) (hgt x.down.s (stdSimplex.objEquiv (ι₀.app m x).2)) =
    mk' (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0) (toV m.unop)
  have e : hgt x.down.s (stdSimplex.objEquiv (ι₀.app m x).2) =
      toV m.unop ≫ SimplexCategory.const ⦋0⦌ ⦋x.down.i + 1⦌ 0 := by
    ext a : 3
    rw [hgt_apply]
    split_ifs with hc
    · rfl
    · exact absurd rfl hc
  rw [e, nf_comp_mono, nf_epi]
  rfl

lemma ι₁_fatCone (k : ℕ) : ι₁ ≫ fatCone.{u} k = 𝟙 _ := by
  ext m x
  refine ULift.ext ?_
  change nf (cone x.down.θ) (hgt x.down.s (stdSimplex.objEquiv (ι₁.app m x).2)) = x.down
  have e : hgt x.down.s (stdSimplex.objEquiv (ι₁.app m x).2) =
      x.down.s ≫ SimplexCategory.δ 0 := by
    ext a : 3
    rw [hgt_apply]
    split_ifs with hc
    · exact absurd hc (show ¬ ((1 : Fin 2) = 0) by decide)
    · change _ = Fin.succAbove 0 _
      rw [Fin.succAbove_zero]
      rfl
  rw [e, nf_comp_mono, δ_cone, nf_epi]
  rfl

/-- **The fat simplex is contractible.** -/
theorem isWeakEquivalence_fatΔ_toPt (k : ℕ) :
    SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (fatΔ.{u} k)) :=
  HoLim.isWeakEquivalence_of_homotopic' _ (fatV k)
    (HoLim.Homotopic.of_homotopy (HoLim.mkHomotopy (fatCone k) (ι₀_fatCone k) (ι₁_fatCone k)))
    (HoLim.Homotopic.of_eq (stdSimplex.isTerminalObj₀.hom_ext _ _))

end FatReal

end StableAdams.EtaleHomotopyType
