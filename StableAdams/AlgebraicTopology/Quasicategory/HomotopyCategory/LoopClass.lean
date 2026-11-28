module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Components
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JHomotopyOfEdge
public import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftBaseArrow
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Loop classes in the homotopy category: `π₀ (LMap x x) ≃* Aut x`

Let `φ : K ⟶ X` be a map from a Kan complex to a quasicategory and `x` a vertex of `K`. A loop
vertex `σ` of `Core.LMap x x` is a `1`-simplex of `K` from `x` to `x`; its image is an edge
`loopEdgeX φ x σ : X.Edge (φ x) (φ x)`, with class `cls (loopEdgeX φ x σ)` in the edge-quotient
category `h₂X`.

* `loopHom φ x : π₀ (LMap x x) →* End (φ x)` sends `[σ] ↦ cls (φ σ)`. It respects the
  edge-composition law with **no opposite**: there, `[g] * [f]` is "first `f`, then `g`", and in
  Mathlib `End` (and `Aut`) `g * f = f ≫ g`. A triangle `d₂ = f, d₀ = g, d₁ = h` gives
  `cls f ≫ cls g = cls h` (`loopCls_triangle`).
* `loopAut φ x : π₀ (LMap x x) →* Aut (φ x)`, through `(End)ˣ ≃* Aut` (`Aut.unitsEndEquivAut`).
* **`loopAut_bijective`**: for `K = core S` of a full subquasicategory `S ⊆ X` and `φ = core.ι ≫ S.ι`,
  `loopAut` is bijective. Hence `coreLoopMulEquiv x : π₀ (LMap x x) ≃* Aut (x : h₂X)`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core

/-! ### Triangles in the core -/

lemma hom_one_two_cases (g : ⦋1⦌ ⟶ ⦋2⦌) (hg : g.toOrderHom 0 < g.toOrderHom 1) :
    g = SimplexCategory.δ 0 ∨ g = SimplexCategory.δ 1 ∨ g = SimplexCategory.δ 2 := by
  have h0 := (g.toOrderHom 0).isLt
  have h1 := (g.toOrderHom 1).isLt
  have hlt : (g.toOrderHom 0).val < (g.toOrderHom 1).val := hg
  have key : ((g.toOrderHom 0).val = 1 ∧ (g.toOrderHom 1).val = 2) ∨
      ((g.toOrderHom 0).val = 0 ∧ (g.toOrderHom 1).val = 2) ∨
      ((g.toOrderHom 0).val = 0 ∧ (g.toOrderHom 1).val = 1) := by
    simp only [SimplexCategory.len_mk] at h0 h1
    omega
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · left; ext j : 3; fin_cases j
    · exact Fin.ext (a.trans rfl)
    · exact Fin.ext (b.trans rfl)
  · right; left; ext j : 3; fin_cases j
    · exact Fin.ext (a.trans rfl)
    · exact Fin.ext (b.trans rfl)
  · right; right; ext j : 3; fin_cases j
    · exact Fin.ext (a.trans rfl)
    · exact Fin.ext (b.trans rfl)

/-- A `2`-simplex of a quasicategory whose three faces are equivalence edges lies in the core. -/
lemma tri_mem_core {X : SSet.{u}} [X.Quasicategory] (τ : X _⦋2⦌)
    (h0 : IsEquivEdge (SSet.Edge.mk' (X.δ 0 τ))) (h1 : IsEquivEdge (SSet.Edge.mk' (X.δ 1 τ)))
    (h2 : IsEquivEdge (SSet.Edge.mk' (X.δ 2 τ))) : τ ∈ (core X).obj (op ⦋2⦌) := by
  have H := liftCore' (SSet.yonedaEquiv.symm τ) (fun e he => by
    rw [← stdSimplex.objEquiv.symm_apply_apply e, yonedaEquiv_symm_app_objEquiv_symm]
    rcases hom_one_two_cases _ he with h | h | h <;> rw [h]
    · exact h0
    · exact h1
    · exact h2)
  have := mem_core_of_edges (SSet.yonedaEquiv.symm τ) H (op ⦋2⦌) (SSet.yonedaEquiv (𝟙 _))
  rwa [yonedaEquiv_symm_app_id] at this

/-! ### Loop edges and their classes -/

section Generic

variable {K X : SSet.{u}} [X.Quasicategory] (φ : K ⟶ X) (x : K _⦋0⦌)

lemma loop_src (σ : (Core.LMap x x) _⦋0⦌) : K.δ 1 σ.1 = x := by
  change K.map (SimplexCategory.δ (1 : Fin 2)).op σ.1 = x
  rw [δ_one_eq_const]; exact σ.2.1

lemma loop_tgt (σ : (Core.LMap x x) _⦋0⦌) : K.δ 0 σ.1 = x :=
  σ.2.2.trans (const_zero_zero x)

/-- The image edge `φ σ : φ x → φ x` of a loop vertex. -/
def loopEdgeX (σ : (Core.LMap x x) _⦋0⦌) : X.Edge (φ.app _ x) (φ.app _ x) :=
  SSet.Edge.mk (φ.app _ σ.1) ((map_δ _ _ _).trans (congrArg _ (loop_src x σ)))
    ((map_δ _ _ _).trans (congrArg _ (loop_tgt x σ)))

@[simp] lemma loopEdgeX_edge (σ : (Core.LMap x x) _⦋0⦌) :
    (loopEdgeX φ x σ).edge = φ.app _ σ.1 := rfl

lemma const_one_zero_eq_σ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
  ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _

lemma app_const_x : φ.app _ (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = X.σ 0 (φ.app _ x) := by
  rw [NatTrans.naturality_apply, const_one_zero_eq_σ]
  rfl

/-- **Triangles compose.** A `2`-simplex `τ` of `K` with `d₂ = f`, `d₀ = g`, `d₁ = h` gives
`cls (φ f) ≫ cls (φ g) = cls (φ h)` in `h₂X`. -/
theorem loopCls_triangle (τ : K _⦋2⦌) (f g h : (Core.LMap x x) _⦋0⦌)
    (h₂ : K.δ 2 τ = f.1) (h₀ : K.δ 0 τ = g.1) (h₁ : K.δ 1 τ = h.1) :
    cls (loopEdgeX φ x f) ≫ cls (loopEdgeX φ x g) = cls (loopEdgeX φ x h) :=
  (tri_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk (φ.app _ τ)
    ((map_δ _ _ _).trans (congrArg _ h₂)) ((map_δ _ _ _).trans (congrArg _ h₀))
    ((map_δ _ _ _).trans (congrArg _ h₁))⟩

lemma loopCls_of_edge {σ₀ σ₁ : (Core.LMap x x) _⦋0⦌} (e : SSet.Edge σ₀ σ₁) :
    cls (loopEdgeX φ x σ₀) = cls (loopEdgeX φ x σ₁) := by
  obtain ⟨e2, e1, e0⟩ := edge_faces x e
  have h := (tri_iff (loopEdgeX φ x σ₀) (SSet.Edge.id _) (loopEdgeX φ x σ₁)).1
    ⟨SSet.Edge.CompStruct.mk (φ.app _ e.edge.1)
      ((map_δ _ _ _).trans (congrArg _ e2))
      ((map_δ _ _ _).trans ((congrArg _ e0).trans (app_const_x φ x)))
      ((map_δ _ _ _).trans (congrArg _ e1))⟩
  rwa [cls_id, Category.comp_id] at h

/-- The class map on components. -/
def loopToEnd : (Core.LMap x x).π₀ → End (Truncated.HomotopyCategory₂.mk (φ.app _ x) : h2 X) :=
  π₀.lift (fun σ => .of (cls (loopEdgeX φ x σ))) (fun _ _ e => congrArg End.of (loopCls_of_edge φ x e))

@[simp] lemma loopToEnd_mk (σ : (Core.LMap x x) _⦋0⦌) :
    loopToEnd φ x (π₀.mk σ) = .of (cls (loopEdgeX φ x σ)) := rfl

/-- The face `d₁ τ` of a triangle with `d₂ = f` and `d₀ = g` is a loop. -/
def loopOfFace (τ : K _⦋2⦌) (f g : (Core.LMap x x) _⦋0⦌) (h₂ : K.δ 2 τ = f.1)
    (h₀ : K.δ 0 τ = g.1) : (Core.LMap x x) _⦋0⦌ :=
  ⟨K.δ 1 τ, by
    refine ⟨?_, ?_⟩
    · change K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (K.δ 1 τ) = x
      have hc : K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (K.δ 1 τ) =
          K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (K.δ 2 τ) :=
        map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
      rw [hc, h₂]; exact f.2.1
    · change K.δ 0 (K.δ 1 τ) = _
      have hc : K.δ 0 (K.δ 1 τ) = K.δ 0 (K.δ 0 τ) :=
        map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
      rw [hc, h₀]; exact g.2.2⟩

variable [KanComplex K]

lemma exists_triangle (f g : (Core.LMap x x) _⦋0⦌) :
    ∃ τ : K _⦋2⦌, K.δ 2 τ = f.1 ∧ K.δ 0 τ = g.1 := by
  obtain ⟨σ₁, h₁₂, h₁₀⟩ := StableAdams.GammaSpaceHomotopyTheory.KanCx.exists_fill₂₁ (SSet.yonedaEquiv.symm f.1) (SSet.yonedaEquiv.symm g.1)
    (by
      apply SSet.yonedaEquiv.injective
      rw [← Core.face_of_map, ← Core.face_of_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        loop_tgt x f, loop_src x g])
  refine ⟨SSet.yonedaEquiv σ₁, ?_, ?_⟩
  · rw [Core.face_of_map, h₁₂, Equiv.apply_symm_apply]
  · rw [Core.face_of_map, h₁₀, Equiv.apply_symm_apply]

/-- **The loop-class homomorphism** `π₀ (LMap x x) →* End (φ x)`, `[σ] ↦ cls (φ σ)`. -/
def loopHom : (Core.LMap x x).π₀ →* End (Truncated.HomotopyCategory₂.mk (φ.app _ x) : h2 X) where
  toFun := loopToEnd φ x
  map_one' := by
    rw [← one_eq x, loopToEnd_mk]
    have he : loopEdgeX φ x (idLoop x) = SSet.Edge.id (φ.app _ x) := by
      apply SSet.Edge.ext
      rw [loopEdgeX_edge, idLoop_val, app_const_x, SSet.Edge.id_edge]
    rw [he]
    exact congrArg End.of (cls_id _)
  map_mul' a b := by
    obtain ⟨g, rfl⟩ := π₀.mk_surjective a
    obtain ⟨f, rfl⟩ := π₀.mk_surjective b
    obtain ⟨τ, h₂, h₀⟩ := exists_triangle x f g
    rw [mul_of_triangle x τ f g (loopOfFace x τ f g h₂ h₀) h₂ h₀ rfl, loopToEnd_mk, loopToEnd_mk,
      loopToEnd_mk]
    exact congrArg End.of (loopCls_triangle φ x τ f g _ h₂ h₀ rfl).symm

@[simp] lemma loopHom_mk (σ : (Core.LMap x x) _⦋0⦌) :
    loopHom φ x (π₀.mk σ) = .of (cls (loopEdgeX φ x σ)) := rfl

/-- The loop classes as automorphisms of `φ x` in `h₂X`. -/
def loopAut : (Core.LMap x x).π₀ →* Aut (Truncated.HomotopyCategory₂.mk (φ.app _ x) : h2 X) :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (loopHom φ x).toHomUnits

@[simp] lemma loopAut_hom (a : (Core.LMap x x).π₀) : (loopAut φ x a).asIso.hom = (loopHom φ x a).asHom := rfl

lemma loopAut_mk_hom (σ : (Core.LMap x x) _⦋0⦌) :
    (loopAut φ x (π₀.mk σ)).asIso.hom = cls (loopEdgeX φ x σ) := rfl

/-- The image edge `φ e : φ x → φ y` of an exact edge `e : x → y`. -/
def edgeX {y : K _⦋0⦌} (e : K _⦋1⦌) (he₀ : K.δ 1 e = x) (he₁ : K.δ 0 e = y) :
    X.Edge (φ.app _ x) (φ.app _ y) :=
  SSet.Edge.mk (φ.app _ e) ((map_δ _ _ _).trans (congrArg _ he₀))
    ((map_δ _ _ _).trans (congrArg _ he₁))

/-- **Prism conjugation of loop classes.** For a prism `τ₁, τ₂` along an exact edge `e : x → y`
(`d₂τ₁ = l₀`, `d₀τ₁ = e = d₂τ₂`, `d₀τ₂ = l₁`, `d₁τ₁ = d₁τ₂`):
`cls l₀ ≫ cls e = cls e ≫ cls l₁` in `h₂X`. -/
theorem loopCls_prism {y : K _⦋0⦌} (l₀ : (Core.LMap x x) _⦋0⦌) (l₁ : (Core.LMap y y) _⦋0⦌)
    (e : K _⦋1⦌) (he₀ : K.δ 1 e = x) (he₁ : K.δ 0 e = y) (τ₁ τ₂ : K _⦋2⦌)
    (e₁₂ : K.δ 2 τ₁ = l₀.1) (e₁₀ : K.δ 0 τ₁ = e) (e₂₂ : K.δ 2 τ₂ = e) (e₂₀ : K.δ 0 τ₂ = l₁.1)
    (ed : K.δ 1 τ₁ = K.δ 1 τ₂) :
    cls (loopEdgeX φ x l₀) ≫ cls (edgeX φ x e he₀ he₁) =
      cls (edgeX φ x e he₀ he₁) ≫ cls (loopEdgeX φ y l₁) := by
  have s1 : K.δ 1 (K.δ 1 τ₁) = x := by
    have hc : K.δ 1 (K.δ 1 τ₁) = K.δ 1 (K.δ 2 τ₁) :=
      map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
    rw [hc, e₁₂]; exact loop_src x l₀
  have s0 : K.δ 0 (K.δ 1 τ₁) = y := by
    have hc : K.δ 0 (K.δ 1 τ₁) = K.δ 0 (K.δ 0 τ₁) :=
      map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
    rw [hc, e₁₀, he₁]
  let d := edgeX φ x (K.δ 1 τ₁) s1 s0
  have t₁ := (tri_iff (loopEdgeX φ x l₀) (edgeX φ x e he₀ he₁) d).1
    ⟨SSet.Edge.CompStruct.mk (φ.app _ τ₁) ((map_δ _ _ _).trans (congrArg _ e₁₂))
      ((map_δ _ _ _).trans (congrArg _ e₁₀)) (map_δ _ _ _)⟩
  have t₂ := (tri_iff (edgeX φ x e he₀ he₁) (loopEdgeX φ y l₁) d).1
    ⟨SSet.Edge.CompStruct.mk (φ.app _ τ₂) ((map_δ _ _ _).trans (congrArg _ e₂₂))
      ((map_δ _ _ _).trans (congrArg _ e₂₀)) ((map_δ _ _ _).trans (congrArg _ ed.symm))⟩
  exact t₁.trans t₂.symm

end Generic

/-! ### Bijectivity for the core of a full subquasicategory -/

section Full

variable {X : SSet.{u}} [X.Quasicategory] {S : X.Subcomplex} (hS : CTest.IsFull S)
  [(S : SSet.{u}).Quasicategory]

instance coreKan : KanComplex (core (S : SSet.{u}) : SSet.{u}) := core_kanComplex

/-- The inclusion `core S ⟶ X`. -/
abbrev coreIncl : (core (S : SSet.{u}) : SSet.{u}) ⟶ X := (core (S : SSet.{u})).ι ≫ S.ι

include hS in
lemma isEquivEdge_coreIncl (s : (core (S : SSet.{u}) : SSet.{u}) _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' ((coreIncl (S := S)).app _ s)) :=
  (StableAdams.PicardGammaSpace.FullCore.equivEdge_iff hS s.1).1 (isEquivEdge_of_core s)

include hS in
theorem loopAut_injective (x : (core (S : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    have : KanComplex (core (S : SSet.{u}) : SSet.{u}) := core_kanComplex
    Function.Injective (loopAut (coreIncl (S := S)) x) := by
  intro hK a b hab
  obtain ⟨σ₀, rfl⟩ := π₀.mk_surjective a
  obtain ⟨σ₁, rfl⟩ := π₀.mk_surjective b
  have hc : cls (loopEdgeX (coreIncl (S := S)) x σ₀) = cls (loopEdgeX (coreIncl (S := S)) x σ₁) := by
    rw [← loopAut_mk_hom, ← loopAut_mk_hom, hab]
  obtain ⟨t⟩ := (cls_eq_iff _ _).1 hc
  let τ := t.simplex
  have d2 : X.δ 2 τ = (coreIncl (S := S)).app _ σ₀.1 := t.d₂
  have d0 : X.δ 0 τ = X.σ 0 ((coreIncl (S := S)).app _ x) := t.d₀
  have d1 : X.δ 1 τ = (coreIncl (S := S)).app _ σ₁.1 := t.d₁
  let ι := coreIncl (S := S)
  let σ₀X := (NLMap.lmapMap ι x x).app _ σ₀
  -- `τ` is an edge of `LMap (ι x) (ι x)` in `X`
  have v0 : X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ = ι.app _ x :=
    vertex_zero_of_two (ι.app _ x) (σ := σ₀X) d2
  have d0' : X.δ 0 τ = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ι.app _ x) := by
    rw [d0, const_one_zero_eq_σ]; rfl
  let sX : (Core.LMap (ι.app _ x) (ι.app _ x)) _⦋1⦌ := ⟨τ, v0, d0'⟩
  have hmem : τ ∈ S.obj (op ⦋2⦌) := StableAdams.PicardGammaSpace.FullCore.lmap_simplex_mem hS x.1 x.1 sX
  let τS : (S : SSet.{u}) _⦋2⦌ := ⟨τ, hmem⟩
  have hcore : τS ∈ (core (S : SSet.{u})).obj (op ⦋2⦌) := by
    rw [StableAdams.PicardGammaSpace.FullCore.core_eq_preimage hS]
    change τ ∈ (core X).obj (op ⦋2⦌)
    refine tri_mem_core τ ?_ ?_ ?_
    · exact (isEquivEdge_congr (SSet.Edge.mk' _) (SSet.Edge.mk' (X.δ 0 τ)) d0.symm).1
        (isEquivEdge_degen _)
    · exact (isEquivEdge_congr (SSet.Edge.mk' _) (SSet.Edge.mk' (X.δ 1 τ)) d1.symm).1
        (isEquivEdge_coreIncl hS σ₁.1)
    · exact (isEquivEdge_congr (SSet.Edge.mk' _) (SSet.Edge.mk' (X.δ 2 τ)) d2.symm).1
        (isEquivEdge_coreIncl hS σ₀.1)
  let τK : (core (S : SSet.{u}) : SSet.{u}) _⦋2⦌ := ⟨τS, hcore⟩
  let s : (Core.LMap x x) _⦋1⦌ := ⟨τK, Subtype.ext (Subtype.ext v0), Subtype.ext (Subtype.ext d0')⟩
  have e2 : (core (S : SSet.{u}) : SSet.{u}).δ 2 τK = σ₀.1 := Subtype.ext (Subtype.ext d2)
  have e1 : (core (S : SSet.{u}) : SSet.{u}).δ 1 τK = σ₁.1 := Subtype.ext (Subtype.ext d1)
  exact π₀.sound (SSet.Edge.mk s
    (Subtype.ext ((Core.LMap_δ_val x x (n := 0) 1 s).trans e2))
    (Subtype.ext ((Core.LMap_δ_val x x (n := 0) 0 s).trans e1)))

include hS in
theorem loopAut_surjective (x : (core (S : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    have : KanComplex (core (S : SSet.{u}) : SSet.{u}) := core_kanComplex
    Function.Surjective (loopAut (coreIncl (S := S)) x) := by
  intro hK A
  let ι := coreIncl (S := S)
  obtain ⟨f, hf⟩ := cls_surjective A.asIso.hom
  have hfe : IsEquivEdge f := by
    change IsIso (cls f); rw [hf]; exact ⟨⟨A.asIso.inv, A.asIso.hom_inv_id, A.asIso.inv_hom_id⟩⟩
  have src : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op f.edge = ι.app _ x := by
    rw [← δ_one_eq_const]; exact f.src_eq
  have tgt : X.δ 0 f.edge = X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (ι.app _ x) :=
    f.tgt_eq.trans (const_zero_zero _).symm
  let sf : (Core.LMap (ι.app _ x) (ι.app _ x)) _⦋0⦌ := ⟨f.edge, src, tgt⟩
  have hmem : f.edge ∈ S.obj (op ⦋1⦌) := StableAdams.PicardGammaSpace.FullCore.lmap_simplex_mem hS x.1 x.1 sf
  let fS : (S : SSet.{u}) _⦋1⦌ := ⟨f.edge, hmem⟩
  have hcore : fS ∈ (core (S : SSet.{u})).obj (op ⦋1⦌) := by
    rw [StableAdams.PicardGammaSpace.FullCore.core_eq_preimage hS]
    exact edge_mem_core f hfe
  let σ : (Core.LMap x x) _⦋0⦌ :=
    ⟨⟨fS, hcore⟩, Subtype.ext (Subtype.ext src), Subtype.ext (Subtype.ext tgt)⟩
  refine ⟨π₀.mk σ, Aut.ext (Iso.ext ?_)⟩
  rw [loopAut_mk_hom, ← hf]
  congr 1

include hS in
theorem loopAut_bijective (x : (core (S : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    have : KanComplex (core (S : SSet.{u}) : SSet.{u}) := core_kanComplex
    Function.Bijective (loopAut (coreIncl (S := S)) x) :=
  ⟨loopAut_injective hS x, loopAut_surjective hS x⟩

/-- **The core loop coordinate** `π₀ (LMap x x) ≃* Aut (x : h₂X)`, `[σ] ↦ cls σ`. -/
def coreLoopMulEquiv (x : (core (S : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    have : KanComplex (core (S : SSet.{u}) : SSet.{u}) := core_kanComplex
    (Core.LMap x x).π₀ ≃* Aut (Truncated.HomotopyCategory₂.mk ((coreIncl (S := S)).app _ x) : h2 X) :=
  have : KanComplex (core (S : SSet.{u}) : SSet.{u}) := core_kanComplex
  MulEquiv.ofBijective (loopAut (coreIncl (S := S)) x) (loopAut_bijective hS x)

/-- The `h₂X`-isomorphism of an exact core edge. -/
def coreEdgeIso {x y : (core (S : SSet.{u}) : SSet.{u}) _⦋0⦌} (e : (core (S : SSet.{u}) : SSet.{u}) _⦋1⦌)
    (he₀ : (core (S : SSet.{u}) : SSet.{u}).δ 1 e = x) (he₁ : (core (S : SSet.{u}) : SSet.{u}).δ 0 e = y) :
    (Truncated.HomotopyCategory₂.mk ((coreIncl (S := S)).app _ x) : h2 X) ≅
      Truncated.HomotopyCategory₂.mk ((coreIncl (S := S)).app _ y) :=
  have : IsIso (cls (edgeX (coreIncl (S := S)) x e he₀ he₁)) :=
    (isEquivEdge_congr (SSet.Edge.mk' _) (edgeX (coreIncl (S := S)) x e he₀ he₁) rfl).1
      (isEquivEdge_coreIncl hS e)
  asIso (cls (edgeX (coreIncl (S := S)) x e he₀ he₁))

@[simp] lemma coreEdgeIso_hom {x y : (core (S : SSet.{u}) : SSet.{u}) _⦋0⦌}
    (e : (core (S : SSet.{u}) : SSet.{u}) _⦋1⦌)
    (he₀ : (core (S : SSet.{u}) : SSet.{u}).δ 1 e = x) (he₁ : (core (S : SSet.{u}) : SSet.{u}).δ 0 e = y) :
    (coreEdgeIso hS e he₀ he₁).hom = cls (edgeX (coreIncl (S := S)) x e he₀ he₁) := rfl

/-- **Edge transport is conjugation by the edge class.** -/
theorem coreLoop_conj_of_prism {x y : (core (S : SSet.{u}) : SSet.{u}) _⦋0⦌}
    (l₀ : (Core.LMap x x) _⦋0⦌) (l₁ : (Core.LMap y y) _⦋0⦌) (e : (core (S : SSet.{u}) : SSet.{u}) _⦋1⦌)
    (he₀ : (core (S : SSet.{u}) : SSet.{u}).δ 1 e = x) (he₁ : (core (S : SSet.{u}) : SSet.{u}).δ 0 e = y)
    (τ₁ τ₂ : (core (S : SSet.{u}) : SSet.{u}) _⦋2⦌)
    (e₁₂ : (core (S : SSet.{u}) : SSet.{u}).δ 2 τ₁ = l₀.1) (e₁₀ : (core (S : SSet.{u}) : SSet.{u}).δ 0 τ₁ = e)
    (e₂₂ : (core (S : SSet.{u}) : SSet.{u}).δ 2 τ₂ = e) (e₂₀ : (core (S : SSet.{u}) : SSet.{u}).δ 0 τ₂ = l₁.1)
    (ed : (core (S : SSet.{u}) : SSet.{u}).δ 1 τ₁ = (core (S : SSet.{u}) : SSet.{u}).δ 1 τ₂) :
    coreLoopMulEquiv hS y (π₀.mk l₁) = (coreEdgeIso hS e he₀ he₁).conjAut (coreLoopMulEquiv hS x (π₀.mk l₀)) := by
  apply Aut.ext
  apply Iso.ext
  rw [Iso.conjAut_hom, Iso.conj_apply_asHom]
  have : IsIso (cls (edgeX (coreIncl (S := S)) x e he₀ he₁)) := (coreEdgeIso hS e he₀ he₁).isIso_hom
  change cls (loopEdgeX (coreIncl (S := S)) y l₁) =
    inv (cls (edgeX (coreIncl (S := S)) x e he₀ he₁)) ≫ cls (loopEdgeX (coreIncl (S := S)) x l₀) ≫
      cls (edgeX (coreIncl (S := S)) x e he₀ he₁)
  rw [loopCls_prism _ x l₀ l₁ e he₀ he₁ τ₁ τ₂ e₁₂ e₁₀ e₂₂ e₂₀ ed, IsIso.inv_hom_id_assoc]

end Full

end StableAdams.PicardFundamentalGroup
