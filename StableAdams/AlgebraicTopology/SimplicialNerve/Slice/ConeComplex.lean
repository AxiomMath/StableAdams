module

public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.FaceComplexIntervalMap
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.CubicalHornPieces

@[expose] public section

/-!
# Finite suffix core cones: conventions

Let `C` be a simplicial category (objects `O : Type u`, hom simplicial sets in `SSet.{v}`), `K ⊆ Δ[m]`
a finite ordered face complex (possibly `⊥`) and `d : K → N_hc C`. Write `Q_d = (N_hc C)_{/d}` for the
actual finite suffix slice `OrdJoin.slice K d`.

For an object `A`, the simplicial set `G_d(A)` (`SufCone.G`) has as `q`-simplices the cubical families:
for each nonempty face `σ = {i_0 < ⋯ < i_r}` of `K`, encoded by its final vertex `t = i_r` and its
nonfinal vertices `B = {i_0, …, i_{r-1}}` (`Adm K t B`), a map
`g_σ : Δ[q] × I^B → C(A, d_t)`, `I^B = (Δ[1])^B` with coordinates the nonfinal vertices. At coordinate
`w` equal to `0` the value is that of the face `σ ∖ w`; at coordinate `w` equal to `1` it is the
composite of the prefix family ending at `w` (the face `{i ∈ B | i < w} ∪ {w}`) with the fixed suffix
interval of `d` from `w` to `t` (`Iv K d w t {i ∈ B | w < i}`, the cube map of the coherent simplex of
`d` on that face). These pointwise equations include all intersections; the empty coordinate string is
the cube `(Δ[1])^∅ = Δ[0]`. Simplicial operators act on the common `Δ[q]`. If `K = ⊥` there are no faces
and `G_d(A) = *` (`G_bot`). Precomposition by a common family `f : A → P` acts by
`g_σ(t, u) ∘ f(t)` (`pre`).

For cone vertices `u ∈ G_d(A)_0`, `v ∈ G_d(P)_0`, `V = C(A, P)`, `W = G_d(A)`, `b(f) = v ∘ f`:
`H⁺(u, v) = {(f, λ) : λ(0) = u, λ(1) = b(f)}`, `H⁻(u, v) = {(f, λ) : λ(0) = b(f), λ(1) = u}` with
`λ : I → W`, and `H^J(u, v)` with `λ : J → W`, `λ(0) = u`, `λ(1) = b(f)`, all literal pullbacks.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-! ### Faces of `K` as (final vertex, nonfinal vertices) -/

section Faces

universe w

variable {m : ℕ} (K : (Δ[m] : SSet.{w}).Subcomplex)

/-- **A nonempty face `B ∪ {t}` of `K` with final vertex `t`**: every element of `B` is `< t`. -/
structure Adm (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) : Prop where
  lt : ∀ i ∈ B, i < t
  face : stdSimplex.face (insert t B) ≤ K

variable {K}

lemma Adm.vert {t : Fin (m + 1)} {B : Finset (Fin (m + 1))} (h : Adm K t B) : stdSimplex.face {t} ≤ K :=
  vert_le h.face (Finset.mem_insert_self _ _)

/-- Deleting a nonfinal vertex. -/
lemma Adm.erase {t : Fin (m + 1)} {B : Finset (Fin (m + 1))} (h : Adm K t B) (w : Fin (m + 1)) :
    Adm K t (B.erase w) where
  lt i hi := h.lt i (Finset.mem_of_mem_erase hi)
  face := le_trans ((stdSimplex.face_le_face_iff _ _).2
    (Finset.insert_subset_insert _ (Finset.erase_subset _ _))) h.face

/-- The prefix face ending at a nonfinal vertex `w`. -/
lemma Adm.pre {t : Fin (m + 1)} {B : Finset (Fin (m + 1))} (h : Adm K t B) {w : Fin (m + 1)} (hw : w ∈ B) :
    Adm K w (B.filter (· < w)) where
  lt i hi := (Finset.mem_filter.1 hi).2
  face := by
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 ?_) h.face
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_of_mem hw
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 hx).1

/-- The suffix interval from a nonfinal vertex `w` to the final vertex. -/
lemma Adm.suf {t : Fin (m + 1)} {B : Finset (Fin (m + 1))} (h : Adm K t B) {w : Fin (m + 1)} (hw : w ∈ B) :
    IAdm K w t (B.filter (w < ·)) where
  le := (h.lt w hw).le
  btw i hi := ⟨(Finset.mem_filter.1 hi).2, h.lt i (Finset.mem_filter.1 hi).1⟩
  face := by
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 ?_) h.face
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_of_mem hw
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 hx).1

end Faces

variable {m : ℕ} (K : (Δ[m] : SSet.{max u v}).Subcomplex) (d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-! ### Cubical families -/

/-- **Families** `g_σ : Y × I^B → C(A, d_t)` over all faces `σ = B ∪ {t}` of `K`. -/
abbrev Fam (A : O) (Y : SSet.{v}) : Type v :=
  ∀ (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (h : Adm K t B),
    Y ⊗ Cb.{v} B ⟶ EnrichedCategory.Hom (V := SSet.{v}) A (ob K d t h.vert)

variable {K d}

/-- **The cubical face equations** of a family:
* coordinate `w` equal to `0`: the value of the face `σ ∖ w`;
* coordinate `w` equal to `1`: the prefix family ending at `w` composed with the fixed suffix interval
  of `d` from `w` to `t`. -/
def IsCone {A : O} {Y : SSet.{v}} (g : Fam K d A Y) : Prop :=
  (∀ (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (h : Adm K t B) (w : Fin (m + 1)) (hw : w ∈ B)
      (U : SimplexCategoryᵒᵖ) (y : Y.obj U) (c : (Cb.{v} B).obj U), cv c (crd w hw) = cst 0 U →
      (g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
        (g t (B.erase w) (h.erase w)).app U
          ((y, (resC (Finset.erase_subset w B)).app U c) : (Y ⊗ Cb.{v} (B.erase w) : SSet.{v}).obj U)) ∧
  (∀ (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (h : Adm K t B) (w : Fin (m + 1)) (hw : w ∈ B)
      (U : SimplexCategoryᵒᵖ) (y : Y.obj U) (c : (Cb.{v} B).obj U), cv c (crd w hw) = cst 1 U →
      (g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
        (eComp SSet.{v} A (ob K d w (h.pre hw).vert) (ob K d t h.vert)).app U
          ((g w _ (h.pre hw)).app U
            ((y, (resC (Finset.filter_subset _ B)).app U c) : (Y ⊗ Cb.{v} (B.filter (· < w)) : SSet.{v}).obj U),
           (Iv K d w t _ (h.suf hw)).app U ((resC (Finset.filter_subset _ B)).app U c)))

/-- Families pull back along maps of parameter objects. -/
def Fam.pull {A : O} {Y Y' : SSet.{v}} (φ : Y' ⟶ Y) (g : Fam K d A Y) : Fam K d A Y' :=
  fun t B h => (φ ▷ Cb.{v} B) ≫ g t B h

lemma Fam.pull_app {A : O} {Y Y' : SSet.{v}} (φ : Y' ⟶ Y) (g : Fam K d A Y) (t B h) {U : SimplexCategoryᵒᵖ}
    (y : Y'.obj U) (c : (Cb.{v} B).obj U) :
    (g.pull φ t B h).app U ((y, c) : (Y' ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (g t B h).app U ((φ.app U y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) := rfl

lemma IsCone.pull {A : O} {Y Y' : SSet.{v}} (φ : Y' ⟶ Y) {g : Fam K d A Y} (hg : IsCone g) :
    IsCone (g.pull φ) :=
  ⟨fun t B h w hw U y c hc => hg.1 t B h w hw U (φ.app U y) c hc,
   fun t B h w hw U y c hc => hg.2 t B h w hw U (φ.app U y) c hc⟩

lemma Fam.pull_id {A : O} {Y : SSet.{v}} (g : Fam K d A Y) : g.pull (𝟙 Y) = g := by
  funext t B h
  change (𝟙 Y ▷ Cb.{v} B) ≫ g t B h = g t B h
  rw [id_whiskerRight, Category.id_comp]

lemma Fam.pull_comp {A : O} {Y Y' Y'' : SSet.{v}} (φ : Y' ⟶ Y) (ψ : Y'' ⟶ Y') (g : Fam K d A Y) :
    g.pull (ψ ≫ φ) = (g.pull φ).pull ψ := by
  funext t B h
  change ((ψ ≫ φ) ▷ Cb.{v} B) ≫ g t B h = (ψ ▷ Cb.{v} B) ≫ (φ ▷ Cb.{v} B) ≫ g t B h
  rw [comp_whiskerRight, Category.assoc]

variable (K d)

/-- **The simplicial set `G_d(A)`** of cubical cone families with initial object `A`. -/
def G (A : O) : SSet.{v} where
  obj U := {g : Fam K d A (stdSimplex.obj U.unop) // IsCone g}
  map {U V} θ := ↾fun g => ⟨g.1.pull (stdSimplex.map θ.unop), g.2.pull _⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun g => Subtype.ext ?_
    change g.1.pull (stdSimplex.map (𝟙 U.unop)) = g.1
    rw [CategoryTheory.Functor.map_id, Fam.pull_id]
  map_comp {U V W} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun g => Subtype.ext ?_
    change g.1.pull (stdSimplex.map (θ'.unop ≫ θ.unop)) = (g.1.pull (stdSimplex.map θ.unop)).pull _
    rw [Functor.map_comp, Fam.pull_comp]

variable {K d}

lemma G_map_val (A : O) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (g : (G K d A).obj U) :
    ((G K d A).map θ g).1 = g.1.pull (stdSimplex.map θ.unop) := rfl

@[ext]
lemma G_ext {A : O} {U : SimplexCategoryᵒᵖ} {g g' : (G K d A).obj U} (h : g.1 = g'.1) : g = g' := Subtype.ext h

/-! ### Precomposition by a common family -/

/-- `g_σ(t, u) ∘ f(t)` for `f : Y → C(A, P)`. -/
noncomputable def Fam.pre {A P : O} {Y : SSet.{v}} (f : Y ⟶ EnrichedCategory.Hom (V := SSet.{v}) A P)
    (g : Fam K d P Y) : Fam K d A Y :=
  fun t B h => lift (fst _ _ ≫ f) (g t B h) ≫ eComp SSet.{v} A P (ob K d t h.vert)

lemma Fam.pre_app {A P : O} {Y : SSet.{v}} (f : Y ⟶ EnrichedCategory.Hom (V := SSet.{v}) A P) (g : Fam K d P Y)
    (t B h) {U : SimplexCategoryᵒᵖ} (y : Y.obj U) (c : (Cb.{v} B).obj U) :
    (g.pre f t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eComp SSet.{v} A P (ob K d t h.vert)).app U (f.app U y, (g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U)) :=
  rfl

/-- **Precomposition agrees with every cubical face equation.** -/
lemma IsCone.pre {A P : O} {Y : SSet.{v}} (f : Y ⟶ EnrichedCategory.Hom (V := SSet.{v}) A P) {g : Fam K d P Y}
    (hg : IsCone g) : IsCone (g.pre f) := by
  refine ⟨fun t B h w hw U y c hc => ?_, fun t B h w hw U y c hc => ?_⟩
  · rw [Fam.pre_app, Fam.pre_app, hg.1 t B h w hw U y c hc]
  · rw [Fam.pre_app, Fam.pre_app, hg.2 t B h w hw U y c hc]
    exact (CoherentHorn.comp_assoc_app _ _ _).symm

variable (K d)

/-- **Precomposition** `C(A, P) × G_d(P) → G_d(A)`, `(f, g) ↦ (g_σ(t, u) ∘ f(t))_σ`. -/
noncomputable def pre (A P : O) : EnrichedCategory.Hom (V := SSet.{v}) A P ⊗ G K d P ⟶ G K d A where
  app U := ↾fun fg => ⟨fg.2.1.pre (yonedaEquiv.symm fg.1), fg.2.2.pre _⟩
  naturality {U V} θ := by
    refine ConcreteCategory.hom_ext _ _ fun fg => G_ext ?_
    obtain ⟨f, g⟩ := fg
    funext t B h
    refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun sc => ?_)
    obtain ⟨s, c⟩ := sc
    change (eComp SSet.{v} A P (ob K d t h.vert)).app W ((yonedaEquiv.symm ((EnrichedCategory.Hom (V := SSet.{v}) A P).map θ f)).app W s,
        (g.1 t B h).app W (((stdSimplex.map θ.unop).app W s, c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj W)) =
      (eComp SSet.{v} A P (ob K d t h.vert)).app W ((yonedaEquiv.symm f).app W ((stdSimplex.map θ.unop).app W s),
        (g.1 t B h).app W (((stdSimplex.map θ.unop).app W s, c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj W))
    congr 2
    exact (congrArg (fun φ => φ.app W s) (yonedaEquiv_symm_naturality_left θ.unop f)).symm

variable {K d}

lemma pre_val {A P : O} {U : SimplexCategoryᵒᵖ} (f : (EnrichedCategory.Hom (V := SSet.{v}) A P).obj U)
    (g : (G K d P).obj U) :
    ((pre K d A P).app U ((f, g) : (EnrichedCategory.Hom (V := SSet.{v}) A P ⊗ G K d P : SSet.{v}).obj U)).1 =
      g.1.pre (yonedaEquiv.symm f) := rfl

/-! ### The path pullbacks -/

section Paths

variable (K d)

/-- `b(f) = v ∘ f : C(A, P) → G_d(A)` for a cone vertex `v ∈ G_d(P)₀`. -/
noncomputable def bMap (A P : O) (vP : (G K d P) _⦋0⦌) :
    EnrichedCategory.Hom (V := SSet.{v}) A P ⟶ G K d A :=
  lift (𝟙 _) (SSet.const vP) ≫ pre K d A P

/-- The point `u : Δ[0] → W`. -/
noncomputable abbrev ptW {W : SSet.{v}} (w : W _⦋0⦌) : (Δ[0] : SSet.{v}) ⟶ W := yonedaEquiv.symm w

/-- `V ×_{W, b, e₁} W^I`: pairs `(f, λ)` with `λ(1) = b(f)`. -/
noncomputable abbrev VP1 (A P : O) (vP : (G K d P) _⦋0⦌) : SSet.{v} :=
  pullback (bMap K d A P vP) (FunComplex.eval (G K d A) 1)

/-- **`H⁺(u, v) = {(f, λ) : λ(0) = u, λ(1) = b(f)}`**, `λ : I → W`, a literal pullback. -/
noncomputable abbrev Hplus (A P : O) (uA : (G K d A) _⦋0⦌) (vP : (G K d P) _⦋0⦌) : SSet.{v} :=
  pullback (pullback.snd (bMap K d A P vP) (FunComplex.eval (G K d A) 1) ≫ FunComplex.eval (G K d A) 0)
    (ptW uA)

lemma constSection_natural (Y : SSet.{v}) (y : Y _⦋0⦌) {n n' : SimplexCategory} (θ : n' ⟶ n) :
    lift (SSet.const y) (𝟙 (stdSimplex.obj n')) ≫ (Y ◁ stdSimplex.map θ) =
      stdSimplex.map θ ≫ lift (SSet.const y) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, lift_fst]; rfl
  · simp

/-- **Evaluation of `λ : Y → W` at a vertex `y` of `Y`.** -/
def evalAt (Y W : SSet.{v}) (y : Y _⦋0⦌) : FunComplex.mapObj Y W ⟶ W where
  app U := ↾fun h => yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ h)
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    let h' : Y ⊗ stdSimplex.obj U.unop ⟶ W := h
    change yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ (Y ◁ stdSimplex.map θ.unop) ≫ h') =
      W.map θ (yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ h'))
    rw [← Category.assoc, constSection_natural, Category.assoc]
    exact (yonedaEquiv_naturality θ.unop _).symm

/-- `V ×_{W, b, e₁} W^J`. -/
noncomputable abbrev VJ1 (A P : O) (vP : (G K d P) _⦋0⦌) : SSet.{v} :=
  pullback (bMap K d A P vP) (evalAt QCat.J.{v} (G K d A) (QCat.jVertex 1))

/-- **`H^J(u, v) = {(f, λ) : λ(0) = u, λ(1) = b(f)}`**, `λ : J → W`, a literal pullback. -/
noncomputable abbrev HJ (A P : O) (uA : (G K d A) _⦋0⦌) (vP : (G K d P) _⦋0⦌) : SSet.{v} :=
  pullback (pullback.snd (bMap K d A P vP) (evalAt QCat.J.{v} (G K d A) (QCat.jVertex 1)) ≫
    evalAt QCat.J.{v} (G K d A) (QCat.jVertex 0)) (ptW uA)

end Paths

/-! ### The finite suffix slice -/

variable (K d) in
/-- **The finite suffix slice** `Q_d = (N_hc C)_{/d}`. -/
abbrev Q : SSet.{max u v} := OrdJoin.slice K d

end SufCone

end StableAdams.SectionedFibrationClassification
