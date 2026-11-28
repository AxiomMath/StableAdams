module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Binerve
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.ProductCone
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Right and full mapping spaces of a coherent nerve

For a simplicial set `N` (here `N = N_hc C`) and vertices `x, y`:
* `Map^R_N(x, y)_n`: maps `Δ[n + 1] = Δ[n] ⋆ Δ[0] → N` constant at `x` on the initial `Δ[n]` with
  final vertex `y`; operators extend `α : [m] → [n]` by the last vertex;
* `Map_N(x, y)`: the fiber of `N^{Δ[1]} → N × N` over `(x, y)`, with `n`-simplices the maps
  `Δ[n] × Δ[1] → N` with bottom constantly `x` and top constantly `y`;
* the right-pinch map `Map^R → Map`, precomposition with the prism-to-cone map `(i, 0) ↦ i`,
  `(i, 1) ↦ n + 1`, induced by a monotone map of product posets and natural in `n`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace MappingSpace

universe u

open SSet FunComplex

variable {N : SSet.{u}} (x y : N _⦋0⦌)

/-! ### Ordinal maps -/

/-- The extension `α ⋆ [0] : [m + 1] → [n + 1]` by the last vertex. -/
def ext {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => if h : t = Fin.last _ then Fin.last _ else (α.toOrderHom (t.castPred h)).castSucc,
    fun t t' hle => by
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1 ▸ hle) (by rw [Fin.last_le_iff]; exact h2)
      · exact Fin.le_last _
      · exact Fin.castSucc_le_castSucc_iff.2 (α.toOrderHom.monotone (Fin.castPred_le_castPred_iff.2 hle))⟩

lemma ext_apply_last {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : (ext α).toOrderHom (Fin.last _) = Fin.last _ := by
  simp [ext]

lemma ext_apply_castSucc {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (t : Fin (m + 1)) :
    (ext α).toOrderHom t.castSucc = (α.toOrderHom t).castSucc := by
  simp [ext, Fin.castSucc_ne_last]

lemma ext_id (n : ℕ) : ext (𝟙 ⦋n⦌) = 𝟙 _ := by
  ext t : 3
  by_cases h : t = Fin.last _
  · subst h; simp [ext]
  · obtain ⟨t', rfl⟩ := Fin.eq_castSucc_of_ne_last h
    rw [ext_apply_castSucc]; rfl

lemma ext_comp {l m n : ℕ} (α : ⦋l⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) : ext (α ≫ β) = ext α ≫ ext β := by
  ext t : 3
  by_cases h : t = Fin.last _
  · subst h
    change (ext (α ≫ β)).toOrderHom _ = (ext β).toOrderHom ((ext α).toOrderHom _)
    rw [ext_apply_last, ext_apply_last, ext_apply_last]
  · obtain ⟨t', rfl⟩ := Fin.eq_castSucc_of_ne_last h
    change (ext (α ≫ β)).toOrderHom _ = (ext β).toOrderHom ((ext α).toOrderHom _)
    rw [ext_apply_castSucc, ext_apply_castSucc, ext_apply_castSucc]; rfl

/-- The initial face `[n] → [n + 1]`. -/
abbrev ini (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ (Fin.last _)

/-- The final vertex `[0] → [n + 1]`. -/
abbrev fin (n : ℕ) : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const _ _ (Fin.last _)

lemma ini_ext {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : ini m ≫ ext α = α ≫ ini n := by
  ext t : 3
  change (ext α).toOrderHom ((Fin.last _).succAbove t) = (Fin.last _).succAbove (α.toOrderHom t)
  rw [Fin.succAbove_last, Fin.succAbove_last, ext_apply_castSucc]

lemma fin_ext {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : fin m ≫ ext α = fin n := by
  ext t : 3
  exact ext_apply_last α

/-- The constant `n`-simplex at a vertex. -/
def cst (n : ℕ) (x : N _⦋0⦌) : N _⦋n⦌ := N.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x

lemma map_cst {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (x : N _⦋0⦌) : N.map α.op (cst n x) = cst m x := by
  unfold cst
  rw [← Functor.map_comp_apply, ← op_comp]
  congr 2

/-! ### The right mapping space -/

/-- **`Map^R_N(x, y)`**: `(n + 1)`-simplices constant at `x` on the initial `Δ[n]`, final vertex `y`. -/
def RMap : SSet.{u} where
  obj U := {σ : N _⦋U.unop.len + 1⦌ // N.map (ini _).op σ = cst _ x ∧ N.map (fin _).op σ = y}
  map θ := ↾fun σ => ⟨N.map (ext θ.unop).op σ.1, by
    refine ⟨?_, ?_⟩
    · rw [← Functor.map_comp_apply, ← op_comp, ini_ext, op_comp, Functor.map_comp_apply, σ.2.1,
        map_cst]
    · rw [← Functor.map_comp_apply, ← op_comp, fin_ext, σ.2.2]⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    change N.map (ext (𝟙 _)).op σ.1 = σ.1
    rw [ext_id, op_id, Functor.map_id_apply])
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    change N.map (ext (θ'.unop ≫ θ.unop)).op σ.1 = N.map (ext θ'.unop).op (N.map (ext θ.unop).op σ.1)
    rw [ext_comp, op_comp, Functor.map_comp_apply])

/-! ### The full mapping space -/

/-- The bottom and top inclusions `Δ[n] → Δ[n] × Δ[1]`. -/
def endIncl (n : SimplexCategory) (a : Fin 2) : stdSimplex.obj n ⟶ stdSimplex.obj n ⊗ Δ[1] :=
  lift (𝟙 _) (stdSimplex.map (SimplexCategory.const _ _ a))

lemma endIncl_natural {n n' : SimplexCategory} (θ : n' ⟶ n) (a : Fin 2) :
    endIncl n' a ≫ (stdSimplex.map θ ▷ Δ[1]) = stdSimplex.map θ ≫ endIncl n a := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [endIncl]
  · simp only [endIncl, Category.assoc, whiskerRight_snd, lift_snd]
    rw [← Functor.map_comp]
    congr 1

/-- **`Map_N(x, y)`**: maps `Δ[n] × Δ[1] → N` with bottom constantly `x` and top constantly `y`. -/
def FMap : SSet.{u} where
  obj U := {f : stdSimplex.obj U.unop ⊗ Δ[1] ⟶ N //
    endIncl _ 0 ≫ f = SSet.const x ∧ endIncl _ 1 ≫ f = SSet.const y}
  map θ := ↾fun f => ⟨(stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1, by
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc, endIncl_natural, Category.assoc, f.2.1]; rfl
    · rw [← Category.assoc, endIncl_natural, Category.assoc, f.2.2]; rfl⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change (stdSimplex.map (𝟙 _) ▷ Δ[1]) ≫ f.1 = f.1
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp])
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change (stdSimplex.map (θ'.unop ≫ θ.unop) ▷ Δ[1]) ≫ f.1 =
      (stdSimplex.map θ'.unop ▷ Δ[1]) ≫ (stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1
    rw [Functor.map_comp, MonoidalCategory.comp_whiskerRight, Category.assoc])

/-- The inclusion `Map_N(x, y) → N^{Δ[1]}` (through the swap `Δ[n] × Δ[1] ≅ Δ[1] × Δ[n]`). -/
def FMapIncl : FMap x y ⟶ pathObj N where
  app U := ↾fun f => (β_ Δ[1] (stdSimplex.obj U.unop)).hom ≫ f.1
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => by
    change (β_ Δ[1] (stdSimplex.obj V.unop)).hom ≫ (stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1 =
      (Δ[1] ◁ stdSimplex.map θ.unop) ≫ (β_ Δ[1] (stdSimplex.obj U.unop)).hom ≫ f.1
    rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right]

/-- The endpoint map `N^{Δ[1]} → N × N`. -/
def ends : pathObj N ⟶ N ⊗ N := lift (eval N 0) (eval N 1)

/-- The point `(x, y) : Δ[0] → N × N`. -/
def ptPair : (Δ[0] : SSet.{u}) ⟶ N ⊗ N := lift (SSet.const x) (SSet.const y)

lemma vertexSection_braiding (a : Fin 2) (n : SimplexCategory) :
    vertexSection a n ≫ (β_ Δ[1] (stdSimplex.obj n)).hom = endIncl n a := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, vertexSection, lift_snd, endIncl, lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, vertexSection, lift_fst, endIncl, lift_snd]

/-- A simplex of `N^{Δ[1]}` as a map `Δ[1] × Δ[n] → N`. -/
abbrev pathHom {U : SimplexCategoryᵒᵖ} (h : (pathObj N).obj U) : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ N := h

lemma FMap_w : FMapIncl x y ≫ ends = ProductCone.toPt _ ≫ ptPair x y := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine Prod.ext ?_ ?_
  · have h : vertexSection 0 U.unop ≫ (β_ Δ[1] (stdSimplex.obj U.unop)).hom ≫ f.1 =
        (SSet.const x : stdSimplex.obj U.unop ⟶ N) := by
      rw [← Category.assoc, vertexSection_braiding, f.2.1]
    exact congrArg SSet.yonedaEquiv h
  · have h : vertexSection 1 U.unop ≫ (β_ Δ[1] (stdSimplex.obj U.unop)).hom ≫ f.1 =
        (SSet.const y : stdSimplex.obj U.unop ⟶ N) := by
      rw [← Category.assoc, vertexSection_braiding, f.2.2]
    exact congrArg SSet.yonedaEquiv h

/-- The lift into `Map_N(x, y)` from a compatible cone. -/
def fmapLift {T : SSet.{u}} (g : T ⟶ pathObj N) (w : g ≫ ends = ProductCone.toPt _ ≫ ptPair x y) :
    T ⟶ FMap x y where
  app U := ↾fun z => ⟨(β_ (stdSimplex.obj U.unop) Δ[1]).hom ≫ pathHom (g.app U z), by
    have h := congrArg (fun F => F.app U z) w
    have h0 : SSet.yonedaEquiv (vertexSection 0 U.unop ≫ pathHom (g.app U z)) = SSet.yonedaEquiv (SSet.const x) :=
      congrArg Prod.fst h
    have h1 : SSet.yonedaEquiv (vertexSection 1 U.unop ≫ pathHom (g.app U z)) = SSet.yonedaEquiv (SSet.const y) :=
      congrArg Prod.snd h
    refine ⟨?_, ?_⟩
    · rw [← vertexSection_braiding, Category.assoc, SymmetricCategory.symmetry_assoc]
      exact SSet.yonedaEquiv.injective h0
    · rw [← vertexSection_braiding, Category.assoc, SymmetricCategory.symmetry_assoc]
      exact SSet.yonedaEquiv.injective h1⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (by
    change (β_ (stdSimplex.obj V.unop) Δ[1]).hom ≫ pathHom (g.app V (T.map θ z)) =
      (stdSimplex.map θ.unop ▷ Δ[1]) ≫ (β_ (stdSimplex.obj U.unop) Δ[1]).hom ≫ pathHom (g.app U z)
    have hn : pathHom (g.app V (T.map θ z)) = (Δ[1] ◁ stdSimplex.map θ.unop) ≫ pathHom (g.app U z) :=
      NatTrans.naturality_apply g θ z
    rw [hn, ← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left])

/-- **`Map_N(x, y)` is the fiber of `N^{Δ[1]} → N × N` over `(x, y)`.** -/
theorem FMap_isPullback : IsPullback (FMapIncl x y) (ProductCone.toPt _) ends (ptPair x y) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (FMap_w x y)
    (fun s => fmapLift x y s.fst (s.condition.trans (by rw [ProductCone.toPt_ext s.snd (ProductCone.toPt _)])))
    (fun s => ?_) (fun _ => ProductCone.toPt_ext _ _) (fun s m h₁ _ => ?_))
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => ?_)
    change (β_ Δ[1] (stdSimplex.obj U.unop)).hom ≫ (β_ (stdSimplex.obj U.unop) Δ[1]).hom ≫ pathHom (s.fst.app U z) =
      pathHom (s.fst.app U z)
    rw [SymmetricCategory.symmetry_assoc]
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
    have h : (β_ Δ[1] (stdSimplex.obj U.unop)).hom ≫ (m.app U z).1 = pathHom (s.fst.app U z) :=
      congrArg (fun F => F.app U z) h₁
    change (m.app U z).1 = (β_ (stdSimplex.obj U.unop) Δ[1]).hom ≫ pathHom (s.fst.app U z)
    rw [← h, SymmetricCategory.symmetry_assoc]

/-! ### The right-pinch map -/

/-- The prism-to-cone map `[n] × [1] → [n + 1]`, `(i, 0) ↦ i`, `(i, 1) ↦ n + 1`. -/
def pinchFun (n : ℕ) (i : Fin (n + 1)) (a : Fin 2) : Fin (n + 2) := if a = 0 then i.castSucc else Fin.last _

lemma pinchFun_mono (n : ℕ) {i i' : Fin (n + 1)} {a a' : Fin 2} (hi : i ≤ i') (ha : a ≤ a') :
    pinchFun n i a ≤ pinchFun n i' a' := by
  unfold pinchFun
  split_ifs with h1 h2 h2
  · exact Fin.castSucc_le_castSucc_iff.2 hi
  · exact Fin.le_last _
  · exact absurd (h2 ▸ ha) (by rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl <;> simp_all)
  · exact le_rfl

/-- **The simplicial prism-to-cone map** `Δ[n] × Δ[1] → Δ[n + 1]`, induced by `pinchFun`. -/
def pinch (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app U := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun t => pinchFun n ((stdSimplex.objEquiv z.1).toOrderHom t) ((stdSimplex.objEquiv z.2).toOrderHom t),
      fun t t' h => pinchFun_mono n ((stdSimplex.objEquiv z.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv z.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- **The right-pinch map** `Map^R_N(x, y) → Map_N(x, y)`, precomposition with the prism-to-cone map. -/
def rightPinch : RMap x y ⟶ FMap x y where
  app U := ↾fun σ => ⟨pinch U.unop.len ≫ SSet.yonedaEquiv.symm σ.1, by
    refine ⟨?_, ?_⟩
    · have hb : endIncl ⦋U.unop.len⦌ 0 ≫ pinch U.unop.len = stdSimplex.map (ini U.unop.len) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext t : 3
        change pinchFun _ t 0 = (Fin.last _).succAbove t
        simp [pinchFun, Fin.succAbove_last]
      rw [← Category.assoc, hb, yonedaEquiv_symm_naturality_left, σ.2.1]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    · have ht : endIncl ⦋U.unop.len⦌ 1 ≫ pinch U.unop.len =
          stdSimplex.map (SimplexCategory.const _ ⦋0⦌ 0) ≫ stdSimplex.map (fin U.unop.len) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext t : 3
        change pinchFun _ t 1 = Fin.last _
        simp [pinchFun]
      rw [← Category.assoc, ht, Category.assoc, yonedaEquiv_symm_naturality_left, σ.2.2]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      rfl⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    change pinch V.unop.len ≫ SSet.yonedaEquiv.symm (N.map (ext θ.unop).op σ.1) =
      (stdSimplex.map θ.unop ▷ Δ[1]) ≫ pinch U.unop.len ≫ SSet.yonedaEquiv.symm σ.1
    rw [← yonedaEquiv_symm_naturality_left, ← Category.assoc, ← Category.assoc]
    congr 1
    refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun z => ?_)
    apply stdSimplex.objEquiv.injective
    ext t : 3
    change (ext θ.unop).toOrderHom (pinchFun _ ((stdSimplex.objEquiv z.1).toOrderHom t)
        ((stdSimplex.objEquiv z.2).toOrderHom t)) =
      pinchFun _ (θ.unop.toOrderHom ((stdSimplex.objEquiv z.1).toOrderHom t)) ((stdSimplex.objEquiv z.2).toOrderHom t)
    unfold pinchFun
    split_ifs
    · exact ext_apply_castSucc _ _
    · exact ext_apply_last _)

/-! ### For the coherent nerve -/

/-- `Map^R` of a coherent nerve. -/
abbrev hcRMap {O : Type u} [EnrichedCategory SSet.{u} O] (x y : (Binerve.hcNerve O) _⦋0⦌) := RMap x y

/-- `Map` of a coherent nerve. -/
abbrev hcFMap {O : Type u} [EnrichedCategory SSet.{u} O] (x y : (Binerve.hcNerve O) _⦋0⦌) := FMap x y

end MappingSpace

end StableAdams.SectionedFibrationClassification
