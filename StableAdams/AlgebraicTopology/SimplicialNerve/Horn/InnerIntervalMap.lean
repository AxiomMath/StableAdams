module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import StableAdams.AlgebraicTopology.SimplicialNerve.Binerve
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubeFamily
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Horns in the coherent nerve

For an inner horn `Λ^k[m] → N_hc C` (`0 < k < m`), every proper interval map is determined by an
included face, and the only remaining map `f_{0m}` is prescribed on the cubical horn `H_k ⊆ Q^{m-1}`:
the negative faces `t_w = 0` (`w ≠ k`) by the included interior cofaces, the positive faces `t_c = 1`
by composition of proper interval maps. Fillers correspond exactly to extensions of this map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u w

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-! ### Enriched functors transported to prescribed objects -/

section Transport

variable {A : Type*} [EnrichedCategory SSet.{v} A]

/-- The maps of `G` with the objects transported along `e`. -/
def tmap (G : EnrichedFunctor SSet.{v} A O) (y : A → O) (e : ∀ i, G.obj i = y i) (i j : A) :
    (EnrichedCategory.Hom (V := SSet.{v}) i j) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (y i) (y j) :=
  G.map i j ≫ eqToHom (by rw [e i, e j])

lemma tmap_comp (G : EnrichedFunctor SSet.{v} A O) (y : A → O) (e : ∀ i, G.obj i = y i) (i j k : A) :
    eComp SSet.{v} i j k ≫ tmap G y e i k = (tmap G y e i j ⊗ₘ tmap G y e j k) ≫ eComp SSet.{v} (y i) (y j) (y k) := by
  obtain rfl : y = G.obj := (funext e).symm
  simp only [tmap, eqToHom_refl, Category.comp_id]
  exact G.map_comp i j k

lemma tmap_id (G : EnrichedFunctor SSet.{v} A O) (y : A → O) (e : ∀ i, G.obj i = y i) (i : A) :
    eId SSet.{v} i ≫ tmap G y e i i = eId SSet.{v} (y i) := by
  obtain rfl : y = G.obj := (funext e).symm
  simp only [tmap, eqToHom_refl, Category.comp_id]
  exact G.map_id i

lemma tmap_eq_of_eq {G G' : EnrichedFunctor SSet.{v} A O} (H : G = G') (y : A → O) (e : ∀ i, G.obj i = y i)
    (e' : ∀ i, G'.obj i = y i) (i j : A) : tmap G y e i j = tmap G' y e' i j := by
  subst H; rfl

lemma eq_of_tmap {G G' : EnrichedFunctor SSet.{v} A O} (y : A → O) (e : ∀ i, G.obj i = y i)
    (e' : ∀ i, G'.obj i = y i) (h : ∀ i j, tmap G y e i j = tmap G' y e' i j) : G = G' := by
  refine EnrichedFunctor.ext _ (fun i => (e i).trans (e' i).symm) fun i j => ?_
  have := h i j
  unfold tmap at this
  rw [← cancel_mono (eqToHom (by rw [e' i, e' j] : EnrichedCategory.Hom (V := SSet.{v}) (G'.obj i) (G'.obj j) =
    EnrichedCategory.Hom (V := SSet.{v}) (y i) (y j))), Category.assoc, eqToHom_trans, this]

end Transport

section Thickening

variable {J K : Type v} [LinearOrder J] [LinearOrder K]

lemma tmap_functor_comp (θ : J →o K) (G : EnrichedFunctor SSet.{v} (SimplicialThickening K) O)
    (y : SimplicialThickening K → O) (e : ∀ i, G.obj i = y i) (i j : SimplicialThickening J) :
    tmap ((SimplicialThickening.functor θ).comp SSet.{v} G) (fun t => y ⟨θ t.as⟩) (fun t => e _) i j =
      nerveMap (SimplicialThickening.functorMap θ i j) ≫ tmap G y e ⟨θ i.as⟩ ⟨θ j.as⟩ := by
  simp only [tmap, EnrichedFunctor.comp_map, Category.assoc]
  rfl

end Thickening

/-! ### Simplices of a horn -/

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- The condition that `φ` lands in the horn `Λ^k[m]`: it misses a vertex other than `k`. -/
def Adm {q : ℕ} (k : Fin (n + 3)) (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) : Prop := ∃ j ≠ k, ∀ i, φ.toOrderHom i ≠ j

/-- The simplex `φ` of the horn. -/
noncomputable def hσ {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) : (Δ[q] : SSet.{w}) ⟶ (horn.{w} (n + 2) k : SSet.{w}) :=
  Subcomplex.lift (stdSimplex.map φ) (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hφj⟩ := hφ
    exact ⟨j, hj, fun ⟨i, hi⟩ => hφj i hi⟩)

lemma hσ_ι {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) :
    hσ.{w} φ hφ ≫ (horn.{w} (n + 2) k).ι = stdSimplex.map φ := rfl

/-- **The coherent simplex of the horn at `φ`.** -/
noncomputable def Fφ {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) : EnrichedFunctor SSet.{v} (T q) O :=
  SSet.yonedaEquiv (hσ.{max u v} φ hφ ≫ h)

lemma adm_comp {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) {φ : ⦋q⦌ ⟶ ⦋n + 2⦌} (hφ : Adm k φ) : Adm k (θ ≫ φ) := by
  obtain ⟨j, hj, hφj⟩ := hφ
  exact ⟨j, hj, fun i => hφj _⟩

lemma Fφ_comp {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) :
    Fφ h (θ ≫ φ) (adm_comp θ hφ) = (hcNerve O).map θ.op (Fφ h φ hφ) := by
  unfold Fφ
  have e : hσ.{max u v} (θ ≫ φ) (adm_comp θ hφ) = stdSimplex.map θ ≫ hσ.{max u v} φ hφ := by
    rw [← cancel_mono (horn.{max u v} (n + 2) k).ι, Category.assoc, hσ_ι, hσ_ι,
      Functor.map_comp]
  rw [e, Category.assoc, ← SSet.yonedaEquiv_naturality]

lemma Fφ_congr {q : ℕ} {φ φ' : ⦋q⦌ ⟶ ⦋n + 2⦌} (e : φ = φ') (hφ : Adm k φ) (hφ' : Adm k φ') :
    Fφ h φ hφ = Fφ h φ' hφ' := by
  subst e; rfl

/-- Vertices lie in every horn of dimension `≥ 2`. -/
lemma adm_const (hk0 : 0 < k) (hkm : k < Fin.last (n + 2)) (a : Fin (n + 3)) :
    Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a) := by
  by_cases ha : a = 0
  · refine ⟨Fin.last _, (ne_of_lt hkm).symm, fun i => ?_⟩
    change a ≠ Fin.last _
    rw [ha]; exact (Fin.last_pos).ne
  · exact ⟨0, (ne_of_lt hk0), fun i => ha⟩

variable (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

/-- **The objects**: the vertices of the horn. -/
noncomputable def xo (a : Fin (n + 3)) : O :=
  (Fφ h (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a) (hv a)).obj (SimplicialThickening.mk (ULift.up 0))

lemma Fφ_obj {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (t : T.{v} q) :
    (Fφ h φ hφ).obj t = xo h hv (φ.toOrderHom t.as.down) := by
  have e1 := Fφ_comp h (SimplexCategory.const ⦋0⦌ ⦋q⦌ t.as.down) φ hφ
  have e2 : SimplexCategory.const ⦋0⦌ ⦋q⦌ t.as.down ≫ φ = SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (φ.toOrderHom t.as.down) := by
    ext i : 3; rfl
  have e3 := congrArg (fun G : EnrichedFunctor SSet.{v} (T 0) O => G.obj (SimplicialThickening.mk (ULift.up 0)))
    (e1.symm.trans (Fφ_congr h e2 _ (hv _)))
  exact e3

/-- The maps of the horn simplex at `φ`, with the objects of the horn. -/
noncomputable def tF {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (i j : T.{v} q) :
    (EnrichedCategory.Hom (V := SSet.{v}) i j) ⟶
      EnrichedCategory.Hom (V := SSet.{v}) (xo h hv (φ.toOrderHom i.as.down)) (xo h hv (φ.toOrderHom j.as.down)) :=
  tmap (Fφ h φ hφ) (fun t => xo h hv (φ.toOrderHom t.as.down)) (Fφ_obj h hv φ hφ) i j

lemma tF_comp {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (i j : T.{v} p) :
    tF h hv (θ ≫ φ) (adm_comp θ hφ) i j =
      nerveMap (SimplicialThickening.functorMap θ.toOrderHom.uliftMap i j) ≫
        tF h hv φ hφ ⟨θ.toOrderHom.uliftMap i.as⟩ ⟨θ.toOrderHom.uliftMap j.as⟩ := by
  unfold tF
  exact (tmap_eq_of_eq (Fφ_comp h θ φ hφ) (fun t => xo h hv ((θ ≫ φ).toOrderHom t.as.down)) _
    (fun t => Fφ_obj h hv φ hφ _) i j).trans
    (tmap_functor_comp θ.toOrderHom.uliftMap (Fφ h φ hφ) _ (Fφ_obj h hv φ hφ) i j)

/-! ### Cube maps of horn simplices -/

/-- The cube maps of the horn simplex at `φ`. -/
noncomputable def cf {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (a' b' : T.{v} q) (hab : a'.as ≤ b'.as) :
    Cube (Int a'.as b'.as) ⟶
      EnrichedCategory.Hom (V := SSet.{v}) (xo h hv (φ.toOrderHom a'.as.down)) (xo h hv (φ.toOrderHom b'.as.down)) :=
  (cubeIso hab).inv ≫ tF h hv φ hφ a' b'

lemma cf_comp {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (a' c' b' : T.{v} q) (h₁ : a'.as ≤ c'.as) (h₂ : c'.as ≤ b'.as) :
    glue a'.as c'.as b'.as ≫ cf h hv φ hφ a' b' (h₁.trans h₂) =
      (cf h hv φ hφ a' c' h₁ ⊗ₘ cf h hv φ hφ c' b' h₂) ≫ eComp SSet.{v} _ _ _ := by
  unfold cf
  rw [← Category.assoc, glue_cubeIso_inv a' c' b' h₁ h₂, Category.assoc,
    show EnrichedCategory.comp (V := SSet.{v}) a' c' b' = eComp SSet.{v} a' c' b' from rfl, tF, tmap_comp,
    ← Category.assoc, tensorHom_comp_tensorHom]
  rfl

lemma cf_id {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (a' : T.{v} q) :
    cf h hv φ hφ a' a' le_rfl = toUnit _ ≫ eId SSet.{v} _ := by
  have : (cubeIso (le_rfl : a'.as ≤ a'.as)).inv = toUnit _ ≫ eId SSet.{v} a' := hom_ext_path_self _ _ _
  rw [cf, this, Category.assoc, tF, tmap_id]

lemma cf_restrict {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (a'' b'' : T.{v} p)
    (hab : a''.as ≤ b''.as) :
    cf h hv (θ ≫ φ) (adm_comp θ hφ) a'' b'' hab =
      dir θ.toOrderHom.uliftMap a'' b'' hab ≫
        cf h hv φ hφ ⟨θ.toOrderHom.uliftMap a''.as⟩ ⟨θ.toOrderHom.uliftMap b''.as⟩
          (θ.toOrderHom.uliftMap.monotone hab) := by
  unfold cf dir
  rw [tF_comp h hv θ φ hφ]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- Reindexing a cube on an interval `[a, b]` of `[m]` to a preimage interval. -/
def rxG {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : StrictMono φ.toOrderHom) (a b : Fin (n + 3)) (a' b' : Fin (q + 1))
    (ha : φ.toOrderHom a' = a) (hb : φ.toOrderHom b' = b) :
    Cube (Int (ULift.up.{v} a) (ULift.up b)) ⟶ Cube (Int (ULift.up.{v} a') (ULift.up b')) where
  app U := ↾fun x => mkC fun s => cv x ⟨ULift.up (φ.toOrderHom s.1.down),
    by have := hφ s.2.1; rw [ha] at this; exact this, by have := hφ s.2.2; rw [hb] at this; exact this⟩
  naturality _ _ _ := rfl

/-- **The canonical interval map** computed in the horn simplex `φ`. -/
noncomputable def canG {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (hm : StrictMono φ.toOrderHom)
    (a b : Fin (n + 3)) (a' b' : Fin (q + 1)) (ha : φ.toOrderHom a' = a) (hb : φ.toOrderHom b' = b) (hab : a' ≤ b') :
    Cube (Int (ULift.up.{v} a) (ULift.up b)) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a) (xo h hv b) :=
  rxG φ hm a b a' b' ha hb ≫ cf h hv φ hφ ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab ≫ eqToHom (by rw [ha, hb])

lemma canG_congr {q : ℕ} {φ φ' : ⦋q⦌ ⟶ ⦋n + 2⦌} (e : φ = φ') (hφ : Adm k φ) (hφ' : Adm k φ')
    (hm : StrictMono φ.toOrderHom) (hm' : StrictMono φ'.toOrderHom) (a b : Fin (n + 3)) (a' b' : Fin (q + 1))
    (ha : φ.toOrderHom a' = a) (hb : φ.toOrderHom b' = b) (ha' : φ'.toOrderHom a' = a) (hb' : φ'.toOrderHom b' = b)
    (hab : a' ≤ b') :
    canG h hv φ hφ hm a b a' b' ha hb hab = canG h hv φ' hφ' hm' a b a' b' ha' hb' hab := by
  subst e; rfl

lemma canG_preimage {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (hm : StrictMono φ.toOrderHom)
    (a b : Fin (n + 3)) (a' b' a₁ b₁ : Fin (q + 1)) (ha : φ.toOrderHom a' = a) (hb : φ.toOrderHom b' = b)
    (ha₁ : φ.toOrderHom a₁ = a) (hb₁ : φ.toOrderHom b₁ = b) (hab : a' ≤ b') (hab₁ : a₁ ≤ b₁) :
    canG h hv φ hφ hm a b a' b' ha hb hab = canG h hv φ hφ hm a b a₁ b₁ ha₁ hb₁ hab₁ := by
  obtain rfl : a' = a₁ := hm.injective (ha.trans ha₁.symm)
  obtain rfl : b' = b₁ := hm.injective (hb.trans hb₁.symm)
  rfl

/-- **Restriction invariance**: the canonical interval map computed in a face `θ ≫ φ` of `φ`
agrees with the one computed in `φ`, when `θ` is full on the interval. -/
lemma canG_restrict {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (hθ : StrictMono θ.toOrderHom) (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ)
    (hm : StrictMono φ.toOrderHom) (a b : Fin (n + 3)) (a'' b'' : Fin (p + 1))
    (ha : (θ ≫ φ).toOrderHom a'' = a) (hb : (θ ≫ φ).toOrderHom b'' = b) (hab : a'' ≤ b'')
    (hfull : ∀ s : Fin (q + 1), θ.toOrderHom a'' < s → s < θ.toOrderHom b'' → ∃ s'', θ.toOrderHom s'' = s) :
    canG h hv (θ ≫ φ) (adm_comp θ hφ) (fun _ _ hxy => hm (hθ hxy)) a b a'' b'' ha hb hab =
      canG h hv φ hφ hm a b (θ.toOrderHom a'') (θ.toOrderHom b'') ha hb (hθ.monotone hab) := by
  have key : rxG (θ ≫ φ) (fun _ _ hxy => hm (hθ hxy)) a b a'' b'' ha hb ≫ dir θ.toOrderHom.uliftMap ⟨ULift.up a''⟩ ⟨ULift.up b''⟩
      hab = rxG φ hm a b (θ.toOrderHom a'') (θ.toOrderHom b'') ha hb := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change cv _ = cv _
    funext s
    obtain ⟨s'', hs''⟩ := hfull s.1.down s.2.1 s.2.2
    have h1 : a'' < s'' := hθ.lt_iff_lt.1 (by rw [hs'']; exact s.2.1)
    have h2 : s'' < b'' := hθ.lt_iff_lt.1 (by rw [hs'']; exact s.2.2)
    have := dir_val_of_injective θ.toOrderHom.uliftMap
      (fun x y e => ULift.ext (hθ.injective (congrArg ULift.down e)))
      ⟨ULift.up a''⟩ ⟨ULift.up b''⟩ hab
      ((rxG (θ ≫ φ) (fun _ _ hxy => hm (hθ hxy)) a b a'' b'' ha hb).app U x) ⟨ULift.up s'', h1, h2⟩ s (by
        change ULift.up (θ.toOrderHom s'') = s.1; rw [hs''])
    refine this.trans ?_
    change cv x _ = cv x _
    congr 1
    apply Subtype.ext
    change ULift.up (φ.toOrderHom (θ.toOrderHom s'')) = ULift.up (φ.toOrderHom s.1.down)
    rw [hs'']
  unfold canG
  rw [cf_restrict h hv θ φ hφ, ← key]
  simp only [Category.assoc]
  rfl

/-! ### Faces and independence of the computing face -/

lemma adm_δ (j : Fin (n + 3)) (hj : j ≠ k) : Adm k (SimplexCategory.δ j) :=
  ⟨j, hj, fun i => Fin.succAbove_ne j i⟩

lemma strictMono_δ {q : ℕ} (j : Fin (q + 2)) : StrictMono (SimplexCategory.δ j).toOrderHom :=
  Fin.strictMono_succAbove j

/-- **Independence of the face**: for two distinct included faces containing the interval `[a, b]`,
the canonical interval maps agree. -/
lemma canG_face_indep_lt (j₁ j₂ : Fin (n + 3)) (hj : j₁ < j₂) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k)
    (a b : Fin (n + 3)) (hj₁ab : ¬ (a < j₁ ∧ j₁ < b)) (hj₂ab : ¬ (a < j₂ ∧ j₂ < b))
    (a₁ b₁ a₂ b₂ : Fin (n + 2)) (ha₁ : j₁.succAbove a₁ = a) (hb₁ : j₁.succAbove b₁ = b)
    (ha₂ : j₂.succAbove a₂ = a) (hb₂ : j₂.succAbove b₂ = b) (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) :
    canG h hv (SimplexCategory.δ j₁) (adm_δ j₁ hj₁) (strictMono_δ j₁) a b a₁ b₁ ha₁ hb₁ hab₁ =
      canG h hv (SimplexCategory.δ j₂) (adm_δ j₂ hj₂) (strictMono_δ j₂) a b a₂ b₂ ha₂ hb₂ hab₂ := by
  obtain ⟨I, rfl⟩ : ∃ I : Fin (n + 2), j₁ = I.castSucc := ⟨j₁.castPred (Fin.ne_last_of_lt hj), by simp⟩
  obtain ⟨J, rfl⟩ : ∃ J : Fin (n + 2), j₂ = J.succ := ⟨j₂.pred (Fin.ne_zero_of_lt hj), by simp⟩
  have hIJ : I ≤ J := Fin.castSucc_lt_succ_iff.1 hj
  have e₂I : J.succ.succAbove I = I.castSucc := Fin.succAbove_of_castSucc_lt _ _ hj
  have e₁J : I.castSucc.succAbove J = J.succ := Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hIJ)
  -- preimages in the codimension-two face
  have ha₂I : a₂ ≠ I := fun e => by
    have := ha₂; rw [e, e₂I] at this
    exact Fin.succAbove_ne I.castSucc a₁ (ha₁.trans this.symm)
  have hb₂I : b₂ ≠ I := fun e => by
    have := hb₂; rw [e, e₂I] at this
    exact Fin.succAbove_ne I.castSucc b₁ (hb₁.trans this.symm)
  obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq ha₂I
  obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq hb₂I
  have hcd : c ≤ d := (Fin.strictMono_succAbove I).le_iff_le.1 (by rw [hc, hd]; exact hab₂)
  have hχ := SimplexCategory.δ_comp_δ (n := n) hIJ
  have hca : (SimplexCategory.δ I ≫ SimplexCategory.δ J.succ).toOrderHom c = a := by
    change J.succ.succAbove (I.succAbove c) = a; rw [hc, ha₂]
  have hdb : (SimplexCategory.δ I ≫ SimplexCategory.δ J.succ).toOrderHom d = b := by
    change J.succ.succAbove (I.succAbove d) = b; rw [hd, hb₂]
  have hca' : (SimplexCategory.δ J ≫ SimplexCategory.δ I.castSucc).toOrderHom c = a := by rw [← hχ]; exact hca
  have hdb' : (SimplexCategory.δ J ≫ SimplexCategory.δ I.castSucc).toOrderHom d = b := by rw [← hχ]; exact hdb
  -- fullness of the two codimension-one inclusions
  have full₁ : ∀ s : Fin (n + 2), (SimplexCategory.δ I).toOrderHom c < s → s < (SimplexCategory.δ I).toOrderHom d →
      ∃ s'', (SimplexCategory.δ I).toOrderHom s'' = s := fun s h1 h2 => by
    by_cases hs : s = I
    · subst hs
      exfalso
      apply hj₁ab
      rw [← e₂I, ← ha₂, ← hb₂, ← hc, ← hd]
      exact ⟨Fin.strictMono_succAbove _ h1, Fin.strictMono_succAbove _ h2⟩
    · exact Fin.exists_succAbove_eq hs
  have full₂ : ∀ s : Fin (n + 2), (SimplexCategory.δ J).toOrderHom c < s → s < (SimplexCategory.δ J).toOrderHom d →
      ∃ s'', (SimplexCategory.δ J).toOrderHom s'' = s := fun s h1 h2 => by
    by_cases hs : s = J
    · subst hs
      exfalso
      apply hj₂ab
      rw [← e₁J, ← hca', ← hdb']
      exact ⟨Fin.strictMono_succAbove _ h1, Fin.strictMono_succAbove _ h2⟩
    · exact Fin.exists_succAbove_eq hs
  rw [canG_preimage h hv (SimplexCategory.δ J.succ) (adm_δ _ hj₂) (strictMono_δ _) a b a₂ b₂ ((SimplexCategory.δ I).toOrderHom c) ((SimplexCategory.δ I).toOrderHom d)
      ha₂ hb₂ hca hdb hab₂ ((strictMono_δ I).monotone hcd),
    ← canG_restrict h hv (SimplexCategory.δ I) (strictMono_δ I) _ (adm_δ _ hj₂) (strictMono_δ _) a b c d
      hca hdb hcd full₁,
    canG_preimage h hv (SimplexCategory.δ I.castSucc) (adm_δ _ hj₁) (strictMono_δ _) a b a₁ b₁ ((SimplexCategory.δ J).toOrderHom c) ((SimplexCategory.δ J).toOrderHom d)
      ha₁ hb₁ hca' hdb' hab₁ ((strictMono_δ J).monotone hcd),
    ← canG_restrict h hv (SimplexCategory.δ J) (strictMono_δ J) _ (adm_δ _ hj₁) (strictMono_δ _) a b c d
      hca' hdb' hcd full₂]
  exact canG_congr h hv hχ.symm _ _ _ _ a b c d _ _ _ _ hcd

/-- **Independence of the face**, both orders. -/
lemma canG_face_indep (j₁ j₂ : Fin (n + 3)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k)
    (a b : Fin (n + 3)) (hj₁ab : ¬ (a < j₁ ∧ j₁ < b)) (hj₂ab : ¬ (a < j₂ ∧ j₂ < b))
    (a₁ b₁ a₂ b₂ : Fin (n + 2)) (ha₁ : j₁.succAbove a₁ = a) (hb₁ : j₁.succAbove b₁ = b)
    (ha₂ : j₂.succAbove a₂ = a) (hb₂ : j₂.succAbove b₂ = b) (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) :
    canG h hv (SimplexCategory.δ j₁) (adm_δ j₁ hj₁) (strictMono_δ j₁) a b a₁ b₁ ha₁ hb₁ hab₁ =
      canG h hv (SimplexCategory.δ j₂) (adm_δ j₂ hj₂) (strictMono_δ j₂) a b a₂ b₂ ha₂ hb₂ hab₂ := by
  rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
  · exact canG_face_indep_lt h hv j₁ j₂ hj hj₁ hj₂ a b hj₁ab hj₂ab a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hab₁ hab₂
  · exact canG_preimage h hv (SimplexCategory.δ j₁) (adm_δ j₁ hj₁) (strictMono_δ j₁) a b a₁ b₁ a₂ b₂
      ha₁ hb₁ ha₂ hb₂ hab₁ hab₂
  · exact (canG_face_indep_lt h hv j₂ j₁ hj hj₂ hj₁ a b hj₂ab hj₁ab a₂ b₂ a₁ b₁ ha₂ hb₂ ha₁ hb₁ hab₂ hab₁).symm

end Horn

end CoherentHorn

end StableAdams.SectionedFibrationClassification
