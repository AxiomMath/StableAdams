module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.BisimplicialDiagonal
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finite products of simplicial homology isomorphisms

For a commutative ring `R` (in particular a field), if `f : K ⟶ L` induces a quasi-isomorphism
on unnormalized `R`-chains then so does `f × id_Z` for every simplicial set `Z`: the transposed
bisimplicial map `K_a × Z_b ⟶ L_a × Z_b` has columns `K × Z_b ⟶ L × Z_b` (constant `Z_b`), whose
chains are the direct sum over `Z_b` of copies of `C_*(f)` (handled elementwise, with finite
supports), and whose diagonal is `f × id_Z`; the bisimplicial comparison
`StableAdams.ArithmeticFractureSquare.SimplicialFiltration.quasiIso_diag_of_columnwise` then applies. By symmetry and
induction, a finite product of homology isomorphisms is a homology isomorphism; the empty
product is the point and its map is the identity. No finiteness of homology or of simplices is
assumed.
-/

open CategoryTheory Limits Opposite StableAdams.ArithmeticFractureSquare.SimplicialFiltration SSet

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

/-! ### Explicit products of simplicial sets -/

/-- The product `K × S` of a simplicial set with a constant simplicial set. -/
abbrev prodConst (K : SSet.{u}) (S : Type u) : SSet.{u} where
  obj a := K.obj a × S
  map θ := ↾fun p => (K.map θ p.1, p.2)
  map_id a := by ext p : 3; exact Prod.ext (K.map_id_apply _ p.1) rfl
  map_comp θ θ' := by ext p : 3; exact Prod.ext (K.map_comp_apply θ θ' p.1) rfl

/-- `f × id_S`. -/
abbrev prodConstMap {K L : SSet.{u}} (f : K ⟶ L) (S : Type u) : prodConst K S ⟶ prodConst L S where
  app a := ↾fun p => (f.app a p.1, p.2)
  naturality a a' θ := by
    ext p : 3
    change (f.app a' (K.map θ p.1), p.2) = (L.map θ (f.app a p.1), p.2)
    rw [NatTrans.naturality_apply]

/-- The binary product of simplicial sets, levelwise. -/
abbrev prodSSet (K Z : SSet.{u}) : SSet.{u} where
  obj a := K.obj a × Z.obj a
  map θ := ↾fun p => (K.map θ p.1, Z.map θ p.2)
  map_id a := by ext p : 3; exact Prod.ext (K.map_id_apply _ p.1) (Z.map_id_apply _ p.2)
  map_comp θ θ' := by
    ext p : 3; exact Prod.ext (K.map_comp_apply θ θ' p.1) (Z.map_comp_apply θ θ' p.2)

/-- `f × g`. -/
abbrev prodMap {K L Z W : SSet.{u}} (f : K ⟶ L) (g : Z ⟶ W) : prodSSet K Z ⟶ prodSSet L W where
  app a := ↾fun p => (f.app a p.1, g.app a p.2)
  naturality a a' θ := by
    ext p : 3
    change (f.app a' (K.map θ p.1), g.app a' (Z.map θ p.2)) =
      (L.map θ (f.app a p.1), W.map θ (g.app a p.2))
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]

/-- The transposed bisimplicial set `X_{b,a} = K_a × Z_b` (outer index `b`). -/
abbrev bisimpProd (K Z : SSet.{u}) : SimplicialObject SSet.{u} where
  obj b := prodConst K (Z.obj b)
  map β :=
    { app a := ↾fun p => (p.1, Z.map β p.2)
      naturality a a' θ := by ext p : 3; rfl }
  map_id b := by ext a p : 4; exact Prod.ext rfl (Z.map_id_apply _ p.2)
  map_comp β β' := by ext a p : 4; exact Prod.ext rfl (Z.map_comp_apply β β' p.2)

/-- The transposed bisimplicial map of `f × id_Z`. -/
abbrev bisimpProdMap {K L : SSet.{u}} (f : K ⟶ L) (Z : SSet.{u}) :
    bisimpProd K Z ⟶ bisimpProd L Z where
  app b := prodConstMap f (Z.obj b)
  naturality b b' β := by ext a p : 4; rfl

/-- The diagonal of `bisimpProd K Z` is `K × Z`. -/
theorem diag_bisimpProd (K Z : SSet.{u}) : diagFunctor.obj (bisimpProd K Z) = prodSSet K Z := rfl

theorem diag_bisimpProdMap {K L : SSet.{u}} (f : K ⟶ L) (Z : SSet.{u}) :
    diagFunctor.map (bisimpProdMap f Z) = prodMap f (𝟙 Z) := rfl

/-! ### The constant columns: direct sums of copies of `C_*(f)` -/

section Column

variable (R : Type u) [CommRing R]

/-- The insertion `K ⟶ K × S` at `s`. -/
abbrev insConst (K : SSet.{u}) {S : Type u} (s : S) : K ⟶ prodConst K S where
  app a := ↾fun x => (x, s)
  naturality a a' θ := by ext x : 3; rfl

/-- The linear projection of the chains of `K × S` onto the `s`-summand. -/
noncomputable def projLin (K : SSet.{u}) {S : Type u} [DecidableEq S] (s : S) (n : ℕ) :
    ((prodConst K S).chainComplex (ModuleCat.of R R)).X n →ₗ[R]
      (K.chainComplex (ModuleCat.of R R)).X n :=
  (uchainBasis R (prodConst K S) n).constr R fun p => if p.2 = s then uchain R p.1 else 0

theorem projLin_uchain (K : SSet.{u}) {S : Type u} [DecidableEq S] (s : S) (n : ℕ)
    (p : (prodConst K S) _⦋n⦌) :
    projLin R K s n (uchain R p) = if p.2 = s then uchain R p.1 else 0 := by
  rw [projLin, ← uchainBasis_apply, Module.Basis.constr_basis]

theorem chain_ext {Z : SSet.{u}} {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f₁ f₂ : (Z.chainComplex (ModuleCat.of R R)).X n →ₗ[R] M)
    (h : ∀ x : Z _⦋n⦌, f₁ (uchain R x) = f₂ (uchain R x))
    (c : (Z.chainComplex (ModuleCat.of R R)).X n) : f₁ c = f₂ c :=
  LinearMap.congr_fun ((uchainBasis R Z n).ext fun x => by rw [uchainBasis_apply]; exact h x) c

theorem projLin_d (K : SSet.{u}) {S : Type u} [DecidableEq S] (s : S) (n : ℕ)
    (c : ((prodConst K S).chainComplex (ModuleCat.of R R)).X (n + 1)) :
    projLin R K s n ((((prodConst K S).chainComplex (ModuleCat.of R R)).d (n + 1) n).hom c) =
      ((K.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom (projLin R K s (n + 1) c) := by
  refine chain_ext R ((projLin R K s n).comp
    (((prodConst K S).chainComplex (ModuleCat.of R R)).d (n + 1) n).hom)
    (((K.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom.comp (projLin R K s (n + 1)))
    (fun p => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, uchain_d, projLin_uchain, map_sum]
  split_ifs with hp
  · rw [uchain_d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, projLin_uchain, ite_eq_left (show ((prodConst K S).δ i p).2 = s from hp)]
    rfl
  · rw [map_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, projLin_uchain, ite_eq_right (show ¬ ((prodConst K S).δ i p).2 = s from hp),
      smul_zero]

/-- The projection onto the `s`-summand as a chain map. -/
noncomputable def projChain (K : SSet.{u}) {S : Type u} [DecidableEq S] (s : S) :
    (prodConst K S).chainComplex (ModuleCat.of R R) ⟶ K.chainComplex (ModuleCat.of R R) where
  f n := ModuleCat.ofHom (projLin R K s n)
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst hij
    exact ModuleCat.hom_ext (LinearMap.ext fun c => (projLin_d R K s j c).symm)

theorem projChain_f (K : SSet.{u}) {S : Type u} [DecidableEq S] (s : S) (n : ℕ) (c) :
    ((projChain R K s).f n).hom c = projLin R K s n c := rfl

theorem projLin_map {K L : SSet.{u}} (f : K ⟶ L) {S : Type u} [DecidableEq S] (s : S) (n : ℕ)
    (c : ((prodConst K S).chainComplex (ModuleCat.of R R)).X n) :
    projLin R L s n (((chainComplexMap (prodConstMap f S) (ModuleCat.of R R)).f n).hom c) =
      ((chainComplexMap f (ModuleCat.of R R)).f n).hom (projLin R K s n c) := by
  refine chain_ext R ((projLin R L s n).comp
      ((chainComplexMap (prodConstMap f S) (ModuleCat.of R R)).f n).hom)
    (((chainComplexMap f (ModuleCat.of R R)).f n).hom.comp (projLin R K s n)) (fun p => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, uchain_map, projLin_uchain, projLin_uchain]
  split_ifs with h1 h2 h2
  · rw [uchain_map]; rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rw [map_zero]

theorem ins_map {K L : SSet.{u}} (f : K ⟶ L) {S : Type u} (s : S) (n : ℕ)
    (c : (K.chainComplex (ModuleCat.of R R)).X n) :
    ((chainComplexMap (prodConstMap f S) (ModuleCat.of R R)).f n).hom
        (((chainComplexMap (insConst K s) (ModuleCat.of R R)).f n).hom c) =
      ((chainComplexMap (insConst L s) (ModuleCat.of R R)).f n).hom
        (((chainComplexMap f (ModuleCat.of R R)).f n).hom c) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, ← chainComplexMap_comp', ← chainComplexMap_comp']
  rfl

/-- Every chain of `K × S` is the finite sum of its summands. -/
theorem eq_sum_ins_proj (K : SSet.{u}) {S : Type u} [DecidableEq S] (n : ℕ)
    (c : ((prodConst K S).chainComplex (ModuleCat.of R R)).X n) :
    ∃ T : Finset S, c = ∑ s ∈ T,
      ((chainComplexMap (insConst K s) (ModuleCat.of R R)).f n).hom (projLin R K s n c) := by
  classical
  let B := uchainBasis R (prodConst K S) n
  refine ⟨(B.repr c).support.image Prod.snd, ?_⟩
  set T := (B.repr c).support.image Prod.snd
  let P : ((prodConst K S).chainComplex (ModuleCat.of R R)).X n →ₗ[R]
      ((prodConst K S).chainComplex (ModuleCat.of R R)).X n :=
    ∑ s ∈ T, ((chainComplexMap (insConst K s) (ModuleCat.of R R)).f n).hom.comp
      (projLin R K s n)
  have hP : ∀ p ∈ (B.repr c).support, P (B p) = B p := by
    intro p hp
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_eq_single p.2]
    · rw [uchainBasis_apply, projLin_uchain, ite_eq_left rfl, uchain_map]; rfl
    · intro s _ hs
      rw [uchainBasis_apply, projLin_uchain, ite_eq_right (Ne.symm hs), map_zero]
    · intro h; exact absurd (Finset.mem_image_of_mem _ hp) h
  have hc : P c = c := by
    calc P c = P (Finsupp.linearCombination R B (B.repr c)) := by
          rw [B.linearCombination_repr]
      _ = Finsupp.linearCombination R B (B.repr c) := by
          rw [Finsupp.linearCombination_apply, map_finsuppSum]
          refine Finsupp.sum_congr fun p hp => ?_
          rw [map_smul, hP p hp]
      _ = c := B.linearCombination_repr c
  refine hc.symm.trans ?_
  simp only [P, LinearMap.sum_apply, LinearMap.comp_apply]

/-- **Columns.** If `f` is a quasi-isomorphism on `R`-chains then so is `f × id_S` for every
set `S`. -/
theorem quasiIso_prodConstMap {K L : SSet.{u}} (f : K ⟶ L) (S : Type u)
    (hf : QuasiIso (chainComplexMap f (ModuleCat.of R R))) :
    QuasiIso (chainComplexMap (prodConstMap f S) (ModuleCat.of R R)) := by
  classical
  rw [quasiIso_iff_elementwise] at hf ⊢
  intro n
  obtain ⟨hs, hi⟩ := hf n
  set F := chainComplexMap (prodConstMap f S) (ModuleCat.of R R)
  set φ := chainComplexMap f (ModuleCat.of R R)
  let ιK : S → (K.chainComplex (ModuleCat.of R R) ⟶ (prodConst K S).chainComplex _) :=
    fun s => chainComplexMap (insConst K s) (ModuleCat.of R R)
  let ιL : S → (L.chainComplex (ModuleCat.of R R) ⟶ (prodConst L S).chainComplex _) :=
    fun s => chainComplexMap (insConst L s) (ModuleCat.of R R)
  constructor
  · intro y hy
    obtain ⟨T, hT⟩ := eq_sum_ins_proj R L n y
    have hcyc : ∀ s, ((L.chainComplex (ModuleCat.of R R)).d n (n - 1)).hom (projLin R L s n y) = 0 :=
      fun s => by
        rw [← projChain_f, ← hom_comm_apply, hy, map_zero]
    choose x hx w hw using fun s => hs (projLin R L s n y) (hcyc s)
    refine ⟨∑ s ∈ T, ((ιK s).f n).hom (x s), ?_, ∑ s ∈ T, ((ιL s).f (n + 1)).hom (w s), ?_⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← hom_comm_apply, hx s, map_zero]
    · rw [map_sum, map_sum]
      conv_rhs => rw [hT]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ins_map, hw s, map_add, ← hom_comm_apply]
  · intro x hx w hw
    obtain ⟨T, hT⟩ := eq_sum_ins_proj R K n x
    have hb : ∀ s, ∃ v, projLin R K s n x =
        ((K.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom v := fun s => by
      refine hi (projLin R K s n x) ?_ (projLin R L s (n + 1) w) ?_
      · rw [← projChain_f, ← hom_comm_apply, hx, map_zero]
      · rw [← projLin_map, hw, ← projChain_f, ← projChain_f, hom_comm_apply]
    choose v hv using hb
    refine ⟨∑ s ∈ T, ((ιK s).f (n + 1)).hom (v s), ?_⟩
    rw [map_sum, hT]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hv s, hom_comm_apply]

end Column

/-! ### `f × id_Z` via the bisimplicial comparison -/

section Products

variable (R : Type u) [CommRing R]

/-- Quasi-isomorphisms on `R`-chains of maps of simplicial sets. -/
abbrev ChainQI {K L : SSet.{u}} (f : K ⟶ L) : Prop :=
  QuasiIso (chainComplexMap f (ModuleCat.of R R))

theorem chainQI_comp {K L M : SSet.{u}} {f : K ⟶ L} {g : L ⟶ M} (hf : ChainQI R f)
    (hg : ChainQI R g) : ChainQI R (f ≫ g) := by
  rw [ChainQI, chainComplexMap_comp']
  exact quasiIso_comp _ _

theorem chainQI_of_isIso {K L : SSet.{u}} (f : K ⟶ L) [IsIso f] : ChainQI R f :=
  quasiIso_of_isIso _

/-- **`f × id_Z`.** If `f` is a quasi-isomorphism on `R`-chains, so is `f × id_Z`. -/
theorem chainQI_prodMap_id {K L : SSet.{u}} (f : K ⟶ L) (Z : SSet.{u}) (hf : ChainQI R f) :
    ChainQI R (prodMap f (𝟙 Z)) :=
  quasiIso_diag_of_columnwise (bisimpProdMap f Z) fun a => quasiIso_prodConstMap R f _ hf

/-- The symmetry `K × Z ≅ Z × K`. -/
abbrev swapHom (K Z : SSet.{u}) : prodSSet K Z ⟶ prodSSet Z K where
  app a := ↾fun p => (p.2, p.1)
  naturality a a' θ := by ext p : 3; rfl

theorem swapHom_swapHom (K Z : SSet.{u}) : swapHom K Z ≫ swapHom Z K = 𝟙 _ := by
  ext a p : 3; rfl

instance (K Z : SSet.{u}) : IsIso (swapHom K Z) :=
  ⟨⟨swapHom Z K, swapHom_swapHom K Z, swapHom_swapHom Z K⟩⟩

theorem prodMap_id_left_eq {Z K W : SSet.{u}} (g : Z ⟶ W) :
    prodMap (𝟙 K) g = swapHom K Z ≫ prodMap g (𝟙 K) ≫ swapHom W K := by
  ext a p : 3; rfl

/-- `id_K × g`. -/
theorem chainQI_prodMap_id_left {Z W : SSet.{u}} (K : SSet.{u}) (g : Z ⟶ W) (hg : ChainQI R g) :
    ChainQI R (prodMap (𝟙 K) g) := by
  rw [prodMap_id_left_eq]
  exact chainQI_comp R (chainQI_of_isIso R _)
    (chainQI_comp R (chainQI_prodMap_id R g K hg) (chainQI_of_isIso R _))

theorem prodMap_eq_comp {K L Z W : SSet.{u}} (f : K ⟶ L) (g : Z ⟶ W) :
    prodMap f g = prodMap f (𝟙 Z) ≫ prodMap (𝟙 L) g := by
  ext a p : 3; rfl

/-- **Binary products.** -/
theorem chainQI_prodMap {K L Z W : SSet.{u}} {f : K ⟶ L} {g : Z ⟶ W} (hf : ChainQI R f)
    (hg : ChainQI R g) : ChainQI R (prodMap f g) := by
  rw [prodMap_eq_comp]
  exact chainQI_comp R (chainQI_prodMap_id R f Z hf) (chainQI_prodMap_id_left R L g hg)

end Products

/-! ### Finite products -/

/-- The product `∏ᵢ Kᵢ` of a family of simplicial sets, levelwise. -/
abbrev piSSet {ι : Type} (K : ι → SSet.{u}) : SSet.{u} where
  obj a := ∀ i, (K i).obj a
  map θ := ↾fun x i => (K i).map θ (x i)
  map_id a := by ext x : 3; funext i; exact (K i).map_id_apply _ (x i)
  map_comp θ θ' := by ext x : 3; funext i; exact (K i).map_comp_apply θ θ' (x i)

/-- `∏ᵢ fᵢ`. -/
abbrev piMap {ι : Type} {K L : ι → SSet.{u}} (f : ∀ i, K i ⟶ L i) : piSSet K ⟶ piSSet L where
  app a := ↾fun x i => (f i).app a (x i)
  naturality a a' θ := by
    ext x : 3; funext i
    change (f i).app a' ((K i).map θ (x i)) = (L i).map θ ((f i).app a (x i))
    rw [NatTrans.naturality_apply]

/-- The splitting `∏_{Fin (j+1)} Kᵢ ⟶ K₀ × ∏_{Fin j} K_{i+1}`. -/
abbrev consHom {j : ℕ} (K : Fin (j + 1) → SSet.{u}) :
    piSSet K ⟶ prodSSet (K 0) (piSSet fun i : Fin j => K i.succ) where
  app a := ↾fun x => (x 0, fun i => x i.succ)
  naturality a a' θ := by ext x : 3; rfl

instance {j : ℕ} (K : Fin (j + 1) → SSet.{u}) : IsIso (consHom K) := by
  have : ∀ a, IsIso ((consHom K).app a) := fun a => by
    rw [isIso_iff_bijective]
    exact (Fin.consEquiv fun i => (K i).obj a).symm.bijective
  exact NatIso.isIso_of_isIso_app _

theorem consHom_naturality {j : ℕ} {K L : Fin (j + 1) → SSet.{u}} (f : ∀ i, K i ⟶ L i) :
    piMap f ≫ consHom L = consHom K ≫ prodMap (f 0) (piMap fun i : Fin j => f i.succ) := by
  ext a x : 3; rfl

instance {K L : Fin 0 → SSet.{u}} (f : ∀ i, K i ⟶ L i) : IsIso (piMap f) := by
  have : ∀ a, IsIso ((piMap f).app a) := fun a => by
    rw [isIso_iff_bijective]
    exact ⟨fun x y _ => funext fun i => i.elim0, fun y => ⟨fun i => i.elim0, funext fun i => i.elim0⟩⟩
  exact NatIso.isIso_of_isIso_app _

section FinProducts

variable (R : Type u) [CommRing R]

/-- **Finite products of quasi-isomorphisms, indexed by `Fin j`.** -/
theorem chainQI_piMap_fin (j : ℕ) : ∀ {K L : Fin j → SSet.{u}} (f : ∀ i, K i ⟶ L i),
    (∀ i, ChainQI R (f i)) → ChainQI R (piMap f) := by
  induction j with
  | zero => intro K L f _; exact chainQI_of_isIso R _
  | succ j ih =>
    intro K L f hf
    have h1 : ChainQI R (piMap f ≫ consHom L) := by
      rw [consHom_naturality]
      exact chainQI_comp R (chainQI_of_isIso R _)
        (chainQI_prodMap R (hf 0) (ih (fun i : Fin j => f i.succ) fun i => hf i.succ))
    have h2 : piMap f = (piMap f ≫ consHom L) ≫ inv (consHom L) := by simp
    rw [h2]
    exact chainQI_comp R h1 (chainQI_of_isIso R _)

end FinProducts

/-- Reindexing a product along `e : ι ≃ κ`. -/
abbrev reindexHom {ι κ : Type} (e : ι ≃ κ) (K : κ → SSet.{u}) :
    piSSet K ⟶ piSSet fun i => K (e i) where
  app a := ↾fun x i => x (e i)
  naturality a a' θ := by ext x : 3; rfl

instance {ι κ : Type} (e : ι ≃ κ) (K : κ → SSet.{u}) : IsIso (reindexHom e K) := by
  have : ∀ a, IsIso ((reindexHom e K).app a) := fun a => by
    rw [isIso_iff_bijective]
    exact (Equiv.piCongrLeft' (fun k => (K k).obj a) e.symm).bijective
  exact NatIso.isIso_of_isIso_app _

theorem reindexHom_naturality {ι κ : Type} (e : ι ≃ κ) {K L : κ → SSet.{u}}
    (f : ∀ k, K k ⟶ L k) :
    piMap f ≫ reindexHom e L = reindexHom e K ≫ piMap fun i => f (e i) := by
  ext a x : 3; rfl

/-- **Finite products of quasi-isomorphisms**, for any finite index type. -/
theorem chainQI_piMap (R : Type u) [CommRing R] {ι : Type} [Finite ι] {K L : ι → SSet.{u}}
    (f : ∀ i, K i ⟶ L i) (hf : ∀ i, ChainQI R (f i)) : ChainQI R (piMap f) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have h1 : ChainQI R (piMap f ≫ reindexHom e.symm L) := by
    rw [reindexHom_naturality]
    exact chainQI_comp R (chainQI_of_isIso R _)
      (chainQI_piMap_fin R n _ fun i => hf (e.symm i))
  have h2 : piMap f = (piMap f ≫ reindexHom e.symm L) ≫ inv (reindexHom e.symm L) := by simp
  rw [h2]
  exact chainQI_comp R h1 (chainQI_of_isIso R _)

end StableAdams.ArithmeticFractureSquare.Bar
