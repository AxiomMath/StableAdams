module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The shuffle identification

* `shufGen R n p q h` (`θ_{p,q}`): the shuffle chain of `Δ[p] × Δ[q]`, defined by the cone recursion;
  `d_shufGen`: `∂θ_{p,q} = Σ (-1)^i (δ_i × 1)θ_{p-1,q} + (-1)^p Σ (-1)^l (1 × δ_l)θ_{p,q-1}`;
  `swapC_shufGen`: `swap_* θ_{p,q} = (-1)^{pq} θ_{q,p}`.
* `nabla R : totChains R ⟶ diagChains R`: the Eilenberg–Zilber shuffle map for bisimplicial sets
  (a natural chain map), and `nabla_sub_ezHom`: it is naturally homotopic (explicit operator
  `nablaEzH`) to the acyclic-models map `ezHom` used by `relSimplexProdHomology`.
* `shufΔ`, `relShuffleΔ`: the shuffle `z ↦ ι_a × z` of the oriented top simplex with a chain of
  `F` (`C_k(F) ⟶ C_{a+k}(Δ[a] × F)` and into the relative normalized chains); `shufN`, `relShuffleN`:
  its normalized versions on `N_k(F)`; `relShuffleΔ_cycle`: `ι_a × z` is a relative cycle when `z`
  is a cycle.
* `homClass_relSimplexProdShuffleHomology_inv`, `homClass_normalized_relSimplexProdShuffleHomology_inv`:
  the inverse of `relSimplexProdShuffleHomology` sends the class of a cycle `z` to the class of
  `ι_a × z`. (`homClass_relSimplexProdHomology_inv_eq_relShuffle` is the same statement for the
  unnormalized `F`-first shuffle, and `relShuffle_eq_smul_relShuffleΔ` relates the two orders by
  the Koszul sign `(-1)^{ak}`.)
-/

open CategoryTheory Limits Opposite MonoidalCategory

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

open SSet

section FaceSimplices

theorem stdSimplex_δ_app_apply {m b : ℕ} (j : Fin (m + 2)) (t : (Δ[m] : SSet.{u}) _⦋b⦌)
    (x : Fin (b + 1)) : (stdSimplex.δ j).app (op ⦋b⦌) t x = j.succAbove (t x) := rfl

end FaceSimplices

section FaceExcision

variable (R : Type u) [CommRing R] (m : ℕ) (j : Fin (m + 2)) (F : SSet.{u})

instance mono_boundaryι_whiskerRight : Mono (boundary.ι.{u} j ▷ F) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  intro p q hpq
  have h1 := congrArg (fun r => r.1.1) hpq
  have h2 := congrArg Prod.snd hpq
  have hδ : Function.Injective ((stdSimplex.δ.{u} j).app k) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  exact Prod.ext (hδ h1) h2

/-- `π : N_n(Δ[m] × F) ⟶ (relNormChains R m F)_n` as a linear map. -/
noncomputable abbrev relπ (n : ℕ) :
    (((Δ[m] : SSet.{u}) ⊗ F).normalizedChainComplex (ModuleCat.of R R)).X n →ₗ[R]
      (relNormChains R m F).X n :=
  ((cokernel.π (normalizedChainComplexMap (prodBd m F) (ModuleCat.of R R))).f n).hom

end FaceExcision

section Cone

/-- The cone on a simplex of `Δ[p]` with apex the last vertex: append the vertex `p`. -/
def coneSimplex {p n : ℕ} (x : (Δ[p] : SSet.{u}) _⦋n⦌) : (Δ[p] : SSet.{u}) _⦋n + 1⦌ :=
  stdSimplex.objMk ⟨fun i => Fin.lastCases (Fin.last p) (fun i => x i) i, by
    intro i j hij
    induction j using Fin.lastCases with
    | last => simp [Fin.le_last]
    | cast j =>
      induction i using Fin.lastCases with
      | last =>
        exfalso
        exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        exact stdSimplex.monotone_apply x (Fin.castSucc_le_castSucc_iff.1 hij)⟩

@[simp]
theorem coneSimplex_last {p n : ℕ} (x : (Δ[p] : SSet.{u}) _⦋n⦌) :
    coneSimplex x (Fin.last (n + 1)) = Fin.last p := by
  change Fin.lastCases (motive := fun _ => Fin (p + 1)) (Fin.last p) (fun i => x i) (Fin.last (n + 1)) = _
  simp only [Fin.lastCases_last]

@[simp]
theorem coneSimplex_castSucc {p n : ℕ} (x : (Δ[p] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) :
    coneSimplex x i.castSucc = x i := by
  change Fin.lastCases (motive := fun _ => Fin (p + 1)) (Fin.last p) (fun i => x i) i.castSucc = _
  simp only [Fin.lastCases_castSucc]

theorem δ_castSucc_coneSimplex {p m : ℕ} (x : (Δ[p] : SSet.{u}) _⦋m + 1⦌) (i : Fin (m + 2)) :
    (Δ[p] : SSet.{u}).δ i.castSucc (coneSimplex x) = coneSimplex ((Δ[p] : SSet.{u}).δ i x) := by
  ext j : 1
  rw [stdSimplex.δ_apply]
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)),
      Fin.succ_last, coneSimplex_last, coneSimplex_last]
  | cast j =>
    rw [Fin.castSucc_succAbove_castSucc, coneSimplex_castSucc, coneSimplex_castSucc,
      stdSimplex.δ_apply]

theorem δ_last_coneSimplex {p m : ℕ} (x : (Δ[p] : SSet.{u}) _⦋m + 1⦌) :
    (Δ[p] : SSet.{u}).δ (Fin.last (m + 2)) (coneSimplex x) = x := by
  ext j : 1
  rw [stdSimplex.δ_apply, Fin.succAbove_last_apply, coneSimplex_castSucc]

theorem δ_last_coneSimplex_zero {p : ℕ} (x : (Δ[p] : SSet.{u}) _⦋0⦌) :
    (Δ[p] : SSet.{u}).δ 1 (coneSimplex x) = x := by
  ext j : 1
  rw [stdSimplex.δ_apply, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.succAbove_last_apply,
    coneSimplex_castSucc]

theorem δ_zero_coneSimplex_zero {p : ℕ} (x : (Δ[p] : SSet.{u}) _⦋0⦌) :
    (Δ[p] : SSet.{u}).δ 0 (coneSimplex x) = stdSimplex.const p (Fin.last p) _ := by
  ext j : 1
  rw [stdSimplex.δ_apply, Fin.fin_one_eq_zero j]
  exact coneSimplex_last x

theorem stdSimplex_map_app_apply {p p' n : ℕ} (f : ⦋p'⦌ ⟶ ⦋p⦌) (x : (Δ[p'] : SSet.{u}) _⦋n⦌)
    (i : Fin (n + 1)) : (stdSimplex.map f).app _ x i = f.toOrderHom (x i) := rfl

theorem stdSimplex_map_coneSimplex {p p' n : ℕ} (f : ⦋p'⦌ ⟶ ⦋p⦌)
    (hf : f.toOrderHom (Fin.last p') = Fin.last p) (x : (Δ[p'] : SSet.{u}) _⦋n⦌) :
    (stdSimplex.map f).app _ (coneSimplex x) = coneSimplex ((stdSimplex.map f).app _ x) := by
  ext j : 1
  rw [stdSimplex_map_app_apply]
  induction j using Fin.lastCases with
  | last => rw [coneSimplex_last, coneSimplex_last, hf]
  | cast j => rw [coneSimplex_castSucc, coneSimplex_castSucc, stdSimplex_map_app_apply]

end Cone

section ModelCone

/-- The diagonal of the representable bisimplicial set `Δ[p] ⊠ Δ[q]`, i.e. `Δ[p] × Δ[q]`. -/
abbrev Dpq (p q : ℕ) : SSet.{u} := diagFunctor.obj (bisimplex.{u} p q)

/-- The map `Δ[p'] ⊠ Δ[q'] ⟶ Δ[p] ⊠ Δ[q]` induced by `f : ⦋p'⦌ ⟶ ⦋p⦌` and `g : ⦋q'⦌ ⟶ ⦋q⦌`. -/
def biMap {p p' q q' : ℕ} (f : ⦋p'⦌ ⟶ ⦋p⦌) (g : ⦋q'⦌ ⟶ ⦋q⦌) :
    bisimplex.{u} p' q' ⟶ bisimplex.{u} p q where
  app m :=
    { app k := ↾fun st => ((stdSimplex.map f).app m st.1, (stdSimplex.map g).app k st.2)
      naturality k k' θ := by ext st : 3; rfl }
  naturality m m' θ := by ext k st : 4; rfl

theorem biMap_comp {p p' p'' q q' q'' : ℕ} (f : ⦋p''⦌ ⟶ ⦋p'⦌) (f' : ⦋p'⦌ ⟶ ⦋p⦌)
    (g : ⦋q''⦌ ⟶ ⦋q'⦌) (g' : ⦋q'⦌ ⟶ ⦋q⦌) :
    biMap.{u} f g ≫ biMap f' g' = biMap (f ≫ f') (g ≫ g') := rfl

theorem Dpq_δ {p q n : ℕ} (i : Fin (n + 2)) (st : (Dpq.{u} p q) _⦋n + 1⦌) :
    (Dpq.{u} p q).δ i st = ((Δ[p] : SSet.{u}).δ i st.1, (Δ[q] : SSet.{u}).δ i st.2) := rfl

theorem Dpq_ext {p q n : ℕ} {st st' : (Dpq.{u} p q) _⦋n⦌}
    (h1 : (st.1 : (Δ[p] : SSet.{u}) _⦋n⦌) = st'.1) (h2 : (st.2 : (Δ[q] : SSet.{u}) _⦋n⦌) = st'.2) :
    st = st' :=
  Prod.ext h1 h2

/-- The cone with apex the vertex `(p, q)`. -/
def coneD {p q n : ℕ} (st : (Dpq.{u} p q) _⦋n⦌) : (Dpq.{u} p q) _⦋n + 1⦌ :=
  (coneSimplex st.1, coneSimplex st.2)

variable (R : Type u) [CommRing R]

/-- The cone operator on chains of `Δ[p] × Δ[q]`. -/
noncomputable def coneC (p q n : ℕ) :
    ((Dpq.{u} p q).chainComplex (ModuleCat.of R R)).X n →ₗ[R]
      ((Dpq.{u} p q).chainComplex (ModuleCat.of R R)).X (n + 1) :=
  (uchainBasis R (Dpq.{u} p q) n).constr R fun st => uchain R (coneD st)

theorem coneC_uchain {p q n : ℕ} (st : (Dpq.{u} p q) _⦋n⦌) :
    coneC R p q n (uchain R st) = uchain R (coneD st) := by
  rw [← uchainBasis_apply, coneC, Module.Basis.constr_basis]

theorem d_coneC (p q m : ℕ) (y : ((Dpq.{u} p q).chainComplex (ModuleCat.of R R)).X (m + 1)) :
    (((Dpq.{u} p q).chainComplex (ModuleCat.of R R)).d (m + 2) (m + 1)).hom (coneC R p q (m + 1) y) =
      coneC R p q m ((((Dpq.{u} p q).chainComplex (ModuleCat.of R R)).d (m + 1) m).hom y) +
        ((-1 : R) ^ (m + 2)) • y := by
  have : (((Dpq.{u} p q).chainComplex (ModuleCat.of R R)).d (m + 2) (m + 1)).hom ∘ₗ
      coneC R p q (m + 1) = coneC R p q m ∘ₗ
        (((Dpq.{u} p q).chainComplex (ModuleCat.of R R)).d (m + 1) m).hom +
      ((-1 : R) ^ (m + 2)) • LinearMap.id := by
    refine (uchainBasis R _ (m + 1)).ext fun st => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      uchainBasis_apply, coneC_uchain]
    rw [uchain_d, uchain_d, map_sum, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, coneC_uchain, Fin.val_castSucc]
      congr 2
      exact Dpq_ext (δ_castSucc_coneSimplex st.1 i) (δ_castSucc_coneSimplex st.2 i)
    · rw [Fin.val_last]
      congr 2
      exact Dpq_ext (δ_last_coneSimplex st.1) (δ_last_coneSimplex st.2)
  exact LinearMap.congr_fun this y

/-- The apex vertex `(p, q)`. -/
def apexD (p q : ℕ) : (Dpq.{u} p q) _⦋0⦌ :=
  (stdSimplex.const p (Fin.last p) _, stdSimplex.const q (Fin.last q) _)

theorem d_coneC_zero (p q : ℕ) (v : (Dpq.{u} p q) _⦋0⦌) :
    (((Dpq.{u} p q).chainComplex (ModuleCat.of R R)).d 1 0).hom (coneC R p q 0 (uchain R v)) =
      uchain R (apexD p q) - uchain R v := by
  rw [coneC_uchain, uchain_d, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  have e0 : (Dpq.{u} p q).δ 0 (coneD v) = apexD p q :=
    Dpq_ext (δ_zero_coneSimplex_zero v.1) (δ_zero_coneSimplex_zero v.2)
  have e1 : (Dpq.{u} p q).δ 1 (coneD v) = v :=
    Dpq_ext (δ_last_coneSimplex_zero v.1) (δ_last_coneSimplex_zero v.2)
  rw [e0, e1, sub_eq_add_neg]

theorem coneC_natural {p p' q q' : ℕ} (f : ⦋p'⦌ ⟶ ⦋p⦌) (g : ⦋q'⦌ ⟶ ⦋q⦌)
    (hf : f.toOrderHom (Fin.last p') = Fin.last p) (hg : g.toOrderHom (Fin.last q') = Fin.last q)
    (n : ℕ) (y : ((Dpq.{u} p' q').chainComplex (ModuleCat.of R R)).X n) :
    ((((diagChains R).map (biMap f g)).f (n + 1)).hom (coneC R p' q' n y)) =
      coneC R p q n ((((diagChains R).map (biMap f g)).f n).hom y) := by
  have : ModuleCat.ofHom (coneC R p' q' n) ≫ ((diagChains R).map (biMap f g)).f (n + 1) =
      ((diagChains R).map (biMap f g)).f n ≫ ModuleCat.ofHom (coneC R p q n) := by
    apply ModuleCat.hom_ext
    refine (uchainBasis R _ n).ext fun st => ?_
    change (((diagChains R).map (biMap f g)).f (n + 1)).hom (coneC R p' q' n
      (uchainBasis R _ n st)) = coneC R p q n ((((diagChains R).map (biMap f g)).f n).hom
        (uchainBasis R _ n st))
    rw [uchainBasis_apply, coneC_uchain, diagChains_map_uchain, diagChains_map_uchain]
    refine Eq.trans ?_ (coneC_uchain R _).symm
    congr 1
    exact Dpq_ext (stdSimplex_map_coneSimplex f hf st.1) (stdSimplex_map_coneSimplex g hg st.2)
  exact congrArg (fun φ => φ.hom y) this

end ModelCone

section ModelFaces

variable (R : Type u) [CommRing R]

/-- Chains on `Δ[p] × Δ[q]`. -/
noncomputable abbrev MC (p q : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (Dpq.{u} p q).chainComplex (ModuleCat.of R R)

/-- The face `δ_i × 1 : Δ[p] × Δ[q] ⟶ Δ[p+1] × Δ[q]` on chains. -/
noncomputable def mapLC (p q : ℕ) (i : Fin (p + 2)) : MC R p q ⟶ MC R (p + 1) q :=
  chainComplexMap (diagFunctor.map (biMap.{u} (SimplexCategory.δ i) (𝟙 ⦋q⦌))) (ModuleCat.of R R)

/-- The face `1 × δ_l : Δ[p] × Δ[q] ⟶ Δ[p] × Δ[q+1]` on chains. -/
noncomputable def mapRC (p q : ℕ) (l : Fin (q + 2)) : MC R p q ⟶ MC R p (q + 1) :=
  chainComplexMap (diagFunctor.map (biMap.{u} (𝟙 ⦋p⦌) (SimplexCategory.δ l))) (ModuleCat.of R R)

/-- `mapLC` in degree `m`, as a linear map. -/
noncomputable abbrev mL (p q m : ℕ) (i : Fin (p + 2)) :
    (MC R p q).X m →ₗ[R] (MC R (p + 1) q).X m := ((mapLC R p q i).f m).hom

/-- `mapRC` in degree `m`, as a linear map. -/
noncomputable abbrev mR (p q m : ℕ) (l : Fin (q + 2)) :
    (MC R p q).X m →ₗ[R] (MC R p (q + 1)).X m := ((mapRC R p q l).f m).hom

/-- The differential of `MC R p q`. -/
noncomputable abbrev dC (p q m : ℕ) : (MC R p q).X (m + 1) →ₗ[R] (MC R p q).X m :=
  ((MC R p q).d (m + 1) m).hom

theorem mL_d (p q m : ℕ) (i : Fin (p + 2)) (y : (MC R p q).X (m + 1)) :
    mL R p q m i (dC R p q m y) = dC R (p + 1) q m (mL R p q (m + 1) i y) :=
  hom_comm_apply (mapLC R p q i) (m + 1) m y

theorem mR_d (p q m : ℕ) (l : Fin (q + 2)) (y : (MC R p q).X (m + 1)) :
    mR R p q m l (dC R p q m y) = dC R p (q + 1) m (mR R p q (m + 1) l y) :=
  hom_comm_apply (mapRC R p q l) (m + 1) m y

theorem mL_coneC (p q m : ℕ) (i : Fin (p + 1)) (y : (MC R p q).X m) :
    mL R p q (m + 1) i.castSucc (coneC R p q m y) = coneC R (p + 1) q m (mL R p q m i.castSucc y) :=
  coneC_natural R (SimplexCategory.δ i.castSucc) (𝟙 ⦋q⦌)
    (by
      change i.castSucc.succAbove (Fin.last p) = Fin.last (p + 1)
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)),
        Fin.succ_last])
    rfl m y

theorem mR_coneC (p q m : ℕ) (l : Fin (q + 1)) (y : (MC R p q).X m) :
    mR R p q (m + 1) l.castSucc (coneC R p q m y) = coneC R p (q + 1) m (mR R p q m l.castSucc y) :=
  coneC_natural R (𝟙 ⦋p⦌) (SimplexCategory.δ l.castSucc) rfl
    (by
      change l.castSucc.succAbove (Fin.last q) = Fin.last (q + 1)
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last l)),
        Fin.succ_last])
    m y

theorem mapLC_comp (p q : ℕ) (i : Fin (p + 2)) (i' : Fin (p + 3)) :
    mapLC R p q i ≫ mapLC R (p + 1) q i' =
      chainComplexMap (diagFunctor.map (biMap.{u} (SimplexCategory.δ i ≫ SimplexCategory.δ i')
        (𝟙 ⦋q⦌))) (ModuleCat.of R R) := by
  rw [mapLC, mapLC, ← chainComplexMap_comp', ← Functor.map_comp, biMap_comp, Category.comp_id]

theorem mapRC_comp (p q : ℕ) (l : Fin (q + 2)) (l' : Fin (q + 3)) :
    mapRC R p q l ≫ mapRC R p (q + 1) l' =
      chainComplexMap (diagFunctor.map (biMap.{u} (𝟙 ⦋p⦌)
        (SimplexCategory.δ l ≫ SimplexCategory.δ l'))) (ModuleCat.of R R) := by
  rw [mapRC, mapRC, ← chainComplexMap_comp', ← Functor.map_comp, biMap_comp, Category.comp_id]

theorem mL_mL (p q m : ℕ) (i : Fin (p + 2)) (y : (MC R p q).X m) :
    mL R (p + 1) q m i.castSucc (mL R p q m (Fin.last (p + 1)) y) =
      mL R (p + 1) q m (Fin.last (p + 2)) (mL R p q m i y) := by
  have h := congrArg (fun φ => (φ.f m).hom y) ((mapLC_comp R p q (Fin.last (p + 1)) i.castSucc).trans
    ((congrArg (fun f => chainComplexMap (diagFunctor.map (biMap.{u} f (𝟙 ⦋q⦌)))
      (ModuleCat.of R R)) (SimplexCategory.δ_comp_δ (Fin.le_last i)).symm).trans
        (mapLC_comp R p q i (Fin.last (p + 2))).symm))
  simpa using h

theorem mR_mR (p q m : ℕ) (l : Fin (q + 2)) (y : (MC R p q).X m) :
    mR R p (q + 1) m l.castSucc (mR R p q m (Fin.last (q + 1)) y) =
      mR R p (q + 1) m (Fin.last (q + 2)) (mR R p q m l y) := by
  have h := congrArg (fun φ => (φ.f m).hom y) ((mapRC_comp R p q (Fin.last (q + 1)) l.castSucc).trans
    ((congrArg (fun f => chainComplexMap (diagFunctor.map (biMap.{u} (𝟙 ⦋p⦌) f))
      (ModuleCat.of R R)) (SimplexCategory.δ_comp_δ (Fin.le_last l)).symm).trans
        (mapRC_comp R p q l (Fin.last (q + 2))).symm))
  simpa using h

theorem mL_mR (p q m : ℕ) (i : Fin (p + 2)) (l : Fin (q + 2)) (y : (MC R p q).X m) :
    mL R p (q + 1) m i (mR R p q m l y) = mR R (p + 1) q m l (mL R p q m i y) := by
  have e : mapRC R p q l ≫ mapLC R p (q + 1) i = mapLC R p q i ≫ mapRC R (p + 1) q l := by
    rw [mapLC, mapLC, mapRC, mapRC, ← chainComplexMap_comp', ← chainComplexMap_comp',
      ← Functor.map_comp, ← Functor.map_comp, biMap_comp, biMap_comp, Category.comp_id,
      Category.comp_id, Category.id_comp, Category.id_comp]
  exact congrArg (fun φ => (φ.f m).hom y) e

end ModelFaces

section ModelShuffle

variable (R : Type u) [CommRing R]

/-- The initial vertex `(0, 0)` of `Δ[p] × Δ[q]`. -/
def originD (p q : ℕ) : (Dpq.{u} p q) _⦋0⦌ :=
  (stdSimplex.const p 0 _, stdSimplex.const q 0 _)

/-- **The shuffle chain** `θ_{p,q} ∈ C_{p+q}(Δ[p] × Δ[q])`, defined by the cone recursion
`θ_{p,q} = (-1)^q · c(δ_p × 1)θ_{p-1,q} + c(1 × δ_q)θ_{p,q-1}`, where `c` is the cone with apex
the last vertex `(p, q)`. Unfolding the recursion, `θ_{p,q}` is the signed sum of the nondegenerate
`(p+q)`-simplices of `Δ[p] × Δ[q]` (the `(p, q)`-shuffles, i.e. lattice paths), with sign `(-1)` to
the number of pairs (`q`-step, later `p`-step); this closed form is not formalized here, the
recursion is the definition. -/
noncomputable def shufGen : (n p q : ℕ) → p + q = n → (MC R p q).X n
  | 0, p, q, _ => uchain R (originD p q)
  | n + 1, p, q, h =>
    (match p, h with
      | 0, _ => 0
      | p' + 1, h => ((-1 : R) ^ q) • coneC R (p' + 1) q n
          (mL R p' q n (Fin.last (p' + 1)) (shufGen n p' q (by omega)))) +
    (match q, h with
      | 0, _ => 0
      | q' + 1, h => coneC R p (q' + 1) n
          (mR R p q' n (Fin.last (q' + 1)) (shufGen n p q' (by omega))))

theorem shufGen_succ_succ_zero (n p : ℕ) (h : p + 1 + 0 = n + 1) :
    shufGen R (n + 1) (p + 1) 0 h =
      coneC R (p + 1) 0 n (mL R p 0 n (Fin.last (p + 1)) (shufGen R n p 0 (by omega))) := by
  simp [shufGen]

theorem shufGen_succ_zero_succ (n q : ℕ) (h : 0 + (q + 1) = n + 1) :
    shufGen R (n + 1) 0 (q + 1) h =
      coneC R 0 (q + 1) n (mR R 0 q n (Fin.last (q + 1)) (shufGen R n 0 q (by omega))) := by
  simp [shufGen]

theorem shufGen_succ_succ_succ (n p q : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    shufGen R (n + 1) (p + 1) (q + 1) h =
      ((-1 : R) ^ (q + 1)) • coneC R (p + 1) (q + 1) n
          (mL R p (q + 1) n (Fin.last (p + 1)) (shufGen R n p (q + 1) (by omega))) +
        coneC R (p + 1) (q + 1) n
          (mR R (p + 1) q n (Fin.last (q + 1)) (shufGen R n (p + 1) q (by omega))) := by
  simp [shufGen]

end ModelShuffle

section ModelShuffleBoundary

variable (R : Type u) [CommRing R]

/-- `Σ_i (-1)^i (δ_i × 1)_* θ_{p-1,q}` (zero for `p = 0`), in degree `n`, for `p + q = n + 1`. -/
noncomputable def faceSumL (n p q : ℕ) (h : p + q = n + 1) : (MC R p q).X n :=
  match p, h with
  | 0, _ => 0
  | p' + 1, h => ∑ i : Fin (p' + 2), ((-1 : R) ^ (i : ℕ)) • mL R p' q n i (shufGen R n p' q (by omega))

/-- `Σ_l (-1)^l (1 × δ_l)_* θ_{p,q-1}` (zero for `q = 0`), in degree `n`, for `p + q = n + 1`. -/
noncomputable def faceSumR (n p q : ℕ) (h : p + q = n + 1) : (MC R p q).X n :=
  match q, h with
  | 0, _ => 0
  | q' + 1, h => ∑ l : Fin (q' + 2), ((-1 : R) ^ (l : ℕ)) • mR R p q' n l (shufGen R n p q' (by omega))

/-- The faces `δ_i × 1` with `i < p + 1`. -/
noncomputable def castSumL (n p q : ℕ) (h : p + q = n) : (MC R (p + 1) q).X n :=
  ∑ i : Fin (p + 1), ((-1 : R) ^ (i : ℕ)) • mL R p q n i.castSucc (shufGen R n p q h)

/-- The faces `1 × δ_l` with `l < q + 1`. -/
noncomputable def castSumR (n p q : ℕ) (h : p + q = n) : (MC R p (q + 1)).X n :=
  ∑ l : Fin (q + 1), ((-1 : R) ^ (l : ℕ)) • mR R p q n l.castSucc (shufGen R n p q h)

theorem faceSumL_succ (n p q : ℕ) (h : p + 1 + q = n + 1) :
    faceSumL R n (p + 1) q h = castSumL R n p q (by omega) +
      ((-1 : R) ^ (p + 1)) • mL R p q n (Fin.last (p + 1)) (shufGen R n p q (by omega)) := by
  simp only [faceSumL, castSumL]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

theorem faceSumR_succ (n p q : ℕ) (h : p + (q + 1) = n + 1) :
    faceSumR R n p (q + 1) h = castSumR R n p q (by omega) +
      ((-1 : R) ^ (q + 1)) • mR R p q n (Fin.last (q + 1)) (shufGen R n p q (by omega)) := by
  simp only [faceSumR, castSumR]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

theorem castSumL_shuf_succ (n p q : ℕ) (h : p + (q + 1) = n + 1) :
    castSumL R (n + 1) p (q + 1) h =
      ((-1 : R) ^ (q + 1)) • coneC R (p + 1) (q + 1) n
          (mL R p (q + 1) n (Fin.last (p + 1)) (faceSumL R n p (q + 1) h)) +
        coneC R (p + 1) (q + 1) n (mR R (p + 1) q n (Fin.last (q + 1))
          (castSumL R n p q (by omega))) := by
  cases p with
  | zero =>
    simp only [castSumL, faceSumL, map_zero, smul_zero, zero_add]
    rw [shufGen_succ_zero_succ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mL_coneC, mL_mR]
  | succ p =>
    simp only [castSumL, faceSumL]
    rw [shufGen_succ_succ_succ]
    simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, map_sum]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mL_coneC, mL_mL, smul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mL_coneC, mL_mR]

theorem castSumL_shuf_zero (n p : ℕ) (h : p + 1 + 0 = n + 1) :
    castSumL R (n + 1) (p + 1) 0 h =
      coneC R (p + 2) 0 n (mL R (p + 1) 0 n (Fin.last (p + 2)) (faceSumL R n (p + 1) 0 h)) := by
  simp only [castSumL, faceSumL]
  rw [shufGen_succ_succ_zero]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mL_coneC, mL_mL]

theorem castSumR_shuf_succ (n p q : ℕ) (h : p + 1 + q = n + 1) :
    castSumR R (n + 1) (p + 1) q h =
      ((-1 : R) ^ q) • coneC R (p + 1) (q + 1) n
          (mL R p (q + 1) n (Fin.last (p + 1)) (castSumR R n p q (by omega))) +
        coneC R (p + 1) (q + 1) n (mR R (p + 1) q n (Fin.last (q + 1))
          (faceSumR R n (p + 1) q h)) := by
  cases q with
  | zero =>
    simp only [castSumR, faceSumR, map_zero, add_zero, pow_zero, one_smul]
    rw [shufGen_succ_succ_zero]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mR_coneC, ← mL_mR]
  | succ q =>
    simp only [castSumR, faceSumR]
    rw [shufGen_succ_succ_succ]
    simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, map_sum]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mR_coneC, ← mL_mR, smul_comm]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [mR_coneC, mR_mR]

theorem castSumR_shuf_zero (n q : ℕ) (h : 0 + (q + 1) = n + 1) :
    castSumR R (n + 1) 0 (q + 1) h =
      coneC R 0 (q + 2) n (mR R 0 (q + 1) n (Fin.last (q + 2)) (faceSumR R n 0 (q + 1) h)) := by
  simp only [castSumR, faceSumR]
  rw [shufGen_succ_zero_succ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mR_coneC, mR_mR]

end ModelShuffleBoundary

section ModelShuffleD

variable (R : Type u) [CommRing R]

theorem mL_uchain (p q m : ℕ) (i : Fin (p + 2)) (st : (Dpq.{u} p q) _⦋m⦌) :
    mL R p q m i (uchain R st) =
      uchain R ((diagFunctor.map (biMap.{u} (SimplexCategory.δ i) (𝟙 ⦋q⦌))).app _ st) :=
  uchain_map R _ st

theorem mR_uchain (p q m : ℕ) (l : Fin (q + 2)) (st : (Dpq.{u} p q) _⦋m⦌) :
    mR R p q m l (uchain R st) =
      uchain R ((diagFunctor.map (biMap.{u} (𝟙 ⦋p⦌) (SimplexCategory.δ l))).app _ st) :=
  uchain_map R _ st

theorem d_shufGen_one_zero (h : 1 + 0 = 0 + 1) :
    dC R 1 0 0 (shufGen R 1 1 0 h) = faceSumL R 0 1 0 h + ((-1 : R) ^ 1) • faceSumR R 0 1 0 h := by
  rw [shufGen_succ_succ_zero]
  simp only [faceSumL, faceSumR, smul_zero, add_zero]
  rw [Fin.sum_univ_two]
  simp only [shufGen, mL_uchain]
  rw [d_coneC_zero]
  have e0 : (diagFunctor.map (biMap.{u} (SimplexCategory.δ 0) (𝟙 ⦋0⦌))).app (op ⦋0⦌)
      (originD 0 0) = apexD 1 0 := by
    refine Dpq_ext ?_ ?_
    · ext i : 1
      rfl
    · ext i : 1
      rfl
  rw [e0]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
  rfl

theorem d_shufGen_zero_one (h : 0 + 1 = 0 + 1) :
    dC R 0 1 0 (shufGen R 1 0 1 h) = faceSumL R 0 0 1 h + ((-1 : R) ^ 0) • faceSumR R 0 0 1 h := by
  rw [shufGen_succ_zero_succ]
  simp only [faceSumL, faceSumR, zero_add, pow_zero, one_smul]
  rw [Fin.sum_univ_two]
  simp only [shufGen, mR_uchain]
  rw [d_coneC_zero]
  have e0 : (diagFunctor.map (biMap.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ 0))).app (op ⦋0⦌)
      (originD 0 0) = apexD 0 1 := by
    refine Dpq_ext ?_ ?_
    · ext i : 1
      rfl
    · ext i : 1
      rfl
  rw [e0]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
  rfl

/-- **The boundary of the shuffle chain**: `∂θ_{p,q} = Σ_i (-1)^i (δ_i × 1)θ_{p-1,q} +
(-1)^p Σ_l (-1)^l (1 × δ_l)θ_{p,q-1}`. -/
theorem d_shufGen : ∀ (n p q : ℕ) (h : p + q = n + 1),
    dC R p q n (shufGen R (n + 1) p q h) =
      faceSumL R n p q h + ((-1 : R) ^ p) • faceSumR R n p q h := by
  intro n
  induction n with
  | zero =>
    intro p q h
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = 0 := by omega
      exact d_shufGen_zero_one R h
    · obtain rfl : p = 0 := by omega
      exact d_shufGen_one_zero R h
    · omega
  | succ n ih =>
    intro p q h
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · rcases q with _ | q
      · omega
      rw [shufGen_succ_zero_succ, d_coneC, ← mR_d, ih 0 (q + 1) (by omega), faceSumR_succ R (n + 1) 0 (q + 1),
        castSumR_shuf_zero]
      simp only [faceSumL, zero_add, pow_zero, one_smul]
      obtain rfl : n = q := by omega
      module
    · rcases p with _ | p
      · omega
      rw [shufGen_succ_succ_zero, d_coneC, ← mL_d, ih (p + 1) 0 (by omega), faceSumL_succ R (n + 1) (p + 1) 0,
        castSumL_shuf_zero]
      simp only [faceSumR, smul_zero, add_zero]
      obtain rfl : n = p := by omega
      module
    · rw [shufGen_succ_succ_succ, map_add, map_smul, d_coneC, d_coneC, ← mL_d, ← mR_d,
        ih p (q + 1) (by omega), ih (p + 1) q (by omega), faceSumL_succ R (n + 1) p (q + 1),
        faceSumR_succ R (n + 1) (p + 1) q, castSumL_shuf_succ, castSumR_shuf_succ,
        faceSumR_succ R n p q, faceSumL_succ R n p q]
      simp only [map_add, map_smul, mL_mR]
      obtain rfl : n = p + q := by omega
      match_scalars
      all_goals
        try simp only [pow_add, pow_one, mul_neg, neg_mul, neg_neg]
        try ring_nf
      all_goals simp only [mul_comm q 2, pow_mul, neg_one_sq, one_pow, one_mul, sub_self]

end ModelShuffleD

section TotSingleD

variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))

theorem totD_single_succ_succ (n a b : ℕ) (h : a + 1 + (b + 1) = n + 1)
    (y : (B.X (a + 1)).X (b + 1)) :
    totD B (n + 1) n rfl (Pi.single (M := fun r : Anti (n + 1) => ((B.X r.1.1).X r.1.2 : Type u))
      ⟨(a + 1, b + 1), h⟩ y) =
      Pi.single (M := fun r : Anti n => ((B.X r.1.1).X r.1.2 : Type u)) ⟨(a, b + 1), by
        simp only; omega⟩ (((B.d (a + 1) a).f (b + 1)).hom y) +
      Pi.single (M := fun r : Anti n => ((B.X r.1.1).X r.1.2 : Type u)) ⟨(a + 1, b), by
        simp only; omega⟩ (((-1 : R) ^ (a + 1)) • ((B.X (a + 1)).d (b + 1) b).hom y) := by
  funext ⟨⟨v, c⟩, hp⟩
  rw [totD_apply, Pi.add_apply]
  congr 1
  · by_cases hv : v = a ∧ c = b + 1
    · obtain ⟨rfl, rfl⟩ := hv
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun e => hv ⟨by have := congrArg (·.1.1) e; simp at this; omega,
          congrArg (·.1.2) e⟩), Pi.single_eq_of_ne (fun e => hv ⟨congrArg (·.1.1) e,
          congrArg (·.1.2) e⟩), map_zero]
  · by_cases hv : v = a + 1 ∧ c = b
    · obtain ⟨rfl, rfl⟩ := hv
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun e => hv ⟨congrArg (·.1.1) e,
          by have := congrArg (·.1.2) e; simp at this; omega⟩), Pi.single_eq_of_ne
          (fun e => hv ⟨congrArg (·.1.1) e, congrArg (·.1.2) e⟩), map_zero, smul_zero]

theorem totD_single_succ_zero (n a : ℕ) (h : a + 1 + 0 = n + 1) (y : (B.X (a + 1)).X 0) :
    totD B (n + 1) n rfl (Pi.single (M := fun r : Anti (n + 1) => ((B.X r.1.1).X r.1.2 : Type u))
      ⟨(a + 1, 0), h⟩ y) =
      Pi.single (M := fun r : Anti n => ((B.X r.1.1).X r.1.2 : Type u)) ⟨(a, 0), by
        simp only; omega⟩ (((B.d (a + 1) a).f 0).hom y) := by
  funext ⟨⟨v, c⟩, hp⟩
  rw [totD_apply]
  have e2 : Pi.single (M := fun r : Anti (n + 1) => ((B.X r.1.1).X r.1.2 : Type u))
      ⟨(a + 1, 0), h⟩ y ⟨(v, c + 1), by simp only at hp ⊢; omega⟩ = 0 :=
    Pi.single_eq_of_ne (fun e => by have := congrArg (·.1.2) e; simp at this) _
  rw [e2, map_zero, smul_zero, add_zero]
  by_cases hv : v = a ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hv
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (fun e => hv ⟨by have := congrArg (·.1.1) e; simp at this; omega,
        congrArg (·.1.2) e⟩), Pi.single_eq_of_ne (fun e => hv ⟨congrArg (·.1.1) e,
        congrArg (·.1.2) e⟩), map_zero]

theorem totD_single_zero_succ (n b : ℕ) (h : 0 + (b + 1) = n + 1) (y : (B.X 0).X (b + 1)) :
    totD B (n + 1) n rfl (Pi.single (M := fun r : Anti (n + 1) => ((B.X r.1.1).X r.1.2 : Type u))
      ⟨(0, b + 1), h⟩ y) =
      Pi.single (M := fun r : Anti n => ((B.X r.1.1).X r.1.2 : Type u)) ⟨(0, b), by
        simp only; omega⟩ (((B.X 0).d (b + 1) b).hom y) := by
  funext ⟨⟨v, c⟩, hp⟩
  rw [totD_apply]
  have e1 : Pi.single (M := fun r : Anti (n + 1) => ((B.X r.1.1).X r.1.2 : Type u))
      ⟨(0, b + 1), h⟩ y ⟨(v + 1, c), by simp only at hp ⊢; omega⟩ = 0 :=
    Pi.single_eq_of_ne (fun e => by have := congrArg (·.1.1) e; simp at this) _
  rw [e1, map_zero, zero_add]
  by_cases hv : v = 0 ∧ c = b
  · obtain ⟨rfl, rfl⟩ := hv
    rw [Pi.single_eq_same, Pi.single_eq_same, pow_zero, one_smul]
  · rw [Pi.single_eq_of_ne (fun e => hv ⟨congrArg (·.1.1) e,
        by have := congrArg (·.1.2) e; simp at this; omega⟩), Pi.single_eq_of_ne
        (fun e => hv ⟨congrArg (·.1.1) e, congrArg (·.1.2) e⟩), map_zero, smul_zero]

end TotSingleD

section Nabla

variable (R : Type u) [CommRing R]

/-- The shuffle chains as generators for `totFree`. -/
noncomputable def shufGenAnti (n : ℕ) (j : (totFree (R := R)).J n) :
    ((diagChains R).obj ((totFree (R := R)).M n j)).X n :=
  shufGen R n j.1.1 j.1.2 j.2

/-- The shuffle map `Tot_n(R[X]) ⟶ C_n(diag X)` in degree `n`: the natural extension of the
shuffle chains `θ_{p,q}` on the universal bisimplices. -/
noncomputable def nablaX (n : ℕ) (X : SimplicialObject SSet.{u}) :
    ((totChains R).obj X).X n →ₗ[R] ((diagChains R).obj X).X n :=
  (totFree (R := R)).extend (diagChains R) n n (shufGenAnti R n) X

theorem single_uchain_eq (n : ℕ) (X : SimplicialObject SSet.{u}) (r : Anti n)
    (s : (X.obj (op ⦋r.1.1⦌)).obj (op ⦋r.1.2⦌)) :
    (Pi.single (M := fun q : Anti n => ((((bicomplexFunctor R).obj X).X q.1.1).X q.1.2 : Type u))
      r (uchain R s) : ((totChains R).obj X).X n) =
      (((totChains R).map (yo s)).f n).hom ((totFree (R := R)).ι n r) := by
  funext q
  change Pi.single (M := fun q : Anti n => ((((bicomplexFunctor R).obj X).X q.1.1).X q.1.2 : Type u))
      r (uchain R s) q =
    ((chainComplexMap ((yo s).app (op ⦋q.1.1⦌)) (ModuleCat.of R R)).f q.1.2).hom
      (Pi.single (M := fun q : Anti n =>
        ((((bicomplexFunctor R).obj (bisimplex.{u} r.1.1 r.1.2)).X q.1.1).X q.1.2 : Type u))
        r (uchain R (bisimplexι r.1.1 r.1.2)) q)
  by_cases hq : q = r
  · subst hq
    refine (Pi.single_eq_same (M := fun q : Anti n =>
      ((((bicomplexFunctor R).obj X).X q.1.1).X q.1.2 : Type u)) q _).trans ?_
    refine Eq.trans ?_ (congrArg _ (Pi.single_eq_same (M := fun q : Anti n =>
        ((((bicomplexFunctor R).obj (bisimplex.{u} q.1.1 q.1.2)).X q.1.1).X q.1.2 : Type u))
        q _).symm)
    exact (congrArg (uchain R) (yo_ι s)).symm.trans (uchain_map R _ _).symm
  · refine (Pi.single_eq_of_ne (M := fun q : Anti n =>
      ((((bicomplexFunctor R).obj X).X q.1.1).X q.1.2 : Type u)) hq _).trans ?_
    refine Eq.trans ?_ (congrArg _ (Pi.single_eq_of_ne (M := fun q : Anti n =>
        ((((bicomplexFunctor R).obj (bisimplex.{u} r.1.1 r.1.2)).X q.1.1).X q.1.2 : Type u))
        hq _).symm)
    exact (map_zero _).symm

theorem nablaX_single (n : ℕ) (X : SimplicialObject SSet.{u}) (r : Anti n)
    (s : (X.obj (op ⦋r.1.1⦌)).obj (op ⦋r.1.2⦌)) :
    nablaX R n X (Pi.single (M := fun q : Anti n =>
      ((((bicomplexFunctor R).obj X).X q.1.1).X q.1.2 : Type u)) r (uchain R s)) =
      (((diagChains R).map (yo s)).f n).hom (shufGen R n r.1.1 r.1.2 r.2) := by
  rw [single_uchain_eq, nablaX]
  erw [FreeModels.extend_map_ι]
  rfl

theorem yo_δh (p q : ℕ) (i : Fin (p + 2)) :
    yo (((bisimplex.{u} (p + 1) q).δ i).app (op ⦋q⦌) (bisimplexι (p + 1) q)) =
      biMap.{u} (SimplexCategory.δ i) (𝟙 ⦋q⦌) := by
  rw [eq_yo (biMap.{u} (SimplexCategory.δ i) (𝟙 ⦋q⦌))]
  rfl

theorem yo_δv (p q : ℕ) (l : Fin (q + 2)) :
    yo (((bisimplex.{u} p (q + 1)).obj (op ⦋p⦌)).δ l (bisimplexι p (q + 1))) =
      biMap.{u} (𝟙 ⦋p⦌) (SimplexCategory.δ l) := by
  rw [eq_yo (biMap.{u} (𝟙 ⦋p⦌) (SimplexCategory.δ l))]
  rfl

end Nabla

section NablaChain

variable (R : Type u) [CommRing R]

/-- `uchain`, typed as an element of the bicomplex component `R[X_{a,b}]`. -/
noncomputable abbrev buchain (X : SimplicialObject SSet.{u}) {a b : ℕ}
    (s : (X.obj (op ⦋a⦌)).obj (op ⦋b⦌)) : (((bicomplexFunctor R).obj X).X a).X b :=
  uchain R s

theorem bicomplex_dv_buchain (X : SimplicialObject SSet.{u}) (a b : ℕ)
    (x : (X.obj (op ⦋a⦌)).obj (op ⦋b + 1⦌)) :
    ((((bicomplexFunctor R).obj X).X a).d (b + 1) b).hom (buchain R X x) =
      ∑ l : Fin (b + 2), ((-1 : R) ^ (l : ℕ)) • buchain R X ((X.obj (op ⦋a⦌)).δ l x) :=
  uchain_d _ _ _

theorem bicomplex_dh_buchain (X : SimplicialObject SSet.{u}) (a b : ℕ)
    (x : (X.obj (op ⦋a + 1⦌)).obj (op ⦋b⦌)) :
    ((((bicomplexFunctor R).obj X).d (a + 1) a).f b).hom (buchain R X x) =
      ∑ i : Fin (a + 2), ((-1 : R) ^ (i : ℕ)) • buchain R X ((X.δ i).app (op ⦋b⦌) x) :=
  bicomplex_dh_uchain X a b x

/-- `nablaX` with domain the product module `TotX`. -/
noncomputable def nablaT (n : ℕ) (X : SimplicialObject SSet.{u}) :
    TotX ((bicomplexFunctor R).obj X) n →ₗ[R] ((diagChains R).obj X).X n :=
  nablaX R n X

theorem nablaT_single (n : ℕ) (X : SimplicialObject SSet.{u}) (r : Anti n)
    (s : (X.obj (op ⦋r.1.1⦌)).obj (op ⦋r.1.2⦌)) :
    nablaT R n X (Pi.single (M := fun q : Anti n =>
      ((((bicomplexFunctor R).obj X).X q.1.1).X q.1.2 : Type u)) r (buchain R X s)) =
      (((diagChains R).map (yo s)).f n).hom (shufGen R n r.1.1 r.1.2 r.2) :=
  nablaX_single R n X r s

theorem nablaT_single_sum (n : ℕ) (X : SimplicialObject SSet.{u}) (r : Anti n) {ι : Type}
    [Fintype ι] (c : ι → R) (s : ι → (X.obj (op ⦋r.1.1⦌)).obj (op ⦋r.1.2⦌)) :
    nablaT R n X (Pi.single (M := fun q : Anti n =>
      ((((bicomplexFunctor R).obj X).X q.1.1).X q.1.2 : Type u)) r
        (∑ i, c i • buchain R X (s i))) =
      ∑ i, c i • (((diagChains R).map (yo (s i))).f n).hom (shufGen R n r.1.1 r.1.2 r.2) := by
  rw [← LinearMap.coe_single (R := R), map_sum]
  simp only [map_smul, LinearMap.coe_single, map_sum, nablaT_single]

theorem nablaT_totD_single (n p q : ℕ) (h : p + q = n + 1) :
    nablaT R n (bisimplex.{u} p q)
      (totD _ (n + 1) n rfl (Pi.single (M := fun r : Anti (n + 1) =>
        ((((bicomplexFunctor R).obj (bisimplex.{u} p q)).X r.1.1).X r.1.2 : Type u)) ⟨(p, q), h⟩
          (buchain R (bisimplex.{u} p q) (bisimplexι p q)))) =
      faceSumL R n p q h + ((-1 : R) ^ p) • faceSumR R n p q h := by
  rcases p with _ | p <;> rcases q with _ | q
  · simp at h
  · rw [totD_single_zero_succ]
    rw [bicomplex_dv_buchain, nablaT_single_sum]
    simp only [faceSumL, faceSumR, zero_add, pow_zero, one_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [yo_δv]
    rfl
  · rw [totD_single_succ_zero]
    rw [bicomplex_dh_buchain, nablaT_single_sum]
    simp only [faceSumL, faceSumR, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [yo_δh]
    rfl
  · rw [totD_single_succ_succ, map_add]
    rw [bicomplex_dh_buchain, bicomplex_dv_buchain, nablaT_single_sum, Finset.smul_sum]
    simp only [smul_smul]
    rw [nablaT_single_sum]
    simp only [faceSumL, faceSumR, Finset.smul_sum, smul_smul]
    congr 1

theorem nablaX_ι (n : ℕ) (j : Anti n) :
    nablaX R n _ ((totFree (R := R)).ι n j) = shufGen R n j.1.1 j.1.2 j.2 :=
  (totFree (R := R)).extend_ι n n (shufGenAnti R n) j

theorem nablaX_natural (n : ℕ) {X Y : SimplicialObject SSet.{u}} (g : X ⟶ Y)
    (x : ((totChains R).obj X).X n) :
    nablaX R n Y ((((totChains R).map g).f n).hom x) =
      (((diagChains R).map g).f n).hom (nablaX R n X x) :=
  (totFree (R := R)).extend_natural n n _ g x

theorem d_nablaX_ι (n : ℕ) (j : (totFree (R := R)).J (n + 1)) :
    ((((diagChains R).obj ((totFree (R := R)).M (n + 1) j)).d (n + 1) n).hom
      (nablaX R (n + 1) _ ((totFree (R := R)).ι (n + 1) j))) =
      nablaX R n _ ((((totChains R).obj _).d (n + 1) n).hom ((totFree (R := R)).ι (n + 1) j)) := by
  obtain ⟨⟨p, q⟩, h⟩ := j
  have e1 : nablaX R (n + 1) _ ((totFree (R := R)).ι (n + 1) ⟨(p, q), h⟩) = shufGen R (n + 1) p q h :=
    (totFree (R := R)).extend_ι (n + 1) (n + 1) (shufGenAnti R (n + 1)) ⟨(p, q), h⟩
  have e2 : (((totChains R).obj (bisimplex.{u} p q)).d (n + 1) n).hom
      ((totFree (R := R)).ι (n + 1) ⟨(p, q), h⟩) =
      totD _ (n + 1) n rfl (Pi.single (M := fun r : Anti (n + 1) =>
        ((((bicomplexFunctor R).obj (bisimplex.{u} p q)).X r.1.1).X r.1.2 : Type u)) ⟨(p, q), h⟩
          (buchain R (bisimplex.{u} p q) (bisimplexι p q))) :=
    tot_d_apply _ _ _ rfl _
  rw [e1]
  erw [e2]
  exact (d_shufGen R n p q h).trans (nablaT_totD_single R n p q h).symm

theorem d_nablaX (n : ℕ) (X : SimplicialObject SSet.{u}) (x : ((totChains R).obj X).X (n + 1)) :
    ((((diagChains R).obj X).d (n + 1) n).hom (nablaX R (n + 1) X x)) =
      nablaX R n X ((((totChains R).obj X).d (n + 1) n).hom x) := by
  have : ModuleCat.ofHom (nablaX R (n + 1) X) ≫ ((diagChains R).obj X).d (n + 1) n =
      ((totChains R).obj X).d (n + 1) n ≫ ModuleCat.ofHom (nablaX R n X) := by
    apply ModuleCat.hom_ext
    refine ((totFree (R := R)).basis (n + 1) X).ext fun jg => ?_
    obtain ⟨j, g⟩ := jg
    change (((diagChains R).obj X).d (n + 1) n).hom (nablaX R (n + 1) X _) =
      nablaX R n X ((((totChains R).obj X).d (n + 1) n).hom _)
    rw [FreeModels.basis_apply, nablaX_natural, ← hom_comm_apply, d_nablaX_ι,
      ← hom_comm_apply ((totChains R).map g),
      nablaX_natural]
  exact congrArg (fun φ => φ.hom x) this

/-- **The Eilenberg–Zilber shuffle map** `∇ : Tot(R[X]) ⟶ C_*(diag X; R)`, natural in the
bisimplicial set `X`: on the universal bisimplex of bidegree `(p, q)` it is the shuffle chain
`θ_{p,q}` (`shufGen`). -/
noncomputable def nabla : totChains R ⟶ diagChains R where
  app X :=
    { f n := ModuleCat.ofHom (nablaX R n X)
      comm' i j hij := by
        simp only [ComplexShape.down_Rel] at hij
        subst hij
        ext x
        exact d_nablaX R j X x }
  naturality X Y h := by
    ext n x
    exact ((totFree (R := R)).extend_natural n n _ h x)

theorem nabla_app_f (n : ℕ) (X : SimplicialObject SSet.{u}) :
    (((nabla R).app X).f n).hom = nablaX R n X := rfl

end NablaChain

section NablaEz

variable (R : Type u) [CommRing R]

theorem nablaX_zero (X : SimplicialObject SSet.{u}) (x : ((totChains R).obj X).X 0) :
    nablaX R 0 X x = ezZero R X x := by
  have : nablaX R 0 X = ezZero R X := by
    refine ((totFree (R := R)).basis 0 X).ext fun jg => ?_
    obtain ⟨j, g⟩ := jg
    rw [FreeModels.basis_apply, nablaX_natural, ezZero_natural]
    congr 1
    obtain rfl := anti0_eq j
    rw [nablaX_ι]
    change uchain R (originD 0 0) = uchain R (bisimplexι 0 0)
    congr 1
    exact Prod.ext (@Subsingleton.elim _ (Δ0_subsingleton 0) _ _)
      (@Subsingleton.elim _ (Δ0_subsingleton 0) _ _)
  rw [this]

theorem nabla_ezHom_zero (X : SimplicialObject SSet.{u}) (x : ((totChains R).obj X).X 0) :
    (((nabla R).app X).f 0).hom x = (((ezHom R).app X).f 0).hom x := by
  rw [nabla_app_f, nablaX_zero, ezHom_app_f_zero]

/-- The natural homotopy operator between `∇` and the acyclic-models Eilenberg–Zilber map. -/
noncomputable def nablaEzH (n : ℕ) (X : SimplicialObject SSet.{u}) :
    ((totChains R).obj X).X n →ₗ[R] ((diagChains R).obj X).X (n + 1) :=
  (totFree (R := R)).extend (diagChains R) n (n + 1)
    ((totFree (R := R)).homotopyGen (nabla R) (ezHom R) n) X

theorem nablaEzH_natural (n : ℕ) {X Y : SimplicialObject SSet.{u}} (g : X ⟶ Y)
    (x : ((totChains R).obj X).X n) :
    nablaEzH R n Y ((((totChains R).map g).f n).hom x) =
      (((diagChains R).map g).f (n + 1)).hom (nablaEzH R n X x) :=
  (totFree (R := R)).extend_natural n (n + 1) _ g x

/-- `∇ - EZ = dH + Hd` in positive degrees. -/
theorem nabla_sub_ezHom (n : ℕ) (X : SimplicialObject SSet.{u})
    (x : ((totChains R).obj X).X (n + 1)) :
    (((nabla R).app X).f (n + 1)).hom x - (((ezHom R).app X).f (n + 1)).hom x =
      ((((diagChains R).obj X).d (n + 2) (n + 1)).hom (nablaEzH R (n + 1) X x)) +
        nablaEzH R n X ((((totChains R).obj X).d (n + 1) n).hom x) :=
  (totFree (R := R)).homotopyGen_spec (nabla R) (ezHom R) (nabla_ezHom_zero R)
    (fun n _ z hz => posAcyclic_diagChains_bisimplex _ _ n z hz) n X x

end NablaEz

section RelativeShuffle

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

/-- The bicomplex `R[F ⊠ H]`. -/
noncomputable abbrev BH (H : SSet.{u}) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (bicomplexFunctor R).obj (extProd F H)

/-- `C_*(diag(F ⊠ H)) ≅ C_*(H × F)`, typed from `diagChains`. -/
noncomputable abbrev diagIsoC (H : SSet.{u}) :
    (diagChains R).obj (extProd F H) ⟶ (H ⊗ F).chainComplex (ModuleCat.of R R) :=
  chainComplexMap (diagExtProdIso F H).hom (ModuleCat.of R R)

/-- `∇` on `F ⊠ H`, typed from `tot`. -/
noncomputable abbrev nablaT' (H : SSet.{u}) :
    tot (BH R F H) ⟶ (diagChains R).obj (extProd F H) :=
  (nabla R).app (extProd F H)

/-- The acyclic-models map on `F ⊠ H`, typed from `tot`. -/
noncomputable abbrev ezT (H : SSet.{u}) : tot (BH R F H) ⟶ (diagChains R).obj (extProd F H) :=
  (ezHom R).app (extProd F H)

/-- The homotopy operator on `F ⊠ H`, typed from `tot`. -/
noncomputable abbrev HmT (n : ℕ) (H : SSet.{u}) :
    (tot (BH R F H)).X n ⟶ ((diagChains R).obj (extProd F H)).X (n + 1) :=
  ModuleCat.ofHom (nablaEzH R n (extProd F H))

/-- The shuffle map `Tot R[F ⊠ H] ⟶ C_*(H × F)`. -/
noncomputable def nablaProd (H : SSet.{u}) :
    tot (BH R F H) ⟶ (H ⊗ F).chainComplex (ModuleCat.of R R) :=
  nablaT' R F H ≫ diagIsoC R F H

theorem ezProd_eq (H : SSet.{u}) : ezProd R F H = ezT R F H ≫ diagIsoC R F H := rfl

/-- `C_*(Δ[a] × F) ⟶ N_*(Δ[a] × F)/N_*(∂Δ[a] × F)`: normalization followed by the projection. -/
noncomputable def relQ : ((Δ[a] : SSet.{u}) ⊗ F).chainComplex (ModuleCat.of R R) ⟶
    relNormChains R a F :=
  ((Δ[a] : SSet.{u}) ⊗ F).toNormalizedChainComplex (ModuleCat.of R R) ≫
    cokernel.π (normalizedChainComplexMap (prodBd a F) (ModuleCat.of R R))

theorem prodBd_relQ :
    chainComplexMap (prodBd a F) (ModuleCat.of R R) ≫ relQ R a F = 0 := by
  rw [relQ, ← Category.assoc, ← toNormalizedChainComplex_normalizedChainComplexMap,
    Category.assoc, cokernel.condition, comp_zero]

theorem diag_extProdBd_iso :
    (diagChains R).map (extProdBd a F) ≫ diagIsoC R F Δ[a] =
      diagIsoC R F (∂Δ[a] : SSet.{u}) ≫ chainComplexMap (prodBd a F) (ModuleCat.of R R) := by
  change chainComplexMap (diagFunctor.map (extProdMap (𝟙 F) (∂Δ[a]).ι)) (ModuleCat.of R R) ≫
      chainComplexMap (diagExtProdIso F Δ[a]).hom (ModuleCat.of R R) =
    chainComplexMap (diagExtProdIso F (∂Δ[a] : SSet.{u})).hom (ModuleCat.of R R) ≫
      chainComplexMap (prodBd a F) (ModuleCat.of R R)
  rw [← chainComplexMap_comp', ← chainComplexMap_comp', diagExtProdIso_hom_naturality,
    tensorHom_id]

theorem nablaT'_eq_ezT_add (n : ℕ) (H : SSet.{u}) :
    (nablaT' R F H).f (n + 1) = (ezT R F H).f (n + 1) +
      (HmT R F (n + 1) H ≫ ((diagChains R).obj (extProd F H)).d (n + 2) (n + 1) +
        (tot (BH R F H)).d (n + 1) n ≫ HmT R F n H) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have e := nabla_sub_ezHom R n (extProd F H) x
  rw [sub_eq_iff_eq_add'] at e
  exact e

theorem nablaT'_zero (H : SSet.{u}) : (nablaT' R F H).f 0 = (ezT R F H).f 0 := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => nabla_ezHom_zero R _ x

theorem HmT_zero (H : SSet.{u}) : HmT R F 0 H = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change (totFree (R := R)).extend (diagChains R) 0 1 (fun _ => 0) _ x = 0
  rw [FreeModels.extend_zero]
  rfl

theorem HmT_bd (n : ℕ) :
    (totMap (biBd R a F)).f n ≫ HmT R F n Δ[a] =
      HmT R F n (∂Δ[a] : SSet.{u}) ≫ ((diagChains R).map (extProdBd a F)).f (n + 1) := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => nablaEzH_natural R n (extProdBd a F) x

theorem nablaT'_bd :
    totMap (biBd R a F) ≫ nablaT' R F Δ[a] =
      nablaT' R F (∂Δ[a] : SSet.{u}) ≫ (diagChains R).map (extProdBd a F) :=
  (nabla R).naturality (extProdBd a F)

/-- **Comparison of `∇` with the acyclic-models map on relative chains**: for a chain `v` whose
boundary comes from `∂Δ[a]`, the two images in `N_*(Δ[a] × F)/N_*(∂Δ[a] × F)` differ by a
boundary. -/
theorem relQ_nabla_ez {A : ModuleCat.{u} R} (i : ℕ) (v : A ⟶ (tot (BH R F Δ[a])).X i)
    (w : A ⟶ (tot (BH R F (∂Δ[a] : SSet.{u}))).X (i - 1))
    (hw : w ≫ (totMap (biBd R a F)).f (i - 1) = v ≫ (tot (BH R F Δ[a])).d i (i - 1)) :
    v ≫ (nablaProd R F Δ[a] ≫ relQ R a F).f i =
      v ≫ (ezProd R F Δ[a] ≫ relQ R a F).f i +
        (v ≫ HmT R F i Δ[a] ≫ (diagIsoC R F Δ[a] ≫ relQ R a F).f (i + 1)) ≫
          (relNormChains R a F).d (i + 1) i := by
  cases i with
  | zero =>
    rw [HmT_zero, zero_comp, comp_zero, zero_comp, add_zero]
    simp only [nablaProd, ezProd_eq, HomologicalComplex.comp_f, nablaT'_zero, Category.assoc]
  | succ n =>
    change w ≫ (totMap (biBd R a F)).f n = v ≫ (tot (BH R F Δ[a])).d (n + 1) n at hw
    have hbd : v ≫ (tot (BH R F Δ[a])).d (n + 1) n ≫ HmT R F n Δ[a] ≫
        (diagIsoC R F Δ[a]).f (n + 1) ≫ (relQ R a F).f (n + 1) = 0 := by
      calc v ≫ (tot (BH R F Δ[a])).d (n + 1) n ≫ HmT R F n Δ[a] ≫
            (diagIsoC R F Δ[a]).f (n + 1) ≫ (relQ R a F).f (n + 1)
          = (w ≫ (totMap (biBd R a F)).f n) ≫ HmT R F n Δ[a] ≫
            (diagIsoC R F Δ[a]).f (n + 1) ≫ (relQ R a F).f (n + 1) := by
              rw [hw, Category.assoc]
        _ = w ≫ HmT R F n (∂Δ[a] : SSet.{u}) ≫ ((diagChains R).map (extProdBd a F) ≫
            diagIsoC R F Δ[a]).f (n + 1) ≫ (relQ R a F).f (n + 1) := by
              rw [Category.assoc, reassoc_of% HmT_bd R a F n, HomologicalComplex.comp_f,
                Category.assoc]
        _ = w ≫ HmT R F n (∂Δ[a] : SSet.{u}) ≫ (diagIsoC R F (∂Δ[a] : SSet.{u})).f (n + 1) ≫
            (chainComplexMap (prodBd a F) (ModuleCat.of R R) ≫ relQ R a F).f (n + 1) := by
              rw [diag_extProdBd_iso, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
                Category.assoc]
        _ = 0 := by
              rw [prodBd_relQ, HomologicalComplex.zero_f, comp_zero, comp_zero, comp_zero]
    have hcomm : HmT R F (n + 1) Δ[a] ≫
        ((diagChains R).obj (extProd F Δ[a])).d (n + 2) (n + 1) ≫
          (diagIsoC R F Δ[a]).f (n + 1) ≫ (relQ R a F).f (n + 1) =
        HmT R F (n + 1) Δ[a] ≫ (diagIsoC R F Δ[a]).f (n + 2) ≫
          (relQ R a F).f (n + 2) ≫ (relNormChains R a F).d (n + 2) (n + 1) := by
      rw [← HomologicalComplex.Hom.comm_assoc, ← HomologicalComplex.Hom.comm]
    simp only [nablaProd, ezProd_eq, HomologicalComplex.comp_f, Category.assoc]
    rw [nablaT'_eq_ezT_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hbd, add_zero, hcomm]

end RelativeShuffle

section ShuffleIdentification

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

/-- **The relative shuffle map** `C_k(F) ⟶ (N_*(Δ[a] × F)/N_*(∂Δ[a] × F))_{a+k}`: a `k`-chain `z`
goes to the class of the Eilenberg–Zilber shuffle `∇(z ⊠ ι_a)` of `z` with the top simplex `ι_a`
(in the `F`-first order of the bisimplicial set `F ⊠ Δ[a]`). -/
noncomputable def relShuffle (k : ℕ) :
    (F.chainComplex (ModuleCat.of R R)).X k ⟶ (relNormChains R a F).X (a + k) :=
  upsilonHom R F a k ≫ (nablaProd R F Δ[a] ≫ relQ R a F).f (a + k)

theorem homClass_eq_zero_of_boundary {A : ModuleCat.{u} R} (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (i : ℕ) (x : A ⟶ K.X i) (y : A ⟶ K.X (i + 1)) (h : x = y ≫ K.d (i + 1) i)
    (hx : x ≫ K.d i (i - 1) = 0) : homClass K i x hx = 0 :=
  K.liftCycles_homologyπ_eq_zero_of_boundary x (i - 1) (down_nat_next i) y h

theorem totMap_biBd_nablaProd_relQ :
    totMap (biBd R a F) ≫ nablaProd R F Δ[a] ≫ relQ R a F = 0 := by
  rw [nablaProd, Category.assoc, reassoc_of% nablaT'_bd R a F, reassoc_of% diag_extProdBd_iso R a F,
    prodBd_relQ, comp_zero, comp_zero]

/-- The boundary of `z ⊠ ι_a` (for a cycle `z`) comes from `F ⊠ ∂Δ[a]`. -/
theorem exists_upsilon_d_lift (k : ℕ) (x : ModuleCat.of R R ⟶ (F.chainComplex (ModuleCat.of R R)).X k)
    (hx : x ≫ (F.chainComplex (ModuleCat.of R R)).d k (k - 1) = 0) :
    ∃ w : ModuleCat.of R R ⟶ (tot (BH R F (∂Δ[a] : SSet.{u}))).X (a + k - 1),
      w ≫ (totMap (biBd R a F)).f (a + k - 1) =
        (x ≫ upsilonHom R F a k) ≫ (tot (BH R F Δ[a])).d (a + k) (a + k - 1) := by
  have hS := (totShortComplex_shortExact R a F).map_of_exact
    (HomologicalComplex.eval _ _ (a + k - 1))
  have := hS.mono_f
  have hk : ((x ≫ upsilonHom R F a k) ≫ (tot (BH R F Δ[a])).d (a + k) (a + k - 1)) ≫
      ((totShortComplex R a F).map (HomologicalComplex.eval _ _ (a + k - 1))).g = 0 := by
    change ((x ≫ upsilonHom R F a k) ≫ (tot (BH R F Δ[a])).d (a + k) (a + k - 1)) ≫
      (totMap (cokernel.π (biBd R a F))).f (a + k - 1) = 0
    rw [Category.assoc, ← (totMap (cokernel.π (biBd R a F))).comm]
    simpa only [Category.assoc] using upsilon_π_cycle R F a k x hx
  exact ⟨hS.exact.lift _ hk, hS.exact.lift_f _ hk⟩

theorem relShuffle_cycle (k : ℕ) (x : ModuleCat.of R R ⟶ (F.chainComplex (ModuleCat.of R R)).X k)
    (hx : x ≫ (F.chainComplex (ModuleCat.of R R)).d k (k - 1) = 0) :
    (x ≫ relShuffle R a F k) ≫ (relNormChains R a F).d (a + k) (a + k - 1) = 0 := by
  obtain ⟨w, hw⟩ := exists_upsilon_d_lift R a F k x hx
  have h0 := congrArg (fun φ => φ.f (a + k - 1)) (totMap_biBd_nablaProd_relQ R a F)
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at h0
  calc (x ≫ relShuffle R a F k) ≫ (relNormChains R a F).d (a + k) (a + k - 1)
      = ((x ≫ upsilonHom R F a k) ≫ (tot (BH R F Δ[a])).d (a + k) (a + k - 1)) ≫
          (nablaProd R F Δ[a] ≫ relQ R a F).f (a + k - 1) := by
        rw [relShuffle, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          HomologicalComplex.Hom.comm]
    _ = 0 := by
        rw [← hw, Category.assoc, HomologicalComplex.comp_f, h0, comp_zero]

theorem totMap_π_τ₃_τ₃ :
    totMap (cokernel.π (biBd R a F)) ≫ (totToPair R a F).τ₃ ≫ (pairNormalize R a F).τ₃ =
      ezProd R F Δ[a] ≫ relQ R a F := by
  have c3 : cokernel.π (chainComplexMap (prodBd a F) (ModuleCat.of R R)) ≫
      (pairNormalize R a F).τ₃ = ((Δ[a] : SSet.{u}) ⊗ F).toNormalizedChainComplex
        (ModuleCat.of R R) ≫ cokernel.π (normalizedChainComplexMap (prodBd a F)
          (ModuleCat.of R R)) := cokernel.π_desc _ _ _
  rw [reassoc_of% totToPair_τ₃_fac, c3]
  rfl

/-- **The shuffle identification.** For a cycle `z` of `C_k(F)`, the inverse of the comparison
`relSimplexProdHomology` sends `[z]` to the class of the relative shuffle `∇(z ⊠ ι_a)`. -/
theorem homClass_relSimplexProdHomology_inv_eq_relShuffle (k : ℕ)
    (x : ModuleCat.of R R ⟶ (F.chainComplex (ModuleCat.of R R)).X k)
    (hx : x ≫ (F.chainComplex (ModuleCat.of R R)).d k (k - 1) = 0) :
    homClass _ k x hx ≫ (qisoHomologyIso _ (F.homotopyEquivNormalizedChainComplex
      (ModuleCat.of R R)).quasiIso_hom k).hom ≫ (relSimplexProdHomology R a F k).inv =
    homClass (relNormChains R a F) (a + k) (x ≫ relShuffle R a F k)
      (relShuffle_cycle R a F k x hx) := by
  rw [homClass_relSimplexProdHomology_inv, qisoHomologyIso_hom, qisoHomologyIso_hom,
    homClass_homologyMap_assoc, homClass_homologyMap]
  obtain ⟨w, hw⟩ := exists_upsilon_d_lift R a F k x hx
  have key := relQ_nabla_ez R a F (a + k) (x ≫ upsilonHom R F a k) w hw
  have e2 := congrArg (fun φ => (x ≫ upsilonHom R F a k) ≫ φ.f (a + k)) (totMap_π_τ₃_τ₃ R a F)
  simp only [HomologicalComplex.comp_f] at e2
  have e1 : (((x ≫ upsilonHom R F a k ≫ (totMap (cokernel.π (biBd R a F))).f (a + k)) ≫
      (totToPair R a F).τ₃.f (a + k)) ≫ (pairNormalize R a F).τ₃.f (a + k)) =
      x ≫ relShuffle R a F k - ((x ≫ upsilonHom R F a k) ≫ HmT R F (a + k) Δ[a] ≫
        (diagIsoC R F Δ[a] ≫ relQ R a F).f (a + k + 1)) ≫
          (relNormChains R a F).d (a + k + 1) (a + k) := by
    rw [eq_sub_iff_add_eq, relShuffle]
    simp only [Category.assoc, HomologicalComplex.comp_f] at e2 key ⊢
    rw [e2, key]
  rw [homClass_congr _ _ e1, homClass_sub _ _ _ _ (relShuffle_cycle R a F k x hx),
    homClass_eq_zero_of_boundary R _ _ _ _ rfl, sub_zero]
  rw [Category.assoc, HomologicalComplex.d_comp_d, comp_zero]

end ShuffleIdentification

section Swap

/-- The swap `Δ[p] × Δ[q] ⟶ Δ[q] × Δ[p]`. -/
def swapD (p q : ℕ) : Dpq.{u} p q ⟶ Dpq.{u} q p where
  app _ := ↾fun st => (st.2, st.1)
  naturality _ _ _ := rfl

variable (R : Type u) [CommRing R]

/-- The swap on chains. -/
noncomputable abbrev swapC (p q : ℕ) : MC R p q ⟶ MC R q p :=
  chainComplexMap (swapD.{u} p q) (ModuleCat.of R R)

theorem swapC_uchain (p q n : ℕ) (st : (Dpq.{u} p q) _⦋n⦌) :
    ((swapC R p q).f n).hom (uchain R st) = uchain R (Z := Dpq.{u} q p) (st.2, st.1) :=
  uchain_map R _ st

theorem swapC_coneC (p q n : ℕ) (y : (MC R p q).X n) :
    ((swapC R p q).f (n + 1)).hom (coneC R p q n y) = coneC R q p n (((swapC R p q).f n).hom y) := by
  have : ModuleCat.ofHom (coneC R p q n) ≫ (swapC R p q).f (n + 1) =
      (swapC R p q).f n ≫ ModuleCat.ofHom (coneC R q p n) := by
    apply ModuleCat.hom_ext
    refine (uchainBasis R _ n).ext fun st => ?_
    change ((swapC R p q).f (n + 1)).hom (coneC R p q n (uchainBasis R _ n st)) =
      coneC R q p n (((swapC R p q).f n).hom (uchainBasis R _ n st))
    rw [uchainBasis_apply, coneC_uchain, swapC_uchain, swapC_uchain]
    exact (coneC_uchain R (p := q) (q := p) (n := n) (st.2, st.1)).symm
  exact congrArg (fun φ => φ.hom y) this

theorem swapC_mL (p q m : ℕ) (i : Fin (p + 2)) (y : (MC R p q).X m) :
    ((swapC R (p + 1) q).f m).hom (mL R p q m i y) = mR R q p m i (((swapC R p q).f m).hom y) := by
  have : mapLC R p q i ≫ swapC R (p + 1) q = swapC R p q ≫ mapRC R q p i := by
    rw [mapLC, mapRC, ← chainComplexMap_comp', ← chainComplexMap_comp']
    rfl
  exact congrArg (fun φ => (φ.f m).hom y) this

theorem swapC_mR (p q m : ℕ) (l : Fin (q + 2)) (y : (MC R p q).X m) :
    ((swapC R p (q + 1)).f m).hom (mR R p q m l y) = mL R q p m l (((swapC R p q).f m).hom y) := by
  have : mapRC R p q l ≫ swapC R p (q + 1) = swapC R p q ≫ mapLC R q p l := by
    rw [mapLC, mapRC, ← chainComplexMap_comp', ← chainComplexMap_comp']
    rfl
  exact congrArg (fun φ => (φ.f m).hom y) this

theorem neg_one_pow_add_two_mul (e m : ℕ) : (-1 : R) ^ (e + 2 * m) = (-1 : R) ^ e := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Graded symmetry of the shuffle chain**: `swap_* θ_{p,q} = (-1)^{pq} θ_{q,p}`. -/
theorem swapC_shufGen : ∀ (n p q : ℕ) (h : p + q = n),
    ((swapC R p q).f n).hom (shufGen R n p q h) =
      ((-1 : R) ^ (p * q)) • shufGen R n q p (by omega) := by
  intro n
  induction n with
  | zero =>
    intro p q h
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    simp only [shufGen, mul_zero, pow_zero, one_smul]
    rw [swapC_uchain]
    rfl
  | succ n ih =>
    intro p q h
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · rw [shufGen_succ_zero_succ, shufGen_succ_succ_zero, swapC_coneC, swapC_mR, ih,
        map_smul, map_smul]
      simp
    · rw [shufGen_succ_succ_zero, shufGen_succ_zero_succ, swapC_coneC, swapC_mL, ih,
        map_smul, map_smul]
      simp
    · rw [shufGen_succ_succ_succ, shufGen_succ_succ_succ, map_add, map_smul, swapC_coneC,
        swapC_coneC, swapC_mL, swapC_mR, ih, ih]
      simp only [map_smul, smul_add, smul_smul, ← pow_add]
      have e1 : (-1 : R) ^ (q + 1 + p * (q + 1)) = (-1 : R) ^ ((p + 1) * (q + 1)) := by ring_nf
      have e2 : (-1 : R) ^ ((p + 1) * (q + 1) + (p + 1)) = (-1 : R) ^ ((p + 1) * q) := by
        rw [show (p + 1) * (q + 1) + (p + 1) = (p + 1) * q + 2 * (p + 1) by ring,
          neg_one_pow_add_two_mul]
      rw [e1, e2]
      exact add_comm _ _

end Swap

section DeltaFirst

variable (R : Type u) [CommRing R] (a : ℕ) {F : SSet.{u}}

/-- `ι_a × s : Δ[a] × Δ[k] ⟶ Δ[a] × F` for a `k`-simplex `s` of `F`. -/
def mapΔF {k : ℕ} (s : F _⦋k⦌) : Dpq.{u} a k ⟶ (Δ[a] : SSet.{u}) ⊗ F where
  app n := ↾fun st => (st.1, (yonedaEquiv.symm s).app n st.2)
  naturality n n' θ := by
    ext st : 3
    refine Prod.ext rfl ?_
    exact NatTrans.naturality_apply (yonedaEquiv.symm s) θ st.2

variable (F) in
/-- **The Δ-first shuffle** `z ↦ ι_a × z : C_k(F) ⟶ C_{a+k}(Δ[a] × F)`: on a simplex `s` it is the
push-forward of the shuffle chain `θ_{a,k}` of `Δ[a] × Δ[k]` along `ι_a × s`. -/
noncomputable def shufΔ (k : ℕ) :
    (F.chainComplex (ModuleCat.of R R)).X k →ₗ[R]
      (((Δ[a] : SSet.{u}) ⊗ F).chainComplex (ModuleCat.of R R)).X (a + k) :=
  (uchainBasis R F k).constr R fun s =>
    ((chainComplexMap (mapΔF a s) (ModuleCat.of R R)).f (a + k)).hom (shufGen R (a + k) a k rfl)

theorem shufΔ_uchain (k : ℕ) (s : F _⦋k⦌) :
    shufΔ R a F k (uchain R s) =
      ((chainComplexMap (mapΔF a s) (ModuleCat.of R R)).f (a + k)).hom (shufGen R (a + k) a k rfl) := by
  rw [← uchainBasis_apply, shufΔ, Module.Basis.constr_basis]

variable (F) in
/-- **The normalized relative shuffle** `C_k(F) ⟶ (N_*(Δ[a] × F)/N_*(∂Δ[a] × F))_{a+k}`:
`z ↦ [ι_a × z]`. -/
noncomputable def relShuffleΔ (k : ℕ) :
    (F.chainComplex (ModuleCat.of R R)).X k ⟶ (relNormChains R a F).X (a + k) :=
  ModuleCat.ofHom (shufΔ R a F k) ≫ (relQ R a F).f (a + k)

theorem diag_yo_eq_swap_mapΔF (k : ℕ) (s : F _⦋k⦌) :
    diagFunctor.map (yo (X := extProd F Δ[a]) (a := k) (b := a) (s, topSimplex rfl)) ≫
        (diagExtProdIso F Δ[a]).hom = swapD k a ≫ mapΔF a s := by
  ext n st
  · obtain ⟨t', t⟩ := st
    change (Δ[a] : SSet.{u}).map (stdSimplex.objEquiv t).op (topSimplex.{u} (m := a) rfl) = t
    rw [topSimplex, stdSimplex.map_objEquiv_symm]
    rw [Quiver.Hom.unop_op, Category.comp_id]
    exact stdSimplex.objEquiv.symm_apply_apply t
  · rfl

end DeltaFirst

section DeltaFirstComparison

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

theorem upsilon_uchain (k : ℕ) (s : F _⦋k⦌) :
    upsilon R F a k (uchain R s) = Pi.single (M := fun q : Anti (a + k) =>
      ((((bicomplexFunctor R).obj (extProd F Δ[a])).X q.1.1).X q.1.2 : Type u))
        ⟨(k, a), add_comm k a⟩ (buchain R (extProd F Δ[a]) (a := k) (b := a) (s, topSimplex rfl)) := by
  show Pi.single (M := fun q : Anti (a + k) =>
      ((((bicomplexFunctor R).obj (extProd F Δ[a])).X q.1.1).X q.1.2 : Type u))
      ⟨(k, a), add_comm k a⟩ (chainBox R F k (topSimplex rfl) (uchain R s)) = _
  exact congrArg _ (chainBox_uchain R F k _ s)

theorem diagIso_yo_eq (k : ℕ) (s : F _⦋k⦌) :
    (diagChains R).map (yo (X := extProd F Δ[a]) (a := k) (b := a) (s, topSimplex rfl)) ≫
        diagIsoC R F Δ[a] = swapC R k a ≫ chainComplexMap (mapΔF a s) (ModuleCat.of R R) := by
  change chainComplexMap (diagFunctor.map (yo (X := extProd F Δ[a]) (a := k) (b := a)
      (s, topSimplex rfl))) (ModuleCat.of R R) ≫
    chainComplexMap (diagExtProdIso F Δ[a]).hom (ModuleCat.of R R) =
    chainComplexMap (swapD k a) (ModuleCat.of R R) ≫ chainComplexMap (mapΔF a s) (ModuleCat.of R R)
  rw [← chainComplexMap_comp', ← chainComplexMap_comp', diag_yo_eq_swap_mapΔF]

theorem relShuffle_uchain (k : ℕ) (s : F _⦋k⦌) :
    (relShuffle R a F k).hom (uchain R s) = ((-1 : R) ^ (k * a)) •
      ((relQ R a F).f (a + k)).hom (((chainComplexMap (mapΔF a s) (ModuleCat.of R R)).f
        (a + k)).hom (shufGen R (a + k) a k rfl)) := by
  change ((relQ R a F).f (a + k)).hom (((diagIsoC R F Δ[a]).f (a + k)).hom
    (nablaX R (a + k) _ (upsilon R F a k (uchain R s)))) = _
  rw [upsilon_uchain]
  erw [nablaX_single]
  have e : ((diagIsoC R F Δ[a]).f (a + k)).hom ((((diagChains R).map
      (yo (X := extProd F Δ[a]) (a := k) (b := a) (s, topSimplex rfl))).f (a + k)).hom
        (shufGen R (a + k) k a (add_comm k a))) =
      ((chainComplexMap (mapΔF a s) (ModuleCat.of R R)).f (a + k)).hom
        (((swapC R k a).f (a + k)).hom (shufGen R (a + k) k a (add_comm k a))) :=
    congrArg (fun φ => (φ.f (a + k)).hom (shufGen R (a + k) k a (add_comm k a)))
      (diagIso_yo_eq R a F k s)
  erw [e]
  rw [swapC_shufGen, map_smul, map_smul]

/-- The `F`-first and `Δ`-first relative shuffles differ by the Koszul sign `(-1)^{ak}`. -/
theorem relShuffle_eq_smul_relShuffleΔ (k : ℕ) :
    relShuffle R a F k = ((-1 : ℤ) ^ (a * k)) • relShuffleΔ R a F k := by
  apply ModuleCat.hom_ext
  refine (uchainBasis R F k).ext fun s => ?_
  rw [uchainBasis_apply, relShuffle_uchain, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  change _ = ((-1 : ℤ) ^ (a * k)) • ((relQ R a F).f (a + k)).hom (shufΔ R a F k (uchain R s))
  rw [shufΔ_uchain, mul_comm k a, ← Int.cast_smul_eq_zsmul R]
  simp

end DeltaFirstComparison

section DeltaFirstHomology

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

theorem relShuffleΔ_eq_smul_relShuffle (k : ℕ) :
    relShuffleΔ R a F k = ((-1 : ℤ) ^ (a * k)) • relShuffle R a F k := by
  rw [relShuffle_eq_smul_relShuffleΔ, smul_smul, neg_one_pow_mul_self', one_smul]

theorem relShuffleΔ_cycle (k : ℕ)
    (x : ModuleCat.of R R ⟶ (F.chainComplex (ModuleCat.of R R)).X k)
    (hx : x ≫ (F.chainComplex (ModuleCat.of R R)).d k (k - 1) = 0) :
    (x ≫ relShuffleΔ R a F k) ≫ (relNormChains R a F).d (a + k) (a + k - 1) = 0 := by
  rw [relShuffleΔ_eq_smul_relShuffle, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    relShuffle_cycle R a F k x hx, smul_zero]

/-- **The shuffle identification**. For a
cycle `z` of `C_k(F)`, the inverse of `relSimplexProdShuffleHomology` sends `[z]` to the class of
the relative shuffle `ι_a × z` (`relShuffleΔ`). -/
theorem homClass_relSimplexProdShuffleHomology_inv (k : ℕ)
    (x : ModuleCat.of R R ⟶ (F.chainComplex (ModuleCat.of R R)).X k)
    (hx : x ≫ (F.chainComplex (ModuleCat.of R R)).d k (k - 1) = 0) :
    homClass _ k x hx ≫ (qisoHomologyIso _ (F.homotopyEquivNormalizedChainComplex
      (ModuleCat.of R R)).quasiIso_hom k).hom ≫ (relSimplexProdShuffleHomology R a F k).inv =
    homClass (relNormChains R a F) (a + k) (x ≫ relShuffleΔ R a F k)
      (relShuffleΔ_cycle R a F k x hx) := by
  change homClass _ k x hx ≫ (qisoHomologyIso _ (F.homotopyEquivNormalizedChainComplex
    (ModuleCat.of R R)).quasiIso_hom k).hom ≫
      (((-1 : ℤ) ^ (a * k)) • (relSimplexProdHomology R a F k).inv) = _
  rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    homClass_relSimplexProdHomology_inv_eq_relShuffle]
  have e : x ≫ relShuffleΔ R a F k = ((-1 : ℤ) ^ (a * k)) • (x ≫ relShuffle R a F k) := by
    rw [relShuffleΔ_eq_smul_relShuffle, Preadditive.comp_zsmul]
  rw [homClass_congr _ _ e, homClass_smul]

end DeltaFirstHomology

section DeltaFirstChainMap

variable (R : Type u) [CommRing R] (a : ℕ) {F : SSet.{u}}

theorem mapΔF_mR {k : ℕ} (s : F _⦋k + 1⦌) (l : Fin (k + 2)) :
    diagFunctor.map (biMap.{u} (𝟙 ⦋a⦌) (SimplexCategory.δ l)) ≫ mapΔF a s =
      mapΔF a (F.δ l s) := by
  ext n st
  · obtain ⟨t, t'⟩ := st
    change (stdSimplex.map (𝟙 ⦋a⦌)).app n t = t
    rw [CategoryTheory.Functor.map_id]
    rfl
  · obtain ⟨t, t'⟩ := st
    change F.map (stdSimplex.objEquiv t' ≫ SimplexCategory.δ l).op s =
      F.map (stdSimplex.objEquiv t').op (F.map (SimplexCategory.δ l).op s)
    rw [op_comp, F.map_comp]
    rfl

end DeltaFirstChainMap

section NormalizedShuffle

/-- `Δ[p] × Δ[q]` as the diagonal of `Δ[p] ⊠ Δ[q]` is the monoidal product `Δ[p] ⊗ Δ[q]`. -/
def dpqIso (p q : ℕ) : Dpq.{u} p q ≅ (Δ[p] : SSet.{u}) ⊗ Δ[q] where
  hom := { app _ := ↾fun st => st }
  inv := { app _ := ↾fun st => st }

theorem Dpq_mem_degenerate {p q n : ℕ} (h : p + q < n) (x : (Dpq.{u} p q) _⦋n⦌) :
    x ∈ (Dpq.{u} p q).degenerate n := by
  have : ((Δ[p] : SSet.{u}) ⊗ Δ[q]).HasDimensionLT (p + q + 1) :=
    hasDimensionLT_prod _ _ (p + 1) (q + 1) (p + q + 1)
  rw [← degenerate_iff_of_isIso (dpqIso p q).hom,
    degenerate_eq_univ_of_hasDimensionLT _ (p + q + 1) n (by omega)]
  trivial

variable (R : Type u) [CommRing R]

theorem toNormalized_map_uchain_degenerate {X Z : SSet.{u}} (g : X ⟶ Z) {n : ℕ} (x : X _⦋n⦌)
    (hx : x ∈ X.degenerate n) :
    ((Z.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom
      (((chainComplexMap g (ModuleCat.of R R)).f n).hom (uchain R x)) = 0 := by
  rw [uchain_map, toNormalized_uchain]
  exact chain_eq_zero_of_degenerate R _ (degenerate_app_apply hx g)

theorem toNormalized_map_Dpq_eq_zero {p q n : ℕ} (h : p + q < n) {Z : SSet.{u}}
    (g : Dpq.{u} p q ⟶ Z) (y : (MC R p q).X n) :
    ((Z.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom
      (((chainComplexMap g (ModuleCat.of R R)).f n).hom y) = 0 := by
  have : (chainComplexMap g (ModuleCat.of R R)).f n ≫
      (Z.toNormalizedChainComplex (ModuleCat.of R R)).f n = 0 := by
    apply ModuleCat.hom_ext
    refine (uchainBasis R _ n).ext fun x => ?_
    rw [uchainBasis_apply]
    exact toNormalized_map_uchain_degenerate R g x (Dpq_mem_degenerate h x)
  exact congrArg (fun φ => φ.hom y) this

theorem mapΔF_σ (a : ℕ) {F : SSet.{u}} {k : ℕ} (s : F _⦋k⦌) (i : Fin (k + 1)) :
    diagFunctor.map (biMap.{u} (𝟙 ⦋a⦌) (SimplexCategory.σ i)) ≫ mapΔF a s =
      mapΔF a (F.σ i s) := by
  ext n st
  · obtain ⟨t, t'⟩ := st
    change (stdSimplex.map (𝟙 ⦋a⦌)).app n t = t
    rw [CategoryTheory.Functor.map_id]
    rfl
  · obtain ⟨t, t'⟩ := st
    change F.map (stdSimplex.objEquiv t' ≫ SimplexCategory.σ i).op s =
      F.map (stdSimplex.objEquiv t').op (F.map (SimplexCategory.σ i).op s)
    rw [op_comp, F.map_comp]
    rfl

/-- The Δ-first shuffle of a degenerate simplex is degenerate. -/
theorem toNormalized_shufΔ_degenerate (a : ℕ) {F : SSet.{u}} {k : ℕ} (s : F _⦋k⦌)
    (hs : s ∈ F.degenerate k) :
    ((((Δ[a] : SSet.{u}) ⊗ F).toNormalizedChainComplex (ModuleCat.of R R)).f (a + k)).hom
      (shufΔ R a F k (uchain R s)) = 0 := by
  cases k with
  | zero => simp [degenerate_zero] at hs
  | succ k =>
    rw [degenerate_eq_iUnion_range_σ] at hs
    simp only [Set.mem_iUnion, Set.mem_range] at hs
    obtain ⟨i, s', rfl⟩ := hs
    rw [shufΔ_uchain, ← mapΔF_σ, chainComplexMap_comp']
    exact toNormalized_map_Dpq_eq_zero R (by omega) (mapΔF a s') _

end NormalizedShuffle

section NormalizedShuffleMap

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

/-- **The normalized shuffle** `N_k(F) ⟶ N_{a+k}(Δ[a] × F)`, `z ↦ ι_a × z` (well defined since the
shuffle of a degenerate simplex is degenerate, `toNormalized_shufΔ_degenerate`). -/
noncomputable def shufN (k : ℕ) :
    (F.normalizedChainComplex (ModuleCat.of R R)).X k →ₗ[R]
      (((Δ[a] : SSet.{u}) ⊗ F).normalizedChainComplex (ModuleCat.of R R)).X (a + k) :=
  (chainBasis R F k).constr R fun x =>
    ((((Δ[a] : SSet.{u}) ⊗ F).toNormalizedChainComplex (ModuleCat.of R R)).f (a + k)).hom
      (shufΔ R a F k (uchain R x.1))

theorem shufN_toNormalized (k : ℕ) (z : (F.chainComplex (ModuleCat.of R R)).X k) :
    shufN R a F k (((F.toNormalizedChainComplex (ModuleCat.of R R)).f k).hom z) =
      ((((Δ[a] : SSet.{u}) ⊗ F).toNormalizedChainComplex (ModuleCat.of R R)).f (a + k)).hom
        (shufΔ R a F k z) := by
  have : shufN R a F k ∘ₗ ((F.toNormalizedChainComplex (ModuleCat.of R R)).f k).hom =
      ((((Δ[a] : SSet.{u}) ⊗ F).toNormalizedChainComplex (ModuleCat.of R R)).f (a + k)).hom ∘ₗ
        shufΔ R a F k := by
    refine (uchainBasis R F k).ext fun s => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, uchainBasis_apply, toNormalized_uchain]
    by_cases hs : s ∈ F.nonDegenerate k
    · rw [← chainBasis_apply R F k ⟨s, hs⟩]
      exact Module.Basis.constr_basis _ _ _ _
    · rw [chain_eq_zero_of_degenerate R s (by rwa [mem_degenerate_iff_notMem_nonDegenerate]),
        map_zero, toNormalized_shufΔ_degenerate R a s
          (by rwa [mem_degenerate_iff_notMem_nonDegenerate])]
  exact LinearMap.congr_fun this z

/-- The normalized relative shuffle `N_k(F) ⟶ (N_*(Δ[a] × F)/N_*(∂Δ[a] × F))_{a+k}`. -/
noncomputable def relShuffleN (k : ℕ) :
    (F.normalizedChainComplex (ModuleCat.of R R)).X k ⟶ (relNormChains R a F).X (a + k) :=
  ModuleCat.ofHom (shufN R a F k) ≫
    (cokernel.π (normalizedChainComplexMap (prodBd a F) (ModuleCat.of R R))).f (a + k)

theorem toNormalized_relShuffleN (k : ℕ) :
    (F.toNormalizedChainComplex (ModuleCat.of R R)).f k ≫ relShuffleN R a F k =
      relShuffleΔ R a F k := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  change relπ R a F (a + k) (shufN R a F k (((F.toNormalizedChainComplex
    (ModuleCat.of R R)).f k).hom z)) = ((relQ R a F).f (a + k)).hom (shufΔ R a F k z)
  rw [shufN_toNormalized]
  rfl

instance epi_toNormalizedChainComplex_f (Z : SSet.{u}) (k : ℕ) :
    Epi ((Z.toNormalizedChainComplex (ModuleCat.of R R)).f k) := by
  rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top, eq_top_iff,
    ← (chainBasis R Z k).span_eq, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact ⟨uchain R x.1, by rw [toNormalized_uchain, chainBasis_apply]⟩

/-- The shuffle identification for normalized cycles `[z]` (every class of `H_k(N_*(F))` is of this
form): the inverse of `relSimplexProdShuffleHomology` is induced by the normalized shuffle. -/
theorem homClass_normalized_relSimplexProdShuffleHomology_inv (k : ℕ)
    (x : ModuleCat.of R R ⟶ (F.chainComplex (ModuleCat.of R R)).X k)
    (hx : x ≫ (F.chainComplex (ModuleCat.of R R)).d k (k - 1) = 0) :
    homClass (F.normalizedChainComplex (ModuleCat.of R R)) k
        (x ≫ (F.toNormalizedChainComplex (ModuleCat.of R R)).f k)
        (by rw [Category.assoc, (F.toNormalizedChainComplex (ModuleCat.of R R)).comm,
          reassoc_of% hx, zero_comp]) ≫
      (relSimplexProdShuffleHomology R a F k).inv =
    homClass (relNormChains R a F) (a + k)
      (x ≫ (F.toNormalizedChainComplex (ModuleCat.of R R)).f k ≫ relShuffleN R a F k)
      (by rw [toNormalized_relShuffleN]; exact relShuffleΔ_cycle R a F k x hx) := by
  rw [← homClass_homologyMap_assoc _ _ _ hx]
  have e := homClass_relSimplexProdShuffleHomology_inv R a F k x hx
  rw [qisoHomologyIso_hom, homotopyEquivNormalizedChainComplex_hom] at e
  rw [e]
  exact homClass_congr _ _ (by rw [toNormalized_relShuffleN]) _

end NormalizedShuffleMap

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration
