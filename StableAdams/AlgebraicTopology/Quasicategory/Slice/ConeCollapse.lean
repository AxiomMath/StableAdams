module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.ProductCone
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The suffix-to-product cone collapse

For a quasicategory `X`, `K ⊆ Δ[m]` and `d : K → X`, the comparison
`δ_d : X_{/d} → X^{Δ[0] ⋆ K} ×_{X^K} {d}` is induced in degree `q` by the vertex map
`(Δ[0] ⋆ K) × Δ[q] → Δ[q] ⋆ K`, `(*, i) ↦ i`, `(k, i) ↦ k`. It is natural in `q`, is the identity on
cone vertices, commutes with suffix restriction, postcomposition and the apex projections. Both
sides are quasicategories: the suffix slice by the finite-suffix theorem, the product cone because
restriction `X^{A'} → X^A` along a monomorphism is an inner fibration (its horn problems are
pushout products of the monomorphism with inner horns, inner anodyne) and the cone is its strict
fiber.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace ConeCollapse

universe u

open SSet OrdJoin FunComplex ProductCone

/-! ### Restriction of function complexes along a monomorphism is inner -/

section Restr

variable {X : SSet.{u}} {A A' : SSet.{u}} (i : A ⟶ A')

/-- Evaluation of `f : A × Δ[U] → X` at `(y, id)`. -/
def ev {U : SimplexCategoryᵒᵖ} (f : (mapObj A X).obj U) (y : A.obj U) : X.obj U :=
  f.app U ((y, idS U) : (A ⊗ stdSimplex.obj U.unop : SSet.{u}).obj U)

lemma ev_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (f : (mapObj A X).obj U) (y : A.obj U) :
    ev ((mapObj A X).map θ f) (A.map θ y) = X.map θ (ev f y) := by
  change f.app V ((A ◁ stdSimplex.map θ.unop).app V ((A.map θ y, idS V) : (A ⊗ stdSimplex.obj V.unop : SSet.{u}).obj V)) = _
  have : (A ◁ stdSimplex.map θ.unop).app V ((A.map θ y, idS V) : (A ⊗ stdSimplex.obj V.unop : SSet.{u}).obj V) =
      (A ⊗ stdSimplex.obj U.unop).map θ ((y, idS U) : (A ⊗ stdSimplex.obj U.unop : SSet.{u}).obj U) :=
    Prod.ext rfl (map_idS θ)
  rw [this]
  exact NatTrans.naturality_apply f θ _

lemma ev_restr {U : SimplexCategoryᵒᵖ} (f : (mapObj A' X).obj U) (y : A.obj U) :
    ev ((restr i).app U f) y = ev f (i.app U y) := rfl

lemma ev_map_objEquiv {U V : SimplexCategoryᵒᵖ} (f : (mapObj A X).obj U) (y : A.obj V)
    (t : (stdSimplex.obj U.unop : SSet.{u}).obj V) :
    f.app V ((y, t) : (A ⊗ stdSimplex.obj U.unop : SSet.{u}).obj V) =
      ev ((mapObj A X).map (stdSimplex.objEquiv t).op f) y := by
  change _ = f.app V ((A ◁ stdSimplex.map (stdSimplex.objEquiv t)).app V ((y, idS V) : (A ⊗ stdSimplex.obj V.unop : SSet.{u}).obj V))
  congr 1
  exact Prod.ext rfl (map_objEquiv_idS t).symm

variable [Mono i]

lemma app_injective (U : SimplexCategoryᵒᵖ) : Function.Injective (i.app U) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance U)

variable {n : ℕ} {k : Fin (n + 1)} (a : (Λ[n, k] : SSet.{u}) ⟶ mapObj A' X) (b : (Δ[n] : SSet.{u}) ⟶ mapObj A X)

open scoped Classical in
/-- The adjoint of a horn problem for `restr i`, on `(A × Δ[n]) ∪ (A' × Λ^k[n])`. -/
noncomputable def adjVal {U : SimplexCategoryᵒᵖ} (y : A'.obj U) (t : (Δ[n] : SSet.{u}).obj U)
    (h : t ∈ (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj U ∨ y ∈ (Subcomplex.range i).obj U) : X.obj U :=
  if ht : t ∈ (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj U then ev (a.app U ⟨t, ht⟩) y
  else ev (b.app U t) (h.resolve_left ht).choose

variable (w : a ≫ restr i = (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ b)
include w

lemma adjVal_range {U : SimplexCategoryᵒᵖ} (y : A.obj U) (t : (Δ[n] : SSet.{u}).obj U) (h) :
    adjVal i a b (i.app U y) t h = ev (b.app U t) y := by
  unfold adjVal
  split_ifs with ht
  · rw [← ev_restr i]
    exact congrArg (fun F => ev (F.app U ⟨t, ht⟩) y) w
  · rw [app_injective i U (h.resolve_left ht).choose_spec]

lemma adjVal_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (y : A'.obj U) (t : (Δ[n] : SSet.{u}).obj U)
    (h : t ∈ (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj U ∨ y ∈ (Subcomplex.range i).obj U) (h') :
    adjVal i a b (A'.map θ y) ((Δ[n] : SSet.{u}).map θ t) h' = X.map θ (adjVal i a b y t h) := by
  by_cases ht : t ∈ (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj U
  · have ht' : (Δ[n] : SSet.{u}).map θ t ∈ (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj V :=
      (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).map θ ht
    unfold adjVal
    rw [dite_eq_left ht, dite_eq_left ht']
    have : a.app V ⟨_, ht'⟩ = (mapObj A' X).map θ (a.app U ⟨t, ht⟩) := NatTrans.naturality_apply a θ ⟨t, ht⟩
    rw [this, ev_map]
  · obtain ⟨y', rfl⟩ := h.resolve_left ht
    have e : A'.map θ (i.app U y') = i.app V (A.map θ y') := (NatTrans.naturality_apply i θ y').symm
    have key : ∀ (y'' : A'.obj V) (hy : y'' = i.app V (A.map θ y')) (h'' : (Δ[n] : SSet.{u}).map θ t ∈
        (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj V ∨ y'' ∈ (Subcomplex.range i).obj V),
        adjVal i a b y'' ((Δ[n] : SSet.{u}).map θ t) h'' = ev (b.app V ((Δ[n] : SSet.{u}).map θ t)) (A.map θ y') := by
      rintro _ rfl h''
      exact adjVal_range i a b w _ _ _
    rw [key _ e h', adjVal_range i a b w]
    have : b.app V ((Δ[n] : SSet.{u}).map θ t) = (mapObj A X).map θ (b.app U t) := NatTrans.naturality_apply b θ t
    rw [this, ev_map]

omit w in
/-- The adjoint map on the pushout-product union. -/
noncomputable def adj (w : a ≫ restr i = (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ b) :
    ((Subcomplex.range i).unionProd (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X where
  app U := ↾fun z => adjVal i a b z.1.1 z.1.2 (((Subcomplex.mem_unionProd_iff _ _ z.1).1 z.2))
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z =>
    adjVal_map i a b w θ z.1.1 z.1.2 ((Subcomplex.mem_unionProd_iff _ _ z.1).1 z.2)
      ((Subcomplex.mem_unionProd_iff _ _ _).1 (((Subcomplex.range i).unionProd _).map θ z.2))

omit w in
/-- **Restriction `X^{A'} → X^A` along a monomorphism is an inner fibration** when `X` is a
quasicategory. -/
theorem restr_innerFibration [Quasicategory X] : InnerFibration (restr (X := X) i) := by
  have hτ : innerFibrations (terminal.from X) := mem_innerFibrations _
  constructor
  intro S₁ S₂ j hj
  obtain ⟨k, h0, hn⟩ := hj
  constructor
  intro a b sq
  have hAn : innerAnodyneExtensions ((Subcomplex.range i).unionProd (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex)).ι :=
    innerAnodyneExtensions_unionProd_ι _ _ (innerAnodyneExtensions.horn_ι h0 hn)
  have : HasLiftingProperty ((Subcomplex.range i).unionProd (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex)).ι
      (terminal.from _) := hAn _ hτ
  let sq' : CommSq (adj i a b sq.w) ((Subcomplex.range i).unionProd _).ι (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let F := sq'.lift
  have hF : ((Subcomplex.range i).unionProd _).ι ≫ F = adj i a b sq.w := sq'.fac_left
  have hFv : ∀ {U : SimplexCategoryᵒᵖ} (y : A'.obj U) (t : (Δ[_] : SSet.{u}).obj U)
      (h : ((y, t) : (A' ⊗ Δ[_] : SSet.{u}).obj U) ∈ ((Subcomplex.range i).unionProd (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex)).obj U),
      F.app U (y, t) = adjVal i a b y t ((Subcomplex.mem_unionProd_iff _ _ _).1 h) :=
    fun y t h => congrArg (fun G => G.app _ ⟨(y, t), h⟩) hF
  let l : (Δ[_] : SSet.{u}) ⟶ mapObj A' _ := SSet.yonedaEquiv.symm F
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (A' ◁ stdSimplex.map (stdSimplex.objEquiv x.1)) ≫ F = a.app U x
    ext V ⟨y, t⟩
    have hmem : (Δ[_] : SSet.{u}).map (stdSimplex.objEquiv t).op x.1 ∈
        (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).obj V :=
      (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).map _ x.2
    change F.app V (y, (stdSimplex.map (stdSimplex.objEquiv x.1)).app V t) = (a.app U x).app V (y, t)
    have ht : (stdSimplex.map (stdSimplex.objEquiv x.1)).app V t =
        (Δ[_] : SSet.{u}).map (stdSimplex.objEquiv t).op x.1 := rfl
    rw [ht, hFv _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hmem)), ev_map_objEquiv]
    unfold adjVal
    rw [dite_eq_left hmem]
    exact congrArg (fun f => ev f y) (NatTrans.naturality_apply a (stdSimplex.objEquiv t).op x)
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
    change (i ▷ _) ≫ (A' ◁ stdSimplex.map (stdSimplex.objEquiv s)) ≫ F = b.app U s
    ext V ⟨y, t⟩
    change F.app V (i.app V y, (Δ[_] : SSet.{u}).map (stdSimplex.objEquiv t).op s) = (b.app U s).app V (y, t)
    rw [hFv _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨y, rfl⟩)), adjVal_range i a b sq.w,
      ev_map_objEquiv]
    exact congrArg (fun f => ev f y) (NatTrans.naturality_apply b (stdSimplex.objEquiv t).op s)

end Restr

/-! ### The collapse map `(Δ[0] ⋆ K) × Δ[q] → Δ[q] ⋆ K` -/

section Collapse

variable {m : ℕ}

/-- The vertex map `(*, i) ↦ i`, `(k, i) ↦ k`. -/
def muFun (q : ℕ) (yv : Fin (0 + 1 + m + 1)) (tv : Fin (q + 1)) : Fin (q + 1 + m + 1) :=
  if yv.val = 0 then ⟨tv.val, by omega⟩ else ⟨yv.val + q, by omega⟩

lemma muFun_mono (q : ℕ) {yv yv' : Fin (0 + 1 + m + 1)} {tv tv' : Fin (q + 1)} (hy : yv ≤ yv') (ht : tv ≤ tv') :
    muFun q yv tv ≤ muFun q yv' tv' := by
  rw [Fin.le_def] at hy ht ⊢
  unfold muFun
  split_ifs with h1 h2 h2 <;> simp only <;> omega

variable (K : (Δ[m] : SSet.{u}).Subcomplex)

lemma muFun_sufSet (q : ℕ) {U : SimplexCategoryᵒᵖ} (y : (Δ[0 + 1 + m] : SSet.{u}).obj U)
    (t : (Δ[q] : SSet.{u}).obj U) (j : Fin (m + 1))
    (h : ∃ v, muFun q ((stdSimplex.objEquiv y).toOrderHom v) ((stdSimplex.objEquiv t).toOrderHom v) = suf q j) :
    j ∈ sufSet (stdSimplex.objEquiv y) := by
  obtain ⟨v, hv⟩ := h
  refine (mem_sufSet _ _).2 ⟨v, ?_⟩
  have := congrArg Fin.val hv
  unfold muFun at this
  split_ifs at this with h0
  · have := ((stdSimplex.objEquiv t).toOrderHom v).2
    simp [suf] at *; omega
  · apply Fin.ext
    simp [suf] at *; omega

/-- The simplex of `Δ[q] ⋆ K` collapsing a simplex `(y, t)` of `L × Δ[q]`. -/
def muSimplex (q : ℕ) {U : SimplexCategoryᵒᵖ} (y : (L K).obj U) (t : (Δ[q] : SSet.{u}).obj U) :
    (J q K).obj U :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun v => muFun q ((stdSimplex.objEquiv y.1).toOrderHom v) ((stdSimplex.objEquiv t).toOrderHom v),
        fun v v' h => muFun_mono q ((stdSimplex.objEquiv y.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv t).toOrderHom.monotone h)⟩),
    ⟨le_top, le_trans ((stdSimplex.face_le_face_iff _ _).2 fun j hj =>
      muFun_sufSet q y.1 t j ((mem_sufSet _ _).1 hj)) y.2.2⟩⟩

/-- **The collapse map** `μ_q : (Δ[0] ⋆ K) × Δ[q] → Δ[q] ⋆ K`. -/
def mu (q : ℕ) : L K ⊗ Δ[q] ⟶ J q K where
  app U := ↾fun z => muSimplex K q z.1 z.2
  naturality _ _ _ := rfl

lemma mu_val (q : ℕ) {U : SimplexCategoryᵒᵖ} (y : (L K).obj U) (t : (Δ[q] : SSet.{u}).obj U)
    (v : Fin (U.unop.len + 1)) :
    (stdSimplex.objEquiv ((mu K q).app U (y, t)).1).toOrderHom v =
      muFun q ((stdSimplex.objEquiv y.1).toOrderHom v) ((stdSimplex.objEquiv t).toOrderHom v) := rfl

lemma ext_J {q : ℕ} {U : SimplexCategoryᵒᵖ} {x y : (J q K).obj U}
    (h : ∀ v, (stdSimplex.objEquiv x.1).toOrderHom v = (stdSimplex.objEquiv y.1).toOrderHom v) : x = y :=
  Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))))

lemma muFun_suf (q : ℕ) (j : Fin (m + 1)) (tv : Fin (q + 1)) : muFun q (suf 0 j) tv = suf q j := by
  apply Fin.ext
  unfold muFun
  rw [ite_eq_right (by simp [suf])]
  simp [suf] <;> omega

lemma muFun_joinFun {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (yv : Fin (0 + 1 + m + 1)) (tv : Fin (p + 1)) :
    muFun q yv (θ.toOrderHom tv) = joinFun m θ.toOrderHom (muFun p yv tv) := by
  apply Fin.ext
  unfold muFun joinFun
  by_cases h : yv.val = 0
  · rw [ite_eq_left h, ite_eq_left h, dite_eq_left (show (⟨tv.val, _⟩ : Fin (p + 1 + m + 1)).val < p + 1 from tv.2)]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, dite_eq_right (show ¬ (⟨yv.val + p, _⟩ : Fin (p + 1 + m + 1)).val < p + 1 by
      simp only; omega)]
    simp [suf]; omega

/-- On `K × Δ[q]` the collapse is the projection to `K`. -/
lemma incK_mu (q : ℕ) : (incK K ▷ Δ[q]) ≫ mu K q = fst _ _ ≫ sufIncl ⊤ K := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun ⟨y', t⟩ => ?_)
  refine ext_J K fun v => ?_
  exact muFun_suf q _ _

/-- **The collapse commutes with ordinal maps.** -/
lemma mu_natural {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) : (L K ◁ stdSimplex.map θ) ≫ mu K q = mu K p ≫ jMap K θ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => ?_)
  refine ext_J K fun v => ?_
  exact muFun_joinFun θ _ _

/-- **The collapse commutes with suffix restriction.** -/
lemma mu_restrict {K' : (Δ[m] : SSet.{u}).Subcomplex} (h : K' ≤ K) (q : ℕ) :
    (Subcomplex.homOfLE (join_mono le_rfl h) ▷ Δ[q]) ≫ mu K q = mu K' q ≫ Subcomplex.homOfLE (join_mono le_rfl h) :=
  rfl

end Collapse

/-! ### The comparison `δ_d : X_{/d} → Y_d` -/

section Delta

variable {m : ℕ} (X : SSet.{u}) (K : (Δ[m] : SSet.{u}).Subcomplex) (d : (K : SSet.{u}) ⟶ X)

instance : Mono (incK K) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun U => (mono_iff_injective _).2 (incK_app_injective U)

/-- **The product cone is a quasicategory**, as the strict fiber at `d` of the inner fibration
`X^{Δ[0] ⋆ K} → X^K`. -/
theorem cone_quasicategory' [Quasicategory X] : Quasicategory (cone X K d) := by
  have hr : innerFibrations (restr (X := X) (incK K)) := (restr_innerFibration (incK K)).mem
  have ht : innerFibrations (toPt (cone X K d)) :=
    innerFibrations.of_isPullback (cone_isPullback X K d) hr
  rw [quasicategory_iff_innerFibration]
  constructor
  have : terminal.from (cone X K d) = toPt _ ≫ terminal.from _ := terminal.hom_ext _ _
  rw [this]
  exact innerFibrations.comp_mem _ _ ht (innerFibrations.of_isIso _)

/-- **Both sides of `δ_d` are quasicategories.** -/
theorem quasicategories [Quasicategory X] : Quasicategory (slice K d) ∧ Quasicategory (cone X K d) :=
  ⟨slice_quasicategory X K d, cone_quasicategory' X K d⟩

end Delta

end ConeCollapse

end StableAdams.SectionedFibrationClassification
