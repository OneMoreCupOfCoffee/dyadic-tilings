import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace Projection
open Finset
open scoped BigOperators
noncomputable section

variable {A P : Type}

def Covers (hits : A → P → Prop) (S : P → Prop) (T : Finset A) : Prop :=
  (∀ a ∈ T, ∀ p, hits a p → S p) ∧
  (∀ p, S p → ∃! a, a ∈ T ∧ hits a p)

def coin (k : ℕ) : ℚ := (1/2:ℚ)^k

lemma coin_pos (k : ℕ) : 0 < coin k := by unfold coin; positivity

lemma coin_sum (n : ℕ) : (∑ j : Fin (n+1), coin (j.val+1)) ≤ 1 := by
  induction n with
  | zero => rw [Fin.sum_univ_one]; change coin 1 ≤ 1; rw [coin,pow_one]; linarith
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have e : (∑ i : Fin (n+1), coin (i.succ.val + 1)) =
        (∑ i : Fin (n+1), coin (i.val+1)) * (1/2:ℚ) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => pow_succ (1/2:ℚ) (i.val+1)
    rw [e, show coin ((0:Fin (n+2)).val+1) = 1/2 by simp [coin]]
    linarith

theorem labels {J : Type} [Fintype J] {n : ℕ} (L : A → J → Fin (n+1))
    (U : Finset A) (inj : Set.InjOn L ↑U) :
    (∑ a ∈ U, coin (∑ j, ((L a j).val + 1))) ≤ 1 := by
  classical
  let f (v : J → Fin (n+1)) := ∏ j, coin ((v j).val+1)
  calc
    _ = ∑ v ∈ U.image L, f v := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro i _
      unfold f coin
      rw [prod_pow_eq_pow_sum]
    _ ≤ ∑ v, f v := sum_le_univ_sum_of_nonneg fun _ =>
      prod_nonneg fun _ _ => (coin_pos _).le
    _ = ∏ _j : J, ∑ z : Fin (n+1), coin (z.val+1) :=
      (Fintype.prod_sum (fun (_ : J) (z : Fin (n+1)) => coin (z.val+1))).symm
    _ ≤ 1 := by
      rw [prod_const]
      exact pow_le_one₀ (sum_nonneg fun _ _ => (coin_pos _).le) (coin_sum n)

theorem kraft [Fintype P] (hits : A → P → Prop) (B : A → Prop)
    (live : ∀ a, B a → ∃ x, hits a x) (rank : P → ℕ) (cost : A → ℕ)
    (localBound : ∀ p (U : Finset A),
      (∀ a ∈ U, B a ∧ hits a p ∧ ∀ x, hits a x → rank p ≤ rank x) →
      (∑ a ∈ U, coin (cost a)) ≤ 1)
    (m : ℕ) (S : P → Prop) (F : Finset (Finset A))
    (ok : ∀ T ∈ F, T.card = m ∧ Covers hits S T ∧ ∀ a ∈ T, B a) :
    (∑ T ∈ F, coin (∑ a ∈ T, cost a)) ≤ 1 := by
  classical
  induction m generalizing S F with
  | zero =>
    have sub : F ⊆ {∅} := fun T ht => mem_singleton.mpr (card_eq_zero.mp (ok T ht).1)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (coin_pos _).le)).trans ?_
    simp [coin]
  | succ m ih =>
    by_cases empty : F = ∅
    · simp [empty]
    obtain ⟨T₀,t₀⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨a₀,ha⟩ := card_pos.mp (show 0 < T₀.card by rw [(ok T₀ t₀).1]; omega)
    obtain ⟨x,hx⟩ := live a₀ ((ok T₀ t₀).2.2 _ ha)
    have there : (univ.filter S).Nonempty :=
      ⟨x,mem_filter.mpr ⟨mem_univ _,(ok T₀ t₀).2.1.1 _ ha _ hx⟩⟩
    obtain ⟨p,hp,best⟩ := exists_min_image _ rank there
    have pick (T : Finset A) (h : T ∈ F) :=
      ((ok T h).2.1.2 p (mem_filter.mp hp).2).exists
    let g (T : Finset A) := if h : T ∈ F then (pick T h).choose else a₀
    have spec (T : Finset A) (h : T ∈ F) : g T ∈ T ∧ hits (g T) p := by
      simp only [g,h,↓reduceDIte]
      exact (pick T h).choose_spec
    have loc := localBound p (F.image g) (by
      intro a h
      obtain ⟨T,t,rfl⟩ := mem_image.mp h
      exact ⟨(ok T t).2.2 _ (spec T t).1,(spec T t).2,fun y hy =>
        best y (mem_filter.mpr ⟨mem_univ _, (ok T t).2.1.1 _ (spec T t).1 _ hy⟩)⟩)
    rw [← sum_fiberwise_of_maps_to (g := g) (t := F.image g) (fun _ h => mem_image_of_mem g h)]
    refine le_trans (sum_le_sum ?_) loc
    intro a _
    let D := F.filter fun T => g T = a
    have mem (T : Finset A) (h : T ∈ D) : T ∈ F ∧ a ∈ T := by
      obtain ⟨t,e⟩ := mem_filter.mp h
      exact ⟨t,e ▸ (spec T t).1⟩
    let rest (T : Finset A) := T.erase a
    have ins (T : Finset A) (h : T ∈ D) : insert a (rest T) = T :=
      insert_erase (mem T h).2
    have inj : Set.InjOn rest ↑D := by
      intro T h V k e
      exact (ins T h).symm.trans ((congrArg (insert a) e).trans (ins V k))
    have tail := ih (fun x => S x ∧ ¬hits a x) (D.image rest) (by
      intro U u
      obtain ⟨T,h,rfl⟩ := mem_image.mp u
      obtain ⟨t,ha'⟩ := mem T h
      obtain ⟨sz,⟨sub,uniq⟩,good⟩ := ok T t
      refine ⟨by simp [rest,card_erase_of_mem ha',sz], ⟨?_,?_⟩,
        fun b hb => good b (mem_erase.mp hb).2⟩
      · intro b hb y hy
        obtain ⟨ne,mb⟩ := mem_erase.mp hb
        have sy := sub _ mb _ hy
        exact ⟨sy,fun e => ne ((uniq y sy).unique ⟨mb,hy⟩ ⟨ha',e⟩)⟩
      · intro y hy
        obtain ⟨b,⟨mb,by'⟩,u'⟩ := uniq y hy.1
        refine ⟨b,⟨mem_erase.mpr ⟨?_,mb⟩,by'⟩,fun c hc =>
          u' c ⟨(mem_erase.mp hc.1).2,hc.2⟩⟩
        rintro rfl
        exact hy.2 by')
    rw [sum_image inj] at tail
    refine le_trans ?_ (mul_le_of_le_one_left (coin_pos (cost a)).le tail)
    rw [sum_mul]
    apply le_of_eq
    apply sum_congr (s₁ := D) rfl
    intro T h
    rw [← sum_erase_add T cost (mem T h).2]
    exact pow_add (1/2:ℚ) _ _

variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool
def bit (w : Word n) (k : ℕ) := if h : k < n then w ⟨k,h⟩ else false

def run (w s : Word n) : ℕ → ℕ
  | 0 => 0
  | k+1 => if bit w k = bit s k then run w s k + 1 else 0

lemma bounded (w s : Word n) (k : ℕ) : run w s k ≤ k := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [run]; split <;> omega

lemma same (w v s t : Word n) (k : ℕ) (a : ∀ j < k, bit w j = bit v j)
    (b : ∀ j < k, bit s j = bit t j) : run w s k = run v t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, a k (by omega), b k (by omega),
      ih (fun j h => a j (by omega)) (fun j h => b j (by omega))]

lemma strict (w s : Word n) {k l : ℕ} (h : k < l)
    (a : ∀ j, k ≤ j → j < l → bit w j = bit s j) :
    run w s k < run w s l := by
  induction l with
  | zero => omega
  | succ l ih =>
    conv_rhs => simp only [run,a l (by omega) (by omega),↓reduceIte]
    by_cases e : k = l
    · rw [e]; omega
    have := ih (by omega) (fun j h₁ h₂ => a j h₁ (by omega))
    omega

def flipAt (i : Fin n) : Word n ≃ Word n where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

theorem meanRun (w : Word n) (k : ℕ) (h : k ≤ n) :
    (∑ s : Word n, run w s k) ≤ Fintype.card (Word n) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    let e := flipAt (n:=n) ⟨k,by omega⟩
    have id (s : Word n) : run w s (k+1) + run w (e s) (k+1) = run w s k + 1 := by
      have prev : run w (e s) k = run w s k := by
        apply same _ _ _ _ _ (fun _ _ => rfl)
        intro j hj
        have lt : j < n := by omega
        have ne : (⟨j,lt⟩ : Fin n) ≠ ⟨k,by omega⟩ := fun eq => (ne_of_lt hj) (congrArg Fin.val eq)
        simp [bit,e,flipAt,lt,ne]
      have toggle : bit (e s) k = !(bit s k) := by
        simp [bit,e,flipAt,show k < n by omega]
      simp only [run,prev,toggle]
      cases bit s k <;> cases bit w k <;> simp
    have eq := sum_congr (s₁ := univ) rfl (fun s _ => id s)
    rw [sum_add_distrib,sum_add_distrib,e.sum_comp (fun s => run w s (k+1))] at eq
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at eq
    have := ih (by omega)
    omega

variable {I J : Type} [Fintype I] [Fintype J]
abbrev Point (I : Type) (n : ℕ) := I → Word n

structure Box (I : Type) (n : ℕ) where
  k : I → ℕ
  word : Point I n
  depth : ∀ i, k i ≤ n
  clean : ∀ i (j : Fin n), k i ≤ j.val → word i j = false

def inside (a : Box I n) (p : Point I n) : Prop :=
  ∀ i (j : Fin n), j.val < a.k i → a.word i j = p i j

omit [Fintype I] in
lemma box_eq {a b : Box I n} {p : Point I n} (pa : inside a p) (pb : inside b p)
    (sameK : ∀ i, a.k i = b.k i) : a = b := by
  have e : a.word = b.word := by
    funext i j
    by_cases h : j.val < a.k i
    · exact (pa i j h).trans (pb i j (by rw [← sameK i]; exact h)).symm
    · rw [a.clean i j (by omega), b.clean i j (by rw [← sameK i]; omega)]
  have kk := funext sameK
  cases a; cases b; congr

def distance (s : Word n) (p : Point I n) : ℕ :=
  ∑ i, ∑ j, if p i j = s j then 0 else 1

lemma free {s : Word n} {a : Box I n} {p : Point I n} (inA : inside a p)
    (best : ∀ x, inside a x → distance s p ≤ distance s x)
    (i : I) (j : Fin n) (h : a.k i ≤ j.val) : p i j = s j := by
  classical
  by_contra bad
  let q : Point I n := fun u v => if v.val < a.k u then p u v else s v
  have iq : inside a q := fun u v hv => by simp [q,hv,inA u v hv]
  apply (best q iq).not_gt
  have le (u : I) (v : Fin n) :
      (if q u v = s v then 0 else 1 : ℕ) ≤ (if p u v = s v then 0 else 1) := by
    by_cases hz : v.val < a.k u <;> simp [q,hz]
  unfold distance
  refine sum_lt_sum (fun u _ => sum_le_sum fun v _ => le u v)
    ⟨i,mem_univ _,sum_lt_sum (fun v _ => le i v) ⟨j,mem_univ _,?_⟩⟩
  simp [q,not_lt_of_ge h,bad]

def num (s : Word n) (a : Box I n) (i : I) := run (a.word i) s (a.k i)

lemma recover {s : Word n} {a b : Box I n} {p : Point I n}
    (pa : inside a p) (pb : inside b p)
    (ha : ∀ x, inside a x → distance s p ≤ distance s x)
    (i : I) (lt : a.k i < b.k i) : num s a i < num s b i := by
  have e : run (a.word i) s (a.k i) = run (b.word i) s (a.k i) := by
    apply same _ _ _ _ _ _ (fun _ _ => rfl)
    intro j hj
    have hj' := a.depth i
    have l : j < n := by omega
    simp only [bit,l,↓reduceDIte]
    exact (pa i ⟨j,l⟩ hj).trans (pb i ⟨j,l⟩ (hj.trans lt)).symm
  unfold num
  rw [e]
  apply strict _ _ lt
  intro j hj hj'
  have := b.depth i
  have l : j < n := by omega
  simp only [bit,l,↓reduceDIte]
  exact (pb i ⟨j,l⟩ hj').trans (free pa ha i ⟨j,l⟩ hj)

def label (f : J → I) (s : Word n) (a : Box I n) (j : J) : Fin (n+1) :=
  ⟨num s a (f j), Nat.lt_succ_of_le ((bounded _ _ _).trans (a.depth (f j)))⟩

def bits (f : J → I) (s : Word n) (a : Box I n) := ∑ j, (num s a (f j) + 1)

def Determines (f : J → I) (B : Box I n → Prop) : Prop :=
  ∀ a b, B a → B b → (∀ j, a.k (f j) = b.k (f j)) → ∀ i, a.k i = b.k i

theorem packing (f : J → I) (B : Box I n → Prop) (det : Determines f B)
    (s : Word n) (m : ℕ) (S : Point I n → Prop) (F : Finset (Finset (Box I n)))
    (ok : ∀ T ∈ F, T.card = m ∧ Covers inside S T ∧ ∀ a ∈ T, B a) :
    (∑ T ∈ F, coin (∑ a ∈ T, bits f s a)) ≤ 1 := by
  classical
  apply kraft inside B (fun a _ => ⟨a.word,fun _ _ _ => rfl⟩) (distance s) _ _ m S F ok
  intro p U good
  apply labels (label f s) U
  intro a ha b hb eq
  obtain ⟨ga,pa,ma⟩ := good a ha
  obtain ⟨gb,pb,mb⟩ := good b hb
  apply box_eq pa pb
  apply det a b ga gb
  intro j
  have e : num s a (f j) = num s b (f j) := congrArg Fin.val (congrFun eq j)
  rcases lt_trichotomy (a.k (f j)) (b.k (f j)) with h|h|h
  · exact False.elim ((recover pa pb ma _ h).ne e)
  · exact h
  · exact False.elim ((recover pb pa mb _ h).ne e.symm)

omit [Fintype I] in
theorem average (f : J → I) (T : Finset (Box I n)) :
    ∑ s : Word n, ∑ a ∈ T, bits f s a ≤
      Fintype.card (Word n) * (2 * Fintype.card J * T.card) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _a ∈ T, ∑ _j : J, (Fintype.card (Word n) + Fintype.card (Word n)) := by
      refine sum_le_sum fun a _ => ?_
      unfold bits
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
      exact Nat.add_le_add_right (meanRun _ _ (a.depth (f j))) _
    _ = _ := by simp only [sum_const,card_univ,smul_eq_mul]; ring

lemma tangent (r k : ℕ) : (1:ℚ) + r ≤ (2:ℚ)^r * coin k + k := by
  rcases le_or_gt k r with h|h
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (2:ℚ)^k * coin k = 1 := by
      unfold coin
      rw [← mul_pow,show (2:ℚ)*(1/2) = 1 by ring,one_pow]
    clear h
    have l : (1:ℚ) + v ≤ (2:ℚ)^v := by
      induction v with
      | zero => simp
      | succ v ih =>
        rw [pow_succ,Nat.cast_succ]
        have : (0:ℚ) ≤ v := by positivity
        linarith
    rw [pow_add, mul_right_comm, e, Nat.cast_add]
    linarith
  · have g : (r:ℚ) + 1 ≤ (k:ℚ) := by exact_mod_cast h
    have pos := mul_pos (show (0:ℚ) < 2^r by positivity) (coin_pos k)
    linarith

lemma mass {D : Type} [Fintype D] (c : D → ℕ) (r : ℕ)
    (h : ∑ s, c s ≤ Fintype.card D * r) :
    (Fintype.card D : ℚ) ≤ (2:ℚ)^r * ∑ s, coin (c s) := by
  have t := sum_le_sum (s:=univ) fun s _ => tangent r (c s)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum] at t
  have a : ∑ s, (c s:ℚ) ≤ (Fintype.card D:ℚ) * r := by exact_mod_cast h
  linarith

theorem count (f : J → I) (B : Box I n → Prop) (det : Determines f B)
    (m : ℕ) (S : Point I n → Prop) (F : Finset (Finset (Box I n)))
    (ok : ∀ T ∈ F, T.card = m ∧ Covers inside S T ∧ ∀ a ∈ T, B a) :
    F.card ≤ 4 ^ (Fintype.card J * m) := by
  classical
  let r := 2 * Fintype.card J * m
  have h : (F.card:ℚ) * Fintype.card (Word n) ≤
      (2:ℚ)^r * Fintype.card (Word n) := by
    calc
      _ = ∑ _T ∈ F, (Fintype.card (Word n):ℚ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ T ∈ F, (2:ℚ)^r * ∑ s, coin (∑ a ∈ T, bits f s a) := by
        apply sum_le_sum
        intro T ht
        apply mass (fun s => ∑ a ∈ T, bits f s a) r
        rw [show r = 2 * Fintype.card J * T.card by rw [(ok T ht).1]]
        exact average f T
      _ ≤ _ := by
        rw [← mul_sum,sum_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have t := sum_le_sum (s:=univ) fun s _ => packing f B det s m S F ok
        simpa using t
  have hp : 0 < (Fintype.card (Word n):ℚ) := by exact_mod_cast Fintype.card_pos
  have t := le_of_mul_le_mul_right h hp
  rw [show r = 2 * (Fintype.card J * m) by unfold r; ring, pow_mul,
    show (2:ℚ)^2 = 4 by ring] at t
  exact_mod_cast t

def order (a : Box I n) := ∑ i, a.k i

theorem fixedVolume (i : I) (m : ℕ) (S : Point I n → Prop)
    (F : Finset (Finset (Box I n)))
    (ok : ∀ T ∈ F, T.card = m ∧ Covers inside S T ∧ ∀ a ∈ T, order a = n) :
    F.card ≤ 4 ^ ((Fintype.card I - 1) * m) := by
  classical
  let J := (univ : Finset I).erase i
  have card : Fintype.card ↥J = Fintype.card I - 1 := by simp [J]
  rw [← card]
  apply count (fun j : ↥J => j.val) (fun a => order a = n) _ m S F ok
  intro a b oa ob e u
  by_cases h : u = i
  · subst u
    have eq : ∑ j ∈ J, a.k j = ∑ j ∈ J, b.k j :=
      sum_congr rfl fun j hj => e ⟨j,hj⟩
    have ra : ∑ j ∈ J, a.k j + a.k i = n :=
      (sum_erase_add univ a.k (mem_univ i)).trans oa
    have rb : ∑ j ∈ J, b.k j + b.k i = n :=
      (sum_erase_add univ b.k (mem_univ i)).trans ob
    omega
  · exact e ⟨u,mem_erase.mpr ⟨h,mem_univ u⟩⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω : Type}

theorem scarce (i : I) (S : Point I n → Prop) (F : Finset (Finset (Box I n)))
    (ok : ∀ T ∈ F, T.card = 2^n ∧ Covers inside S T ∧ ∀ a ∈ T, order a = n)
    (p : K) (hp : 0 ≤ p) (win : Finset Ω) (wt : Ω → K) (nonneg : ∀ x, 0 ≤ wt x)
    (event : Finset (Box I n) → Finset Ω)
    (witness : ∀ x ∈ win, ∃ T ∈ F, x ∈ event T)
    (rare : ∀ T ∈ F, ∑ x ∈ event T, wt x ≤ p^(2^n:ℕ)) :
    ∑ x ∈ win, wt x ≤ ((4:K)^(Fintype.card I - 1) * p)^(2^n:ℕ) := by
  classical
  calc
    _ ≤ ∑ x ∈ win, ∑ T ∈ F, if x ∈ event T then wt x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨T,t,mem⟩ := witness x hx
      simpa only [mem,↓reduceIte] using (single_le_sum
        (f:=fun U => if x ∈ event U then wt x else 0)
        (fun _ _ => by split <;> first | exact nonneg x | exact le_rfl) t)
    _ ≤ ∑ _T ∈ F, p^(2^n:ℕ) := by
      rw [sum_comm]
      refine sum_le_sum fun T ht => le_trans ?_ (rare T ht)
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun x h => (mem_filter.mp h).2)
        fun x _ _ => nonneg x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_pow,← pow_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
      exact_mod_cast fixedVolume i (2^n) S F ok

theorem disappears [Archimedean K] (i : I) (p : K) (hp : 0 ≤ p)
    (low : (4:K)^(Fintype.card I - 1) * p < 1) (ε : K) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (S : Point I n → Prop) (F : Finset (Finset (Box I n))),
    (∀ T ∈ F, T.card = 2^n ∧ Covers inside S T ∧ ∀ a ∈ T, order a = n) →
    ∀ (win : Finset Ω) (wt : Ω → K), (∀ x, 0 ≤ wt x) →
    ∀ event : Finset (Box I n) → Finset Ω,
    (∀ x ∈ win, ∃ T ∈ F, x ∈ event T) →
    (∀ T ∈ F, ∑ x ∈ event T, wt x ≤ p^(2^n:ℕ)) →
    ∑ x ∈ win, wt x < ε := by
  obtain ⟨N,h⟩ := exists_pow_lt_of_lt_one he low
  refine ⟨N,?_⟩
  intro n hn S F ok win wt w event witness rare
  refine lt_of_le_of_lt (scarce i S F ok p hp win wt w event witness rare) ?_
  refine lt_of_le_of_lt ?_ h
  exact pow_le_pow_of_le_one (by positivity) low.le (hn.trans (Nat.lt_two_pow_self).le)

#print axioms labels
#print axioms kraft
#print axioms meanRun
#print axioms packing
#print axioms average
#print axioms count
#print axioms fixedVolume
#print axioms scarce
#print axioms disappears
end
end Projection
