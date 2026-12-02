import Swarm.Contributions.BBFM7LiteralJointTerminal
import Swarm.Contributions.BBFM7TerminalIntervalSoundness

/-! Exact finite semantics of every forced-count/last-digit bucket. The
semantics is a sum over the same digit box as the actual source transport,
not a freely stipulated exact DP. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalResidueSemantic
open PositiveCarryResidue TerminalResidueMixture
open LiteralJointPrefix TerminalIntervalSoundness

noncomputable section
local instance : DecidableEq (ℕ → ℕ) := Classical.decEq _

def appendDigit (n : ℕ) (a : ℕ → ℕ) (b : ℕ) (i : ℕ) : ℕ :=
  if i=n then b else a i

lemma append_at (n : ℕ) (a : ℕ → ℕ) (b : ℕ) :
    appendDigit n a b n=b := by simp [appendDigit]

lemma append_before (n : ℕ) (a : ℕ → ℕ) (b i : ℕ) (hi : i<n) :
    appendDigit n a b i=a i := by simp [appendDigit,ne_of_lt hi]

lemma append_mem (n : ℕ) (D a : ℕ → ℕ) (b : ℕ)
    (ha : a∈box n D) (hb : b<D n) :
    appendDigit n a b∈box (n+1) D := by
  have h := (mem_box_iff n D a).1 ha
  apply (mem_box_iff (n+1) D _).2
  constructor
  · intro i hi
    by_cases he : i=n
    · subst i
      simpa [appendDigit] using hb
    · rw [append_before n a b i (by omega)]
      exact h.1 i (by omega)
  · intro i hi
    rw [appendDigit,ite_eq_right (by omega : i≠n),h.2 i (by omega)]

lemma cut_mem (n : ℕ) (D a : ℕ → ℕ) (ha : a∈box (n+1) D) :
    cutLag n a∈box n D := by
  have h := (mem_box_iff (n+1) D a).1 ha
  apply (mem_box_iff n D _).2
  constructor
  · intro i hi
    simpa [cutLag,hi] using h.1 i (by omega)
  · intro i hi
    simp [cutLag,show ¬i<n by omega]

lemma cut_append (n : ℕ) (D a : ℕ → ℕ) (b : ℕ)
    (ha : a∈box n D) : cutLag n (appendDigit n a b)=a := by
  funext i
  by_cases hi : i<n
  · simp [cutLag,hi,append_before n a b i hi]
  · simp [cutLag,hi,((mem_box_iff n D a).1 ha).2 i (by omega)]

lemma append_cut (n : ℕ) (D a : ℕ → ℕ)
    (ha : a∈box (n+1) D) :
    appendDigit n (cutLag n a) (a n)=a := by
  funext i
  by_cases h : i=n
  · subst i
    simp [appendDigit]
  · by_cases hi : i<n
    · simp [appendDigit,h,cutLag,hi]
    · simp [appendDigit,h,cutLag,hi,((mem_box_iff (n+1) D a).1 ha).2 i (by omega)]

/-- The last-digit decomposition of the literal finite digit box. -/
theorem sum_box_last (n : ℕ) (D : ℕ → ℕ) (F : (ℕ → ℕ) → ℝ) :
    (∑ a∈box (n+1) D,F a)=
      ∑ b∈range (D n),∑ a∈box n D,F (appendDigit n a b) := by
  classical
  rw [← Finset.sum_product (range (D n)) (box n D)
    (fun p => F (appendDigit n p.2 p.1))]
  symm
  refine Finset.sum_bij (fun p _ => appendDigit n p.2 p.1) ?_ ?_ ?_ ?_
  · intro p hp
    have hh := mem_product.mp hp
    exact append_mem n D p.2 p.1 hh.2 (mem_range.mp hh.1)
  · intro p hp q hq he
    have hp' := (mem_product.mp hp).2
    have hq' := (mem_product.mp hq).2
    apply Prod.ext
    · simpa only [append_at] using congrFun he n
    · rw [← cut_append n D p.2 p.1 hp',← cut_append n D q.2 q.1 hq',he]
  · intro a ha
    refine ⟨(a n,cutLag n a),mem_product.mpr ⟨?_,cut_mem n D a ha⟩,?_⟩
    · exact mem_range.mpr (((mem_box_iff (n+1) D a).1 ha).1 n (by omega))
    · exact append_cut n D a ha
  · intro p _
    rfl

def prefixCount (eps a : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j∈range (i+1),forced eps a j

def prefixRWeight (r P : ℕ → ℝ) (eps a : ℕ → ℕ) (i : ℕ) : ℝ :=
  (∏ j∈range (i+1),r j^a j)*
    (∏ j∈range (i+1),P j^forced eps a j)

def prefixRScore (B C : ℕ → ℝ) (eps a : ℕ → ℕ) (i : ℕ) : ℝ :=
  (∑ j∈range (i+1),B j*(a j:ℝ))+
    (∑ j∈range (i+1),C j*(forced eps a j:ℝ))

lemma force_append (eps a : ℕ → ℕ) (i b : ℕ) :
    forced eps (appendDigit (i+1) a b) (i+1)=carryBit (eps i) (a i) b := by
  simp [forced,append_before (i+1) a b i (by omega),append_at]

lemma prefixCount_append (eps a : ℕ → ℕ) (i b : ℕ) :
    prefixCount eps (appendDigit (i+1) a b) (i+1)=
      prefixCount eps a i+carryBit (eps i) (a i) b := by
  unfold prefixCount
  rw [sum_range_succ,force_append]
  congr 1
  apply sum_congr rfl
  intro j hj
  exact forced_congr_at eps _ _ j (fun k hk => append_before _ _ _ _ (by
    have hj' := mem_range.mp hj
    omega))

lemma prefixRWeight_append (r P : ℕ → ℝ) (eps a : ℕ → ℕ) (i b : ℕ) :
    prefixRWeight r P eps (appendDigit (i+1) a b) (i+1)=
      (r (i+1)^b*P (i+1)^carryBit (eps i) (a i) b)*
      prefixRWeight r P eps a i := by
  unfold prefixRWeight
  have hrw := Finset.prod_range_succ (fun j => r j^appendDigit (i+1) a b j) (i+1)
  have hpw := Finset.prod_range_succ (fun j => P j^forced eps (appendDigit (i+1) a b) j) (i+1)
  rw [hrw,hpw,append_at,force_append]
  have h1 : (∏ j∈range (i+1),r j^appendDigit (i+1) a b j)=
      ∏ j∈range (i+1),r j^a j := by
    apply prod_congr rfl
    intro j hj
    rw [append_before _ _ _ _ (mem_range.mp hj)]
  have h2 : (∏ j∈range (i+1),P j^forced eps (appendDigit (i+1) a b) j)=
      ∏ j∈range (i+1),P j^forced eps a j := by
    apply prod_congr rfl
    intro j hj
    rw [forced_congr_at eps _ _ j (fun k hk => append_before _ _ _ _ (by
      have hj' := mem_range.mp hj
      omega))]
  rw [h1,h2]
  ring

lemma prefixRScore_append (B C : ℕ → ℝ) (eps a : ℕ → ℕ) (i b : ℕ) :
    prefixRScore B C eps (appendDigit (i+1) a b) (i+1)=
      prefixRScore B C eps a i+
        (B (i+1)*(b:ℝ)+C (i+1)*(carryBit (eps i) (a i) b:ℝ)) := by
  unfold prefixRScore
  have hbs := Finset.sum_range_succ (fun j => B j*(appendDigit (i+1) a b j:ℝ)) (i+1)
  have hcs := Finset.sum_range_succ (fun j => C j*(forced eps (appendDigit (i+1) a b) j:ℝ)) (i+1)
  rw [hbs,hcs,append_at,force_append]
  have h1 : (∑ j∈range (i+1),B j*(appendDigit (i+1) a b j:ℝ))=
      ∑ j∈range (i+1),B j*(a j:ℝ) := by
    apply sum_congr rfl
    intro j hj
    rw [append_before _ _ _ _ (mem_range.mp hj)]
  have h2 : (∑ j∈range (i+1),C j*(forced eps (appendDigit (i+1) a b) j:ℝ))=
      ∑ j∈range (i+1),C j*(forced eps a j:ℝ) := by
    apply sum_congr rfl
    intro j hj
    rw [forced_congr_at eps _ _ j (fun k hk => append_before _ _ _ _ (by
      have hj' := mem_range.mp hj
      omega))]
  rw [h1,h2]
  ring

lemma count_le (eps a : ℕ → ℕ) (i : ℕ) :
    prefixCount eps a i ≤ i := by
  induction i with
  | zero => simp [prefixCount,forced]
  | succ i ih =>
    unfold prefixCount at *
    rw [sum_range_succ]
    change (∑ j ∈ range (i+1), forced eps a j)+carryBit (eps i) (a i) (a (i+1)) ≤ i+1
    unfold carryBit
    split <;> omega

/-- Scalar semantic bucket, for an arbitrary signed test function.
The first three monomials will give the exact moment triples. -/
def bucketPay (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i cnt last : ℕ) (F : ℝ → ℝ) : ℝ :=
  ∑ a∈box (i+1) D,if prefixCount eps a i=cnt ∧ a i=last then
    prefixRWeight r P eps a i*F (prefixRScore B C eps a i) else 0

lemma bucket_zero_count (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i cnt b : ℕ) (hc : i<cnt) (F : ℝ → ℝ) :
    bucketPay D r B P C eps i cnt b F=0 := by
  unfold bucketPay
  apply sum_eq_zero
  intro a _
  rw [ite_eq_right (by
    intro hbad
    have hle := count_le eps a i
    omega)]

lemma bucket_zero_digit (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i cnt b : ℕ) (hc : D i≤b) (F : ℝ → ℝ) :
    bucketPay D r B P C eps i cnt b F=0 := by
  unfold bucketPay
  apply sum_eq_zero
  intro a ha
  have h := ((mem_box_iff _ _ _).1 ha).1 i (by omega)
  simp [show a i≠b by omega]

lemma group_last (D : ℕ → ℕ) (i : ℕ) (f : (ℕ → ℕ) → ℝ) :
    (∑ a∈box (i+1) D,f a)=
      ∑ j∈range (D i),∑ a∈box (i+1) D,if a i=j then f a else 0 := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a ha
  have hi := ((mem_box_iff _ _ _).1 ha).1 i (by omega)
  rw [Finset.sum_eq_single (a i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hn
    exact False.elim (hn (mem_range.mpr hi))

lemma bucket_base (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (cnt b : ℕ) (hb : b<D 0) (F : ℝ → ℝ) :
    bucketPay D r B P C eps 0 cnt b F=
      if cnt=0 then r 0^b*F (B 0*(b:ℝ)) else 0 := by
  unfold bucketPay
  rw [sum_box_last 0]
  simp only [box,sum_singleton,prefixCount,prefixRWeight,prefixRScore,forced]
  rw [Finset.sum_eq_single b]
  · by_cases h : cnt=0 <;> simp [h,Ne.symm,appendDigit]
  · intro j _ hj
    exact ite_eq_right (by
      intro hbad
      have h2 := hbad.2
      change j=b at h2
      exact hj h2)
  · intro hn
    exact False.elim (hn (mem_range.mpr hb))

/-- Exact backward DP recurrence on the literal digit histories. The
single forced carry moves from bucket cnt-1; all other histories stay
in bucket cnt. The lower/upper split is the literal digit comparison. -/
theorem bucket_step (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i cnt b : ℕ) (hb : b<D (i+1)) (F : ℝ → ℝ) :
    bucketPay D r B P C eps (i+1) cnt b F=
      r (i+1)^b*(∑ a∈range (D i),if a≤2*b+eps i then
        bucketPay D r B P C eps i cnt a (fun x => F (x+B (i+1)*(b:ℝ))) else 0)+
      (r (i+1)^b*P (i+1))*(∑ a∈range (D i),
        if ¬a≤2*b+eps i ∧ 0<cnt then
          bucketPay D r B P C eps i (cnt-1) a
            (fun x => F (x+(B (i+1)*(b:ℝ)+C (i+1)))) else 0) := by
  classical
  unfold bucketPay
  rw [sum_box_last (i+1)]
  simp only [append_at]
  rw [Finset.sum_eq_single b]
  · simp only [and_true]
    simp_rw [prefixCount_append,prefixRWeight_append,prefixRScore_append]
    rw [group_last D i,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases ha : a≤2*b+eps i
    · simp only [ha,not_true_eq_false,false_and,ite_false,ite_true,mul_zero,add_zero]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hx : x i=a
      · subst a
        simp [carryBit,ha,mul_assoc]
      · simp [hx]
    · by_cases hc : 0<cnt
      · simp only [ha,not_false_eq_true,true_and,hc,ite_false,ite_true,zero_add,mul_zero]
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro x _
        by_cases hx : x i=a
        · have he : ¬ x i≤2*b+eps i := by simpa [hx] using ha
          have hcnt : prefixCount eps x i+1=cnt ↔ prefixCount eps x i=cnt-1 := by omega
          rw [ite_eq_left hx]
          simp only [hx,and_true]
          have cb : carryBit (eps i) a b=1 := by simp [carryBit,ha]
          rw [cb]
          simp only [hcnt]
          rw [mul_ite]
          ring
        · simp [hx]
      · simp only [ha,not_false_eq_true,true_and,hc,ite_false,mul_zero,add_zero]
        apply sum_eq_zero
        intro x _
        by_cases hx : x i=a
        · have he : ¬x i≤2*b+eps i := by simpa [hx] using ha
          have hh : prefixCount eps x i+1≠cnt := by omega
          rw [ite_eq_left hx]
          have cb : carryBit (eps i) (x i) b=1 := by simp [carryBit,he]
          rw [cb,ite_eq_right hh]
        · simp [hx]
  · intro a _ ha
    apply sum_eq_zero
    intro x _
    simp [ha]
  · intro hn
    exact False.elim (hn (mem_range.mpr hb))

def exactBucket (D : ℕ → ℕ) (r B P C : ℕ → ℝ) (eps : ℕ → ℕ)
    (i cnt b : ℕ) : RTriple :=
  (bucketPay D r B P C eps i cnt b (fun _ => 1),
    bucketPay D r B P C eps i cnt b id,
    bucketPay D r B P C eps i cnt b (fun x => x^2))

/-- Directly identify the complete residue triple on each cumulative
class. At the last layer the three weights/scores are exactly those
appearing in the original actual_joint_terminal_payment. -/
theorem final_class_pay (h j : ℕ) (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ) :
    (∑ a∈(box (h+1) (radix h)).filter (fun a => forcedCount h eps a≤j),
      residueWeight h r eps a*F (residueScore h B eps a))=
      ∑ c∈range (j+1),∑ b∈range (radix h h),
        bucketPay (radix h) r B (suffixRatio h r) (suffixScore h B) eps h c b F := by
  classical
  unfold bucketPay
  rw [Finset.sum_filter]
  have hcomm :
      (∑ c∈range (j+1),∑ b∈range (radix h h),∑ a∈box (h+1) (radix h),
        if prefixCount eps a h=c ∧ a h=b then
          prefixRWeight r (suffixRatio h r) eps a h*
            F (prefixRScore B (suffixScore h B) eps a h) else 0)=
      ∑ a∈box (h+1) (radix h),∑ b∈range (radix h h),∑ c∈range (j+1),
        if prefixCount eps a h=c ∧ a h=b then
          prefixRWeight r (suffixRatio h r) eps a h*
            F (prefixRScore B (suffixScore h B) eps a h) else 0 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ b∈range (radix h h),∑ a∈box (h+1) (radix h),∑ c∈range (j+1),
        if prefixCount eps a h=c ∧ a h=b then
          prefixRWeight r (suffixRatio h r) eps a h*
            F (prefixRScore B (suffixScore h B) eps a h) else 0 := by
        apply sum_congr rfl
        intro b _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hcomm]
  apply sum_congr rfl
  intro a ha
  have hb : a h<radix h h := ((mem_box_iff _ _ _).1 ha).1 h (by omega)
  rw [Finset.sum_eq_single (a h)]
  · simp only [and_true]
    by_cases hc : prefixCount eps a h≤j
    · have hc' : forcedCount h eps a≤j := hc
      rw [Finset.sum_eq_single (prefixCount eps a h)]
      · simp [hc',prefixRWeight,residueWeight,prefixRScore,residueScore]
      · intro c _ hne
        simp [Ne.symm hne]
      · intro hn
        exact False.elim (hn (mem_range.mpr (by omega)))
    · have hc' : ¬forcedCount h eps a≤j := hc
      simp only [hc',ite_false]
      symm
      apply sum_eq_zero
      intro c hmem
      have hlt := mem_range.mp hmem
      simp [show prefixCount eps a h≠c by omega]
  · intro b _ hne
    apply sum_eq_zero
    intro c _
    simp [Ne.symm hne]
  · intro hn
    exact False.elim (hn (mem_range.mpr hb))

end

#print axioms sum_box_last
#print axioms bucket_step
#print axioms final_class_pay
end Swarm.BBFM7.TerminalResidueSemantic
