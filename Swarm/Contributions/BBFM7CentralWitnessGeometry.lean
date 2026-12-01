import Swarm.Contributions.BBFM7CentralUnconditionalCurvature
import Mathlib.Tactic

/-!
A compact integer representation of actual central-chain witnesses. The
concrete row-256 geometry below is independent of coefficient acceptance.
The padded-tail lemma justifies skipping the zero tails of the rounded
probability array, without assuming the corresponding exact coefficients
vanish. This is not a complete source-coefficient replay.
-/
namespace Swarm.BBFM7.CentralWitnessGeometry

def delta (w : ℤ → ℤ) (j : ℤ) : ℤ :=
  2*w j - w (j-1) - w (j+1)

/-- The padding remains charged even on omitted zero tails. Checking two
extra zero indices is sufficient for all more distant signed indices. -/
theorem padded_tail (w : ℤ → ℤ) (lo hi xi B R2 E : ℤ)
    (hlo : lo ≤ xi) (hhi : xi ≤ hi) (hB : 0 ≤ B)
    (hz : ∀ j, j < lo ∨ hi < j → w j = 0)
    (hc : ∀ j, lo-2 ≤ j → j ≤ hi+2 →
      B*(R2-(j-xi)^2) ≤ delta w j - E) :
    ∀ j, B*(R2-(j-xi)^2) ≤ delta w j - E := by
  intro j
  by_cases hL : j < lo-2
  · have h0 := hc (lo-2) (by omega) (by omega)
    have hz0 : delta w (lo-2) = 0 := by
      unfold delta
      rw [hz (lo-2) (Or.inl (by omega)),
        hz (lo-2-1) (Or.inl (by omega)),
        hz (lo-2+1) (Or.inl (by omega))]
      all_goals ring
    have hzj : delta w j = 0 := by
      unfold delta
      rw [hz j (Or.inl (by omega)), hz (j-1) (Or.inl (by omega)),
        hz (j+1) (Or.inl (by omega))]
      all_goals ring
    have hsq : (lo-2-xi)^2 ≤ (j-xi)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ lo-2-j by omega)
        (show 0 ≤ 2*xi-lo+2-j by omega)]
    calc
      _ ≤ B*(R2-(lo-2-xi)^2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hsq R2) hB
      _ ≤ _ := by
        rw [hzj]
        simpa [hz0] using h0
  · by_cases hR : hi+2 < j
    · have h0 := hc (hi+2) (by omega) (by omega)
      have hz0 : delta w (hi+2) = 0 := by
        unfold delta
        rw [hz (hi+2) (Or.inr (by omega)),
          hz (hi+2-1) (Or.inr (by omega)),
          hz (hi+2+1) (Or.inr (by omega))]
        all_goals ring
      have hzj : delta w j = 0 := by
        unfold delta
        rw [hz j (Or.inr (by omega)), hz (j-1) (Or.inr (by omega)),
          hz (j+1) (Or.inr (by omega))]
        all_goals ring
      have hsq : (hi+2-xi)^2 ≤ (j-xi)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ j-hi-2 by omega)
          (show 0 ≤ j+hi+2-2*xi by omega)]
      calc
        _ ≤ B*(R2-(hi+2-xi)^2) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hsq R2) hB
        _ ≤ _ := by
          rw [hzj]
          simpa [hz0] using h0
    · exact hc j (by omega) (by omega)

/-- Rational upper bounds on the square root and radius suffice for the
nine-unit slack in #345. The square root is not numerically evaluated. -/
theorem radius_from_upper (S u h R : ℝ)
    (hS : 0 ≤ S) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hSu : S ≤ u^2) (hr : (u+h+1/2)^2 ≤ R-9) :
    (Real.sqrt S+h+1/2)^2 ≤ R-9 := by
  have hroot := Real.sq_sqrt hS
  have hroot0 := Real.sqrt_nonneg S
  have hle : Real.sqrt S ≤ u := by
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad)
      (show 0 < Real.sqrt S+u by linarith)
    nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ u+Real.sqrt S+2*h+1 by linarith)
  nlinarith

structure Entry where
  num : ℕ
  b : ℕ
  r2 : ℕ
  gamma : ℕ
  h8 : ℕ
  dm : ℕ
  dp : ℕ
  xiM : ℕ
  u8 : ℕ
  offsets : ℕ
  deriving Inhabited

/-- Base-256 digits encode xi_M-xi_(M-32+i)+64. -/
def Entry.offset (e : Entry) (i : ℕ) : ℤ :=
  ((e.offsets / 256^i % 256 : ℕ) : ℤ) - 64

def Entry.s4 (M : ℕ) (e : Entry) : ℤ :=
  2*((M : ℤ)+1)+4+4*((e.dm : ℤ)+e.gamma)^2+
    (5+max 0 (2*(e.dp : ℤ)+1-2*(e.gamma : ℤ)))^2

def geometry (M D : ℕ) (e : Entry) : Bool :=
  decide (1536 ≤ e.num ∧ e.num ≤ 4096 ∧ 65536 ≤ e.b ∧
    e.b ≤ 2^60 ∧ 9 ≤ e.r2 ∧ e.r2 < 10^9 ∧ 4 ≤ e.h8 ∧
    e.xiM ≤ D ∧ e.offset 32 = 0 ∧
    16*e.s4 M ≤ (e.u8 : ℤ)^2 ∧
    (e.u8+e.h8+4)^2 ≤ 64*(e.r2-9) ∧
    ∀ i : Fin 33,
      -(e.dm : ℤ) ≤ e.offset i.val ∧
      e.offset i.val ≤ 32-(i.val : ℤ)+e.dp ∧
      0 ≤ (e.xiM : ℤ)-e.offset i.val ∧
      (e.xiM : ℤ)-e.offset i.val ≤ (D : ℤ))

def overlap (M : ℕ) (a b : Entry) : Bool :=
  decide (b.num < a.num ∧
    8*|(a.xiM : ℤ)-a.gamma-b.xiM+b.gamma| * (b.num : ℤ)+
      4*((M : ℤ)+1)*((a.num : ℤ)-b.num) ≤
      ((a.h8 : ℤ)+b.h8)*b.num)

def logLower (e : Entry) : ℚ :=
  (List.range 12).foldl (fun s i =>
    s+(1-(e.num : ℚ)/4096)^(i+1)/((i+1 : ℕ) : ℚ)) 0

def coarseMean (M t : ℕ) (e : Entry) : ℚ :=
  (List.range t).foldl (fun s i =>
    let w := 2^i
    let z := ((e.num : ℚ)/4096)^w
    s+2*((M/w : ℕ) : ℚ)*(w : ℚ)*z/(1+z)) 0

def endpoints (M D t : ℕ) (first last : Entry) : Bool :=
  decide (first.num = 4096 ∧
    8*(|((D/2 : ℕ) : ℤ)-(first.xiM : ℤ)+first.gamma|+1) ≤ (first.h8 : ℤ) ∧
    (128 : ℚ)/M ≤ logLower last ∧
    (last.xiM : ℚ)-last.gamma-(last.h8 : ℚ)/8 ≤
      coarseMean M t last-5*((M : ℚ)+1)/128)

def row256 : List Entry := [
  ⟨4096, 65541, 7455, 1, 592, 0, 0, 2304, 94, 7439755255153680571842302032871932087325393838281784318519502181904504768708672⟩,
  ⟨4093, 72894, 38721, 38, 1130, 0, 73, 2134, 440, 7473357665363725271690710867737198382153400264097041105972272369520105300199560⟩,
  ⟨4081, 494252, 42262, 33, 1255, 0, 63, 1904, 385, 7468816799119124636576061025187838072041509992403227130429261980928480754434690⟩,
  ⟨4056, 2798554, 22742, 19, 963, 0, 36, 1653, 239, 7456556460258703334755885542685695271679263189539482613916815878517770014124907⟩,
  ⟨4033, 6683132, 16792, 14, 844, 0, 26, 1522, 188, 7452015594014102286658158325577295648920785037011350132246949278277480881611877⟩,
  ⟨3992, 19427922, 11150, 9, 699, 0, 16, 1365, 141, 7447474727769607376818303646944146190508762359776851424065464946309794598117216⟩,
  ⟨3958, 36579510, 8728, 7, 618, 0, 12, 1273, 125, 7445658381271767122772443709924402066551460420726713301094466946252535756578398⟩,
  ⟨3899, 81550800, 6352, 6, 519, 0, 9, 1155, 114, 7444296121398386932244350474980223196086385323192060680316256663786839716224606⟩,
  ⟨3850, 137519952, 5136, 5, 460, 0, 7, 1079, 108, 7443387948149466806828383166814578220205880469386991882536277316270309926329950⟩,
  ⟨3807, 216448210, 4362, 4, 418, 0, 6, 1023, 105, 7442933861525006743316918182559642189194691175349762285687547689538123885993310⟩,
  ⟨3730, 381615313, 3450, 4, 363, 0, 5, 941, 102, 7442479774900652403479562803613538106230116336502074122901251011377997213949278⟩,
  ⟨3664, 584171990, 2912, 3, 327, 0, 4, 882, 100, 7442025688276192341575035863993198293856016665681897901096962421307760497679710⟩,
  ⟨3606, 826528971, 2546, 3, 300, 0, 3, 837, 98, 7441571608580544295195394911902372669098775762898733309560987786937775932857693⟩,
  ⟨3554, 1060942939, 2281, 2, 281, 0, 2, 800, 96, 7441117521956084233290867972280577041864141488785815608195778389844160654564445⟩,
  ⟨3457, 1701396170, 1890, 2, 246, 0, 2, 741, 96, 7441117521956084233290867972280577041864141488785894836358311101207302884777053⟩,
  ⟨3374, 2454082775, 1642, 1, 224, 0, 1, 696, 95, 7440665202205649306213299643156167490002291596159870861988169669081343997992028⟩,
  ⟨3301, 3126379836, 1468, 1, 206, 0, 1, 661, 95, 7440665202205649307820237783196129092050163491132110264671165907379165857537116⟩,
  ⟨3235, 4044665729, 1332, 2, 190, 0, 2, 632, 96, 7441117521956084233290867972280577041864141483593518749660950689256070287416412⟩,
  ⟨3175, 4979815762, 1230, 2, 179, 0, 2, 607, 96, 7441117521956084233290843451977778768485695273732662523534109940539545857252444⟩,
  ⟨3120, 6135257520, 1145, 1, 170, 0, 1, 585, 95, 7440663435358584527828970059857205245446443531337398428709632281401358527650651⟩,
  ⟨3069, 7192044998, 1072, 1, 161, 0, 1, 566, 95, 7440663435358584527828970059857205245446443531337398428709613762599690780171099⟩,
  ⟨2973, 9623919507, 951, 1, 146, 0, 1, 532, 95, 7440663435331624169779378467722837028483735150643249886541832426009062580771418⟩,
  ⟨2889, 12402590446, 863, 1, 134, 0, 1, 505, 95, 7440663435331624169785655569832368128404282087126680098295817426765444852308570⟩,
  ⟨2814, 14537775346, 794, 1, 125, 0, 1, 482, 95, 7440663435331624169779378371941865701977822689556181516549274854795670743177562⟩,
  ⟨2746, 17979818329, 737, 1, 117, 0, 0, 462, 94, 7440211122482935591099336490593516095172415992748558260867278138415188345903449⟩,
  ⟨2684, 21687010857, 687, 1, 110, 0, 0, 445, 94, 7440211122482935591099336490593516095172415992748558260867278138414088834275673⟩,
  ⟨2627, 22609004847, 649, 1, 104, 0, 0, 430, 94, 7440211122483040903391005047780214013200099663180877155962678687243868168476761⟩,
  ⟨2574, 26067438986, 615, 1, 98, 0, 0, 416, 94, 7440209348734124052941341225372099112480111094514729604217532853088234591705176⟩,
  ⟨2525, 30171813966, 586, 1, 94, 0, 0, 404, 94, 7440211122482935591099311970664856531959910106128524300213046932034718780577880⟩,
  ⟨2485, 32700091541, 568, 1, 91, 0, 0, 394, 94, 7440209348734124052941341129216983366817488810382934432613370766399709667284824⟩,
  ⟨2445, 39659290845, 543, 1, 85, 0, 1, 385, 95, 7440663435331518857487685294825046719099961942006124458666326063222249691240536⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row256_geometry : row256.all (geometry 256 4608) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row256_overlap :
    (row256.zip (row256.drop 1)).all (fun p => overlap 256 p.1 p.2) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row256_endpoints : endpoints 256 4608 9 row256[0]! row256[30]! = true := by
  norm_num [endpoints, logLower, coarseMean, row256]
  constructor <;> norm_num [List.range, List.range.loop, List.foldl]

#print axioms padded_tail
#print axioms radius_from_upper
#print axioms row256_geometry
#print axioms row256_overlap
#print axioms row256_endpoints

end Swarm.BBFM7.CentralWitnessGeometry
