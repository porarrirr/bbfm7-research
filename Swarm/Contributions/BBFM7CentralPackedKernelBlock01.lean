import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 01, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2568 : ℕ × List Task := (2568, [(266,28)])

theorem tilt2568_accepted : groupCheck tilt2568 = true := by
  decide +kernel

def tilt2569 : ℕ × List Task := (2569, [(283,28)])

theorem tilt2569_accepted : groupCheck tilt2569 = true := by
  decide +kernel

def tilt2570 : ℕ × List Task := (2570, [(267,28), (268,28)])

theorem tilt2570_accepted : groupCheck tilt2570 = true := by
  decide +kernel

def tilt2572 : ℕ × List Task := (2572, [(269,28)])

theorem tilt2572_accepted : groupCheck tilt2572 = true := by
  decide +kernel

def tilt2573 : ℕ × List Task := (2573, [(284,28)])

theorem tilt2573_accepted : groupCheck tilt2573 = true := by
  decide +kernel

def tilt2574 : ℕ × List Task := (2574, [(270,28), (271,28), (272,28), (273,28)])

theorem tilt2574_accepted : groupCheck tilt2574 = true := by
  decide +kernel

def tilt2575 : ℕ × List Task := (2575, [(274,28)])

theorem tilt2575_accepted : groupCheck tilt2575 = true := by
  decide +kernel

def tilt2577 : ℕ × List Task := (2577, [(285,28)])

theorem tilt2577_accepted : groupCheck tilt2577 = true := by
  decide +kernel

def tilt2578 : ℕ × List Task := (2578, [(275,28)])

theorem tilt2578_accepted : groupCheck tilt2578 = true := by
  decide +kernel

def tilt2579 : ℕ × List Task := (2579, [(276,28)])

theorem tilt2579_accepted : groupCheck tilt2579 = true := by
  decide +kernel

def tilt2581 : ℕ × List Task := (2581, [(286,28)])

theorem tilt2581_accepted : groupCheck tilt2581 = true := by
  decide +kernel

def tilt2585 : ℕ × List Task := (2585, [(287,28)])

theorem tilt2585_accepted : groupCheck tilt2585 = true := by
  decide +kernel

def tilt2590 : ℕ × List Task := (2590, [(288,27)])

theorem tilt2590_accepted : groupCheck tilt2590 = true := by
  decide +kernel

def tilt2594 : ℕ × List Task := (2594, [(289,26)])

theorem tilt2594_accepted : groupCheck tilt2594 = true := by
  decide +kernel

def tilt2598 : ℕ × List Task := (2598, [(290,26)])

theorem tilt2598_accepted : groupCheck tilt2598 = true := by
  decide +kernel

def tilt2599 : ℕ × List Task := (2599, [(256,27)])

theorem tilt2599_accepted : groupCheck tilt2599 = true := by
  decide +kernel

def tilt2601 : ℕ × List Task := (2601, [(257,27)])

theorem tilt2601_accepted : groupCheck tilt2601 = true := by
  decide +kernel

def tilt2602 : ℕ × List Task := (2602, [(259,27), (291,26)])

theorem tilt2602_accepted : groupCheck tilt2602 = true := by
  decide +kernel

def tilt2603 : ℕ × List Task := (2603, [(258,27), (261,27)])

theorem tilt2603_accepted : groupCheck tilt2603 = true := by
  decide +kernel

def tilt2604 : ℕ × List Task := (2604, [(260,27), (262,27)])

theorem tilt2604_accepted : groupCheck tilt2604 = true := by
  decide +kernel

def tilt2606 : ℕ × List Task := (2606, [(292,27)])

theorem tilt2606_accepted : groupCheck tilt2606 = true := by
  decide +kernel

def tilt2607 : ℕ × List Task := (2607, [(264,27)])

theorem tilt2607_accepted : groupCheck tilt2607 = true := by
  decide +kernel

def tilt2608 : ℕ × List Task := (2608, [(263,27), (265,27)])

theorem tilt2608_accepted : groupCheck tilt2608 = true := by
  decide +kernel

def tilt2609 : ℕ × List Task := (2609, [(266,27)])

theorem tilt2609_accepted : groupCheck tilt2609 = true := by
  decide +kernel

def tilt2610 : ℕ × List Task := (2610, [(267,27), (268,27), (293,26)])

theorem tilt2610_accepted : groupCheck tilt2610 = true := by
  decide +kernel

def tilt2613 : ℕ × List Task := (2613, [(269,27)])

theorem tilt2613_accepted : groupCheck tilt2613 = true := by
  decide +kernel

def tilt2614 : ℕ × List Task := (2614, [(270,27), (271,27), (272,27), (273,27), (294,27)])

theorem tilt2614_accepted : groupCheck tilt2614 = true := by
  decide +kernel

def tilt2616 : ℕ × List Task := (2616, [(274,27)])

theorem tilt2616_accepted : groupCheck tilt2616 = true := by
  decide +kernel

def tilt2618 : ℕ × List Task := (2618, [(275,27), (277,27), (295,26)])

theorem tilt2618_accepted : groupCheck tilt2618 = true := by
  decide +kernel

def tilt2619 : ℕ × List Task := (2619, [(276,27), (278,27)])

theorem tilt2619_accepted : groupCheck tilt2619 = true := by
  decide +kernel

def tilt2620 : ℕ × List Task := (2620, [(279,27), (280,27)])

theorem tilt2620_accepted : groupCheck tilt2620 = true := by
  decide +kernel

def tilt2621 : ℕ × List Task := (2621, [(281,27)])

theorem tilt2621_accepted : groupCheck tilt2621 = true := by
  decide +kernel

def tilt2622 : ℕ × List Task := (2622, [(296,26)])

theorem tilt2622_accepted : groupCheck tilt2622 = true := by
  decide +kernel

def tilt2624 : ℕ × List Task := (2624, [(282,27), (286,27)])

theorem tilt2624_accepted : groupCheck tilt2624 = true := by
  decide +kernel

def tilt2625 : ℕ × List Task := (2625, [(285,27)])

theorem tilt2625_accepted : groupCheck tilt2625 = true := by
  decide +kernel

def tilt2626 : ℕ × List Task := (2626, [(283,27), (284,27), (297,26)])

theorem tilt2626_accepted : groupCheck tilt2626 = true := by
  decide +kernel

def tilt2627 : ℕ × List Task := (2627, [(287,27)])

theorem tilt2627_accepted : groupCheck tilt2627 = true := by
  decide +kernel

def tilt2630 : ℕ × List Task := (2630, [(298,26)])

theorem tilt2630_accepted : groupCheck tilt2630 = true := by
  decide +kernel

def tilt2631 : ℕ × List Task := (2631, [(288,26)])

theorem tilt2631_accepted : groupCheck tilt2631 = true := by
  decide +kernel

def tilt2634 : ℕ × List Task := (2634, [(299,26)])

theorem tilt2634_accepted : groupCheck tilt2634 = true := by
  decide +kernel

def block01 : List (ℕ × List Task) := [tilt2568, tilt2569, tilt2570, tilt2572, tilt2573, tilt2574, tilt2575, tilt2577, tilt2578, tilt2579, tilt2581, tilt2585, tilt2590, tilt2594, tilt2598, tilt2599, tilt2601, tilt2602, tilt2603, tilt2604, tilt2606, tilt2607, tilt2608, tilt2609, tilt2610, tilt2613, tilt2614, tilt2616, tilt2618, tilt2619, tilt2620, tilt2621, tilt2622, tilt2624, tilt2625, tilt2626, tilt2627, tilt2630, tilt2631, tilt2634]

theorem block01_accepted : block01.all groupCheck = true := by
  simp only [block01, List.all_cons, List.all_nil, tilt2568_accepted, tilt2569_accepted, tilt2570_accepted, tilt2572_accepted, tilt2573_accepted, tilt2574_accepted, tilt2575_accepted, tilt2577_accepted, tilt2578_accepted, tilt2579_accepted, tilt2581_accepted, tilt2585_accepted, tilt2590_accepted, tilt2594_accepted, tilt2598_accepted, tilt2599_accepted, tilt2601_accepted, tilt2602_accepted, tilt2603_accepted, tilt2604_accepted, tilt2606_accepted, tilt2607_accepted, tilt2608_accepted, tilt2609_accepted, tilt2610_accepted, tilt2613_accepted, tilt2614_accepted, tilt2616_accepted, tilt2618_accepted, tilt2619_accepted, tilt2620_accepted, tilt2621_accepted, tilt2622_accepted, tilt2624_accepted, tilt2625_accepted, tilt2626_accepted, tilt2627_accepted, tilt2630_accepted, tilt2631_accepted, tilt2634_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
