import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2556 : Group := (2556, [(280,28)])

theorem g2556_ok : groupCheck g2556.1 g2556.2 = true := by decide +kernel

def g2559 : Group := (2559, [(256,28)])

theorem g2559_ok : groupCheck g2559.1 g2559.2 = true := by decide +kernel

def g2560 : Group := (2560, [(281,28)])

theorem g2560_ok : groupCheck g2560.1 g2560.2 = true := by decide +kernel

def g2561 : Group := (2561, [(257,28)])

theorem g2561_ok : groupCheck g2561.1 g2561.2 = true := by decide +kernel

def g2562 : Group := (2562, [(259,28), (261,28)])

theorem g2562_ok : groupCheck g2562.1 g2562.2 = true := by decide +kernel

def g2563 : Group := (2563, [(258,28), (262,28)])

theorem g2563_ok : groupCheck g2563.1 g2563.2 = true := by decide +kernel

def g2564 : Group := (2564, [(260,28), (282,28)])

theorem g2564_ok : groupCheck g2564.1 g2564.2 = true := by decide +kernel

def g2567 : Group := (2567, [(263,28), (264,28), (265,28)])

theorem g2567_ok : groupCheck g2567.1 g2567.2 = true := by decide +kernel

def g2568 : Group := (2568, [(266,28)])

theorem g2568_ok : groupCheck g2568.1 g2568.2 = true := by decide +kernel

def g2569 : Group := (2569, [(283,28)])

theorem g2569_ok : groupCheck g2569.1 g2569.2 = true := by decide +kernel

def g2570 : Group := (2570, [(267,28), (268,28)])

theorem g2570_ok : groupCheck g2570.1 g2570.2 = true := by decide +kernel

def g2572 : Group := (2572, [(269,28)])

theorem g2572_ok : groupCheck g2572.1 g2572.2 = true := by decide +kernel

def g2573 : Group := (2573, [(284,28)])

theorem g2573_ok : groupCheck g2573.1 g2573.2 = true := by decide +kernel

def g2574 : Group := (2574, [(270,28), (271,28), (272,28), (273,28)])

theorem g2574_ok : groupCheck g2574.1 g2574.2 = true := by decide +kernel

def g2575 : Group := (2575, [(274,28)])

theorem g2575_ok : groupCheck g2575.1 g2575.2 = true := by decide +kernel

def g2577 : Group := (2577, [(285,28)])

theorem g2577_ok : groupCheck g2577.1 g2577.2 = true := by decide +kernel

def g2578 : Group := (2578, [(275,28)])

theorem g2578_ok : groupCheck g2578.1 g2578.2 = true := by decide +kernel

def g2579 : Group := (2579, [(276,28)])

theorem g2579_ok : groupCheck g2579.1 g2579.2 = true := by decide +kernel

def g2581 : Group := (2581, [(286,28)])

theorem g2581_ok : groupCheck g2581.1 g2581.2 = true := by decide +kernel

def g2585 : Group := (2585, [(287,28)])

theorem g2585_ok : groupCheck g2585.1 g2585.2 = true := by decide +kernel

def g2590 : Group := (2590, [(288,27)])

theorem g2590_ok : groupCheck g2590.1 g2590.2 = true := by decide +kernel

def g2594 : Group := (2594, [(289,26)])

theorem g2594_ok : groupCheck g2594.1 g2594.2 = true := by decide +kernel

def g2598 : Group := (2598, [(290,26)])

theorem g2598_ok : groupCheck g2598.1 g2598.2 = true := by decide +kernel

def g2599 : Group := (2599, [(256,27)])

theorem g2599_ok : groupCheck g2599.1 g2599.2 = true := by decide +kernel

def g2601 : Group := (2601, [(257,27)])

theorem g2601_ok : groupCheck g2601.1 g2601.2 = true := by decide +kernel

def g2602 : Group := (2602, [(259,27), (291,26)])

theorem g2602_ok : groupCheck g2602.1 g2602.2 = true := by decide +kernel

def g2603 : Group := (2603, [(258,27), (261,27)])

theorem g2603_ok : groupCheck g2603.1 g2603.2 = true := by decide +kernel

def g2604 : Group := (2604, [(260,27), (262,27)])

theorem g2604_ok : groupCheck g2604.1 g2604.2 = true := by decide +kernel

def g2606 : Group := (2606, [(292,27)])

theorem g2606_ok : groupCheck g2606.1 g2606.2 = true := by decide +kernel

def g2607 : Group := (2607, [(264,27)])

theorem g2607_ok : groupCheck g2607.1 g2607.2 = true := by decide +kernel

def g2608 : Group := (2608, [(263,27), (265,27)])

theorem g2608_ok : groupCheck g2608.1 g2608.2 = true := by decide +kernel

def g2609 : Group := (2609, [(266,27)])

theorem g2609_ok : groupCheck g2609.1 g2609.2 = true := by decide +kernel

def groups01 : List Group := [g2556, g2559, g2560, g2561, g2562, g2563, g2564, g2567, g2568, g2569, g2570, g2572, g2573, g2574, g2575, g2577, g2578, g2579, g2581, g2585, g2590, g2594, g2598, g2599, g2601, g2602, g2603, g2604, g2606, g2607, g2608, g2609]

theorem groups01_ok : groups01.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups01, List.all_cons, List.all_nil, Bool.true_and,
    g2556_ok, g2559_ok, g2560_ok, g2561_ok, g2562_ok, g2563_ok, g2564_ok, g2567_ok, g2568_ok, g2569_ok, g2570_ok, g2572_ok, g2573_ok, g2574_ok, g2575_ok, g2577_ok, g2578_ok, g2579_ok, g2581_ok, g2585_ok, g2590_ok, g2594_ok, g2598_ok, g2599_ok, g2601_ok, g2602_ok, g2603_ok, g2604_ok, g2606_ok, g2607_ok, g2608_ok, g2609_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
