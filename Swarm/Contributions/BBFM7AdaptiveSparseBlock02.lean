import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2610 : Group := (2610, [(267,27), (268,27), (293,26)])

theorem g2610_ok : groupCheck g2610.1 g2610.2 = true := by decide +kernel

def g2613 : Group := (2613, [(269,27)])

theorem g2613_ok : groupCheck g2613.1 g2613.2 = true := by decide +kernel

def g2614 : Group := (2614, [(270,27), (271,27), (272,27), (273,27), (294,27)])

theorem g2614_ok : groupCheck g2614.1 g2614.2 = true := by decide +kernel

def g2616 : Group := (2616, [(274,27)])

theorem g2616_ok : groupCheck g2616.1 g2616.2 = true := by decide +kernel

def g2618 : Group := (2618, [(275,27), (277,27), (295,26)])

theorem g2618_ok : groupCheck g2618.1 g2618.2 = true := by decide +kernel

def g2619 : Group := (2619, [(276,27), (278,27)])

theorem g2619_ok : groupCheck g2619.1 g2619.2 = true := by decide +kernel

def g2620 : Group := (2620, [(279,27), (280,27)])

theorem g2620_ok : groupCheck g2620.1 g2620.2 = true := by decide +kernel

def g2621 : Group := (2621, [(281,27)])

theorem g2621_ok : groupCheck g2621.1 g2621.2 = true := by decide +kernel

def g2622 : Group := (2622, [(296,26)])

theorem g2622_ok : groupCheck g2622.1 g2622.2 = true := by decide +kernel

def g2624 : Group := (2624, [(282,27), (286,27)])

theorem g2624_ok : groupCheck g2624.1 g2624.2 = true := by decide +kernel

def g2625 : Group := (2625, [(285,27)])

theorem g2625_ok : groupCheck g2625.1 g2625.2 = true := by decide +kernel

def g2626 : Group := (2626, [(283,27), (284,27), (297,26)])

theorem g2626_ok : groupCheck g2626.1 g2626.2 = true := by decide +kernel

def g2627 : Group := (2627, [(287,27)])

theorem g2627_ok : groupCheck g2627.1 g2627.2 = true := by decide +kernel

def g2630 : Group := (2630, [(298,26)])

theorem g2630_ok : groupCheck g2630.1 g2630.2 = true := by decide +kernel

def g2631 : Group := (2631, [(288,26)])

theorem g2631_ok : groupCheck g2631.1 g2631.2 = true := by decide +kernel

def g2634 : Group := (2634, [(299,26)])

theorem g2634_ok : groupCheck g2634.1 g2634.2 = true := by decide +kernel

def g2637 : Group := (2637, [(300,26)])

theorem g2637_ok : groupCheck g2637.1 g2637.2 = true := by decide +kernel

def g2641 : Group := (2641, [(301,26)])

theorem g2641_ok : groupCheck g2641.1 g2641.2 = true := by decide +kernel

def g2642 : Group := (2642, [(256,26)])

theorem g2642_ok : groupCheck g2642.1 g2642.2 = true := by decide +kernel

def g2644 : Group := (2644, [(257,26)])

theorem g2644_ok : groupCheck g2644.1 g2644.2 = true := by decide +kernel

def g2645 : Group := (2645, [(259,26), (302,26)])

theorem g2645_ok : groupCheck g2645.1 g2645.2 = true := by decide +kernel

def g2646 : Group := (2646, [(258,26), (261,26)])

theorem g2646_ok : groupCheck g2646.1 g2646.2 = true := by decide +kernel

def g2647 : Group := (2647, [(260,26), (262,26)])

theorem g2647_ok : groupCheck g2647.1 g2647.2 = true := by decide +kernel

def g2649 : Group := (2649, [(303,26)])

theorem g2649_ok : groupCheck g2649.1 g2649.2 = true := by decide +kernel

def g2650 : Group := (2650, [(264,26)])

theorem g2650_ok : groupCheck g2650.1 g2650.2 = true := by decide +kernel

def g2651 : Group := (2651, [(263,26), (265,26)])

theorem g2651_ok : groupCheck g2651.1 g2651.2 = true := by decide +kernel

def g2652 : Group := (2652, [(266,26)])

theorem g2652_ok : groupCheck g2652.1 g2652.2 = true := by decide +kernel

def g2653 : Group := (2653, [(267,26), (268,26), (292,26), (304,25)])

theorem g2653_ok : groupCheck g2653.1 g2653.2 = true := by decide +kernel

def g2656 : Group := (2656, [(269,26)])

theorem g2656_ok : groupCheck g2656.1 g2656.2 = true := by decide +kernel

def g2657 : Group := (2657, [(270,26), (271,26), (272,26), (273,26), (294,26), (305,26)])

theorem g2657_ok : groupCheck g2657.1 g2657.2 = true := by decide +kernel

def g2659 : Group := (2659, [(274,26)])

theorem g2659_ok : groupCheck g2659.1 g2659.2 = true := by decide +kernel

def g2660 : Group := (2660, [(306,26)])

theorem g2660_ok : groupCheck g2660.1 g2660.2 = true := by decide +kernel

def groups02 : List Group := [g2610, g2613, g2614, g2616, g2618, g2619, g2620, g2621, g2622, g2624, g2625, g2626, g2627, g2630, g2631, g2634, g2637, g2641, g2642, g2644, g2645, g2646, g2647, g2649, g2650, g2651, g2652, g2653, g2656, g2657, g2659, g2660]

theorem groups02_ok : groups02.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups02, List.all_cons, List.all_nil, Bool.true_and,
    g2610_ok, g2613_ok, g2614_ok, g2616_ok, g2618_ok, g2619_ok, g2620_ok, g2621_ok, g2622_ok, g2624_ok, g2625_ok, g2626_ok, g2627_ok, g2630_ok, g2631_ok, g2634_ok, g2637_ok, g2641_ok, g2642_ok, g2644_ok, g2645_ok, g2646_ok, g2647_ok, g2649_ok, g2650_ok, g2651_ok, g2652_ok, g2653_ok, g2656_ok, g2657_ok, g2659_ok, g2660_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
