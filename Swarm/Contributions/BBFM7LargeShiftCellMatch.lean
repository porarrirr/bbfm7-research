import Swarm.Contributions.BBFM7LargeShiftCellMatchCell0
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell1
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell2
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell3
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell4
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell5
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell6
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell7
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell8
import Swarm.Contributions.BBFM7LargeShiftCellMatchCell9

namespace Swarm.BBFM7.LargeShiftCellMatch
theorem «matches» (i : Fin 10) : Matches i := by
  fin_cases i
  · exact Cell0.matched
  · exact Cell1.matched
  · exact Cell2.matched
  · exact Cell3.matched
  · exact Cell4.matched
  · exact Cell5.matched
  · exact Cell6.matched
  · exact Cell7.matched
  · exact Cell8.matched
  · exact Cell9.matched

end Swarm.BBFM7.LargeShiftCellMatch

#print axioms Swarm.BBFM7.LargeShiftCellMatch.«matches»
