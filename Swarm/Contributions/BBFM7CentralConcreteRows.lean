import Swarm.Contributions.BBFM7CentralConcreteAssembly
import Swarm.Contributions.BBFM7CentralWitness256
import Swarm.Contributions.BBFM7CentralWitness272
import Swarm.Contributions.BBFM7CentralWitness288
import Swarm.Contributions.BBFM7CentralWitness304
import Swarm.Contributions.BBFM7CentralWitness320
import Swarm.Contributions.BBFM7CentralWitness336
import Swarm.Contributions.BBFM7CentralWitness352
import Swarm.Contributions.BBFM7CentralWitness368
import Swarm.Contributions.BBFM7CentralWitness384
import Swarm.Contributions.BBFM7CentralWitness400
import Swarm.Contributions.BBFM7CentralWitness416
import Swarm.Contributions.BBFM7CentralWitness432
import Swarm.Contributions.BBFM7CentralWitness448
import Swarm.Contributions.BBFM7CentralWitness464
import Swarm.Contributions.BBFM7CentralWitness480
import Swarm.Contributions.BBFM7CentralWitness496

open Swarm.BBFM7.CentralWitnessData

namespace Swarm.BBFM7.CentralConcreteBand

def allRows : List (List Witness) := [
  row256, row257, row258, row259, row260, row261, row262, row263, row264, row265, row266, row267, row268, row269, row270, row271,
  row272, row273, row274, row275, row276, row277, row278, row279, row280, row281, row282, row283, row284, row285, row286, row287,
  row288, row289, row290, row291, row292, row293, row294, row295, row296, row297, row298, row299, row300, row301, row302, row303,
  row304, row305, row306, row307, row308, row309, row310, row311, row312, row313, row314, row315, row316, row317, row318, row319,
  row320, row321, row322, row323, row324, row325, row326, row327, row328, row329, row330, row331, row332, row333, row334, row335,
  row336, row337, row338, row339, row340, row341, row342, row343, row344, row345, row346, row347, row348, row349, row350, row351,
  row352, row353, row354, row355, row356, row357, row358, row359, row360, row361, row362, row363, row364, row365, row366, row367,
  row368, row369, row370, row371, row372, row373, row374, row375, row376, row377, row378, row379, row380, row381, row382, row383,
  row384, row385, row386, row387, row388, row389, row390, row391, row392, row393, row394, row395, row396, row397, row398, row399,
  row400, row401, row402, row403, row404, row405, row406, row407, row408, row409, row410, row411, row412, row413, row414, row415,
  row416, row417, row418, row419, row420, row421, row422, row423, row424, row425, row426, row427, row428, row429, row430, row431,
  row432, row433, row434, row435, row436, row437, row438, row439, row440, row441, row442, row443, row444, row445, row446, row447,
  row448, row449, row450, row451, row452, row453, row454, row455, row456, row457, row458, row459, row460, row461, row462, row463,
  row464, row465, row466, row467, row468, row469, row470, row471, row472, row473, row474, row475, row476, row477, row478, row479,
  row480, row481, row482, row483, row484, row485, row486, row487, row488, row489, row490, row491, row492, row493, row494, row495,
  row496, row497, row498, row499, row500, row501, row502, row503, row504, row505, row506, row507, row508, row509, row510, row511
]

def concreteRow (M : ℕ) : List Witness := allRows.getD (M-256) []


end Swarm.BBFM7.CentralConcreteBand
