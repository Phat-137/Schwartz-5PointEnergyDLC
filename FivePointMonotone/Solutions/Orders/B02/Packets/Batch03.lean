import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch03
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free03
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed03
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch03

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch03 : Part batch03Witnesses 117 2817 :=
  join Fast.part03 Ordinary.free03 Ordinary.fixed03 Reinforced.part03
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
