import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch13
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free13
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed13
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch13

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch13 : Part batch13Witnesses 117 240 :=
  join Fast.part13 Ordinary.free13 Ordinary.fixed13 Reinforced.part13
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
