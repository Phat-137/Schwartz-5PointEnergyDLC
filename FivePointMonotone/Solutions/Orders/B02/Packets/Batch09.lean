import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch09
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free09
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed09
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch09

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch09 : Part batch09Witnesses 114 1089 :=
  join Fast.part09 Ordinary.free09 Ordinary.fixed09 Reinforced.part09
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
