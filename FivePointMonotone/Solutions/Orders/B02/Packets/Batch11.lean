import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch11
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free11
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed11
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch11

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch11 : Part batch11Witnesses 115 347 :=
  join Fast.part11 Ordinary.free11 Ordinary.fixed11 Reinforced.part11
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
