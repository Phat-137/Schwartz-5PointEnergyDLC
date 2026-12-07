import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch08
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free08
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed08
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch08

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch08 : Part batch08Witnesses 115 343 :=
  join Fast.part08 Ordinary.free08 Ordinary.fixed08 Reinforced.part08
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
