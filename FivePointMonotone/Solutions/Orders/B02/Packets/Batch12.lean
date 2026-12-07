import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch12
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free12
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed12
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch12

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch12 : Part batch12Witnesses 116 312 :=
  join Fast.part12 Ordinary.free12 Ordinary.fixed12 Reinforced.part12
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
