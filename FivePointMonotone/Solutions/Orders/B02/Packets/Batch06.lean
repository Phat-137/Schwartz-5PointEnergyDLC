import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch06
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free06
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed06
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch06

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch06 : Part batch06Witnesses 114 430 :=
  join Fast.part06 Ordinary.free06 Ordinary.fixed06 Reinforced.part06
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
