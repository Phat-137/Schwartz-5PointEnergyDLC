import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch01
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free01
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed01
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch01

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch01 : Part batch01Witnesses 113 1124 :=
  join Fast.part01 Ordinary.free01 Ordinary.fixed01 Reinforced.part01
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
