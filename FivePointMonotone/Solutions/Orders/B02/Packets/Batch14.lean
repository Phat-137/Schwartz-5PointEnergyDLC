import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch14
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free14
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed14
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch14

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch14 : Part batch14Witnesses 114 554 :=
  join Fast.part14 Ordinary.free14 Ordinary.fixed14 Reinforced.part14
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
