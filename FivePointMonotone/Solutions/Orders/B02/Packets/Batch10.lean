import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch10
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free10
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed10
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch10

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch10 : Part batch10Witnesses 117 955 :=
  join Fast.part10 Ordinary.free10 Ordinary.fixed10 Reinforced.part10
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
