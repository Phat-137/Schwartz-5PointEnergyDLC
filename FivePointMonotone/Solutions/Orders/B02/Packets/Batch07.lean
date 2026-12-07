import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch07
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free07
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed07
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch07

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch07 : Part batch07Witnesses 116 245 :=
  join Fast.part07 Ordinary.free07 Ordinary.fixed07 Reinforced.part07
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
