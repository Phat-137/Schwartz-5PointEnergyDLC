import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch02
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free02
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed02
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch02

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch02 : Part batch02Witnesses 114 503 :=
  join Fast.part02 Ordinary.free02 Ordinary.fixed02 Reinforced.part02
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
