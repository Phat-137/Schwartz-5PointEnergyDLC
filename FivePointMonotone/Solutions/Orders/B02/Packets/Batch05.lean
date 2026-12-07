import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch05
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free05
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed05
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Batch05

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem batch05 : Part batch05Witnesses 115 685 :=
  join Fast.part05 Ordinary.free05 Ordinary.fixed05 Reinforced.part05
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches.Packets
