import FivePointMonotone.Solutions.Orders.B02.Packed

namespace FivePointMonotone.Solutions.Orders.Batches
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 48000
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- A fixed witness with the strengthened distance constraints and the slack axis. -/
theorem strengthened04 : PositiveResidual batch04Witnesses[4]! := by
  apply Planes.positive (js := [100]) (by decide +kernel) (by decide +kernel)
  · exact Packed.checked (b := 48) (by decide +kernel) (by decide +kernel)
  · decide +kernel

end FivePointMonotone.Solutions.Orders.Batches
