import FivePointMonotone.Solutions.Orders.B02.Reinforced.Example04
import FivePointMonotone.Verification.TaskAudit

namespace FivePointMonotone.Solutions.Orders.Batches
open FivePointMonotone.OrderCertificate

def StrongExample : Prop := PositiveResidual batch04Witnesses[4]!
#audit_task strengthened04 : StrongExample

end FivePointMonotone.Solutions.Orders.Batches
