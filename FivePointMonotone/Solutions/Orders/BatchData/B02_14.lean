import FivePointMonotone.Solutions.Orders.BatchData.Quote

namespace FivePointMonotone.Solutions.Orders

open FivePointMonotone

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch14Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../../Tasks/B02-14.json")

end FivePointMonotone.Solutions.Orders
