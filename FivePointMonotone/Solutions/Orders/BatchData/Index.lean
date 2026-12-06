import FivePointMonotone.Solutions.Orders.BatchData.Quote

namespace FivePointMonotone.Solutions.Orders

open FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def candidateList : List RankOrder :=
  orderIndexData% (include_str "../../../../Tasks/Data/order_keys.json")

end FivePointMonotone.Solutions.Orders
