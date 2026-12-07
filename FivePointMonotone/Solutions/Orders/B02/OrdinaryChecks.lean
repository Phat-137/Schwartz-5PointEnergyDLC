import FivePointMonotone.Solutions.Orders.B02.Ordinary.FixedChecks
import FivePointMonotone.Solutions.Orders.B02.Ordinary.FreeChecks
import FivePointMonotone.Solutions.Orders.B02.PlainChecks

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

theorem complete : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    w.model.geometry = true → w.model.strong = none → PositiveResidual w := by
  intro ws hs w hw ht hg hq
  cases e : w.model.fixed.isSome with
  | false => exact freeComplete ws hs w hw ht hg hq e
  | true => exact fixedComplete ws hs w hw ht hg hq e

/-- Only witnesses using the extra slack variable remain. -/
def Strengthened : Prop :=
  ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    w.model.geometry = true → ∀ q, w.model.strong = some q → PositiveResidual w

theorem reduced : Residuals ↔ Strengthened := by
  refine ⟨fun h ws hs w hw _ _ _ _ => h ws hs w hw,?_⟩
  intro h
  apply Fast.reduced.mpr
  intro ws hs w hw ht hg
  cases e : w.model.strong with
  | none => exact complete ws hs w hw ht hg e
  | some q => exact h ws hs w hw ht hg q e

end FivePointMonotone.Solutions.Orders.Batches.Ordinary
