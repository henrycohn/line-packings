module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

/-! # Gram and frame checks on coherence interval 292
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box292_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box292_gram42_right.bind (run signs 32 0x605260516531312061b953b72196b365b1653165918432545493508391536153658254313120821042b961b943b898b685b632b681b6b4962196b286b465b165918498548254325454938673865364b942b961b998b695b685b693b681b6b286b16576b365b3))).map Grid.toRows)
private def box292_gram44_run0 : Option (Grid 12) := box292_gram44_run0Rows.map Grid.ofRows
private theorem box292_gram44_run0_eq : (box292_gram42_right.bind (run signs 32 0x605260516531312061b953b72196b365b1653165918432545493508391536153658254313120821042b961b943b898b685b632b681b6b4962196b286b465b165918498548254325454938673865364b942b961b998b695b685b693b681b6b286b16576b365b3)) = box292_gram44_run0 := by decide +kernel

private def box292_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box292_gram44_run0.bind (run signs 19 0x605260516531312061b953b72196b365b1653165918432545493508391536153658254313120))).map Grid.toRows)
private def box292_gram44_run32 : Option (Grid 12) := box292_gram44_run32Rows.map Grid.ofRows
private theorem box292_gram44_run32_eq : (box292_gram44_run0.bind (run signs 19 0x605260516531312061b953b72196b365b1653165918432545493508391536153658254313120)) = box292_gram44_run32 := by decide +kernel

private theorem box292_gram44_run : box292_gram42_right.bind (run signs 51 0x605260516531312061b953b72196b365b1653165918432545493508391536153658254313120821042b961b943b898b685b632b681b6b4962196b286b465b165918498548254325454938673865364b942b961b998b695b685b693b681b6b286b16576b365b3) = box292_gram44_run32 :=
  run_from_eq signs 32 19 0x605260516531312061b953b72196b365b1653165918432545493508391536153658254313120821042b961b943b898b685b632b681b6b4962196b286b465b165918498548254325454938673865364b942b961b998b695b685b693b681b6b286b16576b365b3 box292_gram44_run0_eq (box292_gram44_run32_eq)

def box292_gram44 : Tree 12 := .close 51 0x605260516531312061b953b72196b365b1653165918432545493508391536153658254313120821042b961b943b898b685b632b681b6b4962196b286b465b165918498548254325454938673865364b942b961b998b695b685b693b681b6b286b16576b365b3
theorem box292_gram44_checked : box292_gram44.checkToFrom signs ((TwelveFrame.finish placements) bounds292) box292_gram42_right = true :=
  Tree.checkToFrom_close_eq box292_gram44_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
