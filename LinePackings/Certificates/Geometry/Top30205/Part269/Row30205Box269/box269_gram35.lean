module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

/-! # Gram and frame checks on coherence interval 269
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box269_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box269_gram33_right.bind (run signs 32 0xa28787a6a28676b572b5b2658265a89487b365b386736582a872a9b098b086b0b680ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265325450838673b06370638653765380536582906250626052a05154318230312085b632b6b28676b365b360b3))).map Grid.toRows)
private def box269_gram35_run0 : Option (Grid 12) := box269_gram35_run0Rows.map Grid.ofRows
private theorem box269_gram35_run0_eq : (box269_gram33_right.bind (run signs 32 0xa28787a6a28676b572b5b2658265a89487b365b386736582a872a9b098b086b0b680ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265325450838673b06370638653765380536582906250626052a05154318230312085b632b6b28676b365b360b3)) = box269_gram35_run0 := by decide +kernel

private def box269_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box269_gram35_run0.bind (run signs 21 0xa28787a6a28676b572b5b2658265a89487b365b386736582a872a9b098b086b0b680ba708530823053b7))).map Grid.toRows)
private def box269_gram35_run32 : Option (Grid 12) := box269_gram35_run32Rows.map Grid.ofRows
private theorem box269_gram35_run32_eq : (box269_gram35_run0.bind (run signs 21 0xa28787a6a28676b572b5b2658265a89487b365b386736582a872a9b098b086b0b680ba708530823053b7)) = box269_gram35_run32 := by decide +kernel

private theorem box269_gram35_run : box269_gram33_right.bind (run signs 53 0xa28787a6a28676b572b5b2658265a89487b365b386736582a872a9b098b086b0b680ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265325450838673b06370638653765380536582906250626052a05154318230312085b632b6b28676b365b360b3) = box269_gram35_run32 :=
  run_from_eq signs 32 21 0xa28787a6a28676b572b5b2658265a89487b365b386736582a872a9b098b086b0b680ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265325450838673b06370638653765380536582906250626052a05154318230312085b632b6b28676b365b360b3 box269_gram35_run0_eq (box269_gram35_run32_eq)

def box269_gram35 : Tree 12 := .close 53 0xa28787a6a28676b572b5b2658265a89487b365b386736582a872a9b098b086b0b680ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265325450838673b06370638653765380536582906250626052a05154318230312085b632b6b28676b365b360b3
theorem box269_gram35_checked : box269_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds269) box269_gram33_right = true :=
  Tree.checkToFrom_close_eq box269_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
