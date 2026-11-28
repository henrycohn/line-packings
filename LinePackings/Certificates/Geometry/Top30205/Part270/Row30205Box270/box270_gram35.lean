module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part270.Row30205Box270.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part270.Row30205Box270.Bounds

/-! # Gram and frame checks on coherence interval 270
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box270_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box270_gram33_right.bind (run signs 32 0xa28787a6a28676b572b5b2658265a89487b365b38673b65386536582a872a9b098b0ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265326550838673b063706386537653658290625062605290b1823085b632b6b2868265325476b365b360b3))).map Grid.toRows)
private def box270_gram35_run0 : Option (Grid 12) := box270_gram35_run0Rows.map Grid.ofRows
private theorem box270_gram35_run0_eq : (box270_gram33_right.bind (run signs 32 0xa28787a6a28676b572b5b2658265a89487b365b38673b65386536582a872a9b098b0ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265326550838673b063706386537653658290625062605290b1823085b632b6b2868265325476b365b360b3)) = box270_gram35_run0 := by decide +kernel

private def box270_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box270_gram35_run0.bind (run signs 20 0xa28787a6a28676b572b5b2658265a89487b365b38673b65386536582a872a9b098b0ba7085308230))).map Grid.toRows)
private def box270_gram35_run32 : Option (Grid 12) := box270_gram35_run32Rows.map Grid.ofRows
private theorem box270_gram35_run32_eq : (box270_gram35_run0.bind (run signs 20 0xa28787a6a28676b572b5b2658265a89487b365b38673b65386536582a872a9b098b0ba7085308230)) = box270_gram35_run32 := by decide +kernel

private theorem box270_gram35_run : box270_gram33_right.bind (run signs 52 0xa28787a6a28676b572b5b2658265a89487b365b38673b65386536582a872a9b098b0ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265326550838673b063706386537653658290625062605290b1823085b632b6b2868265325476b365b360b3) = box270_gram35_run32 :=
  run_from_eq signs 32 20 0xa28787a6a28676b572b5b2658265a89487b365b38673b65386536582a872a9b098b0ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265326550838673b063706386537653658290625062605290b1823085b632b6b2868265325476b365b360b3 box270_gram35_run0_eq (box270_gram35_run32_eq)

def box270_gram35 : Tree 12 := .close 52 0xa28787a6a28676b572b5b2658265a89487b365b38673b65386536582a872a9b098b0ba708530823053b785b632b6a0b6b286a28676b572b5b365b2658265326550838673b063706386537653658290625062605290b1823085b632b6b2868265325476b365b360b3
theorem box270_gram35_checked : box270_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds270) box270_gram33_right = true :=
  Tree.checkToFrom_close_eq box270_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
