module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part265.Row30205Box265.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part265.Row30205Box265.Bounds

/-! # Gram and frame checks on coherence interval 265
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box265_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box265_gram29_left.bind (run signs 32 0x20b772b5b2757063765370b260b2658272b0b270823085b682b632b6b29672b53285708386737063765360b26582b0628062821085b692b682b681b621b6b296b286b17576b38673765371536153658282303120))).map Grid.toRows)
private def box265_gram30_run0 : Option (Grid 12) := box265_gram30_run0Rows.map Grid.ofRows
private theorem box265_gram30_run0_eq : (box265_gram29_left.bind (run signs 32 0x20b772b5b2757063765370b260b2658272b0b270823085b682b632b6b29672b53285708386737063765360b26582b0628062821085b692b682b681b621b6b296b286b17576b38673765371536153658282303120)) = box265_gram30_run0 := by decide +kernel

private def box265_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box265_gram30_run0.bind (run signs 10 0x20b772b5b2757063765370b260b2658272b0b270))).map Grid.toRows)
private def box265_gram30_run32 : Option (Grid 12) := box265_gram30_run32Rows.map Grid.ofRows
private theorem box265_gram30_run32_eq : (box265_gram30_run0.bind (run signs 10 0x20b772b5b2757063765370b260b2658272b0b270)) = box265_gram30_run32 := by decide +kernel

private theorem box265_gram30_run : box265_gram29_left.bind (run signs 42 0x20b772b5b2757063765370b260b2658272b0b270823085b682b632b6b29672b53285708386737063765360b26582b0628062821085b692b682b681b621b6b296b286b17576b38673765371536153658282303120) = box265_gram30_run32 :=
  run_from_eq signs 32 10 0x20b772b5b2757063765370b260b2658272b0b270823085b682b632b6b29672b53285708386737063765360b26582b0628062821085b692b682b681b621b6b296b286b17576b38673765371536153658282303120 box265_gram30_run0_eq (box265_gram30_run32_eq)

def box265_gram30 : Tree 12 := .close 42 0x20b772b5b2757063765370b260b2658272b0b270823085b682b632b6b29672b53285708386737063765360b26582b0628062821085b692b682b681b621b6b296b286b17576b38673765371536153658282303120
theorem box265_gram30_checked : box265_gram30.checkToFrom signs ((TwelveFrame.finish placements) bounds265) box265_gram29_left = true :=
  Tree.checkToFrom_close_eq box265_gram30_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
