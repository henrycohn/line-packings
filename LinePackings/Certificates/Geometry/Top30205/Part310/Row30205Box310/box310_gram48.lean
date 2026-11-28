module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

/-! # Gram and frame checks on coherence interval 310
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box310_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box310_gram47_left.bind (run signs 10 0x5083867385b753b732b687b376b365b360b3b083))).map Grid.toRows)
private def box310_gram48_run0 : Option (Grid 12) := box310_gram48_run0Rows.map Grid.ofRows
private theorem box310_gram48_run0_eq : (box310_gram47_left.bind (run signs 10 0x5083867385b753b732b687b376b365b360b3b083)) = box310_gram48_run0 := by decide +kernel

private theorem box310_gram48_run : box310_gram47_left.bind (run signs 10 0x5083867385b753b732b687b376b365b360b3b083) = box310_gram48_run0 :=
  box310_gram48_run0_eq

private def box310_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? signs box310_gram48_run0 0 0 6 11 (35917277210853) false).map Grid.toRows)
private def box310_gram48_left : Option (Grid 12) := box310_gram48_leftRows.map Grid.ofRows
private theorem box310_gram48_left_eq : splitChild? signs box310_gram48_run0 0 0 6 11 (35917277210853) false = box310_gram48_left := by decide +kernel

private def box310_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? signs box310_gram48_run0 0 0 6 11 (35917277210853) true).map Grid.toRows)
private def box310_gram48_right : Option (Grid 12) := box310_gram48_rightRows.map Grid.ofRows
private theorem box310_gram48_right_eq : splitChild? signs box310_gram48_run0 0 0 6 11 (35917277210853) true = box310_gram48_right := by decide +kernel

private def box310_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box310_gram48_left.bind (run signs 6 0xb09660b2905295b6b2966582))).map Grid.toRows)
private def box310_gram49_run0 : Option (Grid 12) := box310_gram49_run0Rows.map Grid.ofRows
private theorem box310_gram49_run0_eq : (box310_gram48_left.bind (run signs 6 0xb09660b2905295b6b2966582)) = box310_gram49_run0 := by decide +kernel

private theorem box310_gram49_run : box310_gram48_left.bind (run signs 6 0xb09660b2905295b6b2966582) = box310_gram49_run0 :=
  box310_gram49_run0_eq

def box310_gram49 : Tree 12 := .close 6 0xb09660b2905295b6b2966582
private theorem box310_gram49_checked : box310_gram49.checkToFrom signs ((TwelveFrame.finish placements) bounds310) box310_gram48_left = true :=
  Tree.checkToFrom_close_eq box310_gram49_run (by decide +kernel)

private def box310_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box310_gram48_right.bind (run signs 21 0x60b88673b06386538053658250626052823085b632b6b2868265326576b365b360b38673765365828230))).map Grid.toRows)
private def box310_gram50_run0 : Option (Grid 12) := box310_gram50_run0Rows.map Grid.ofRows
private theorem box310_gram50_run0_eq : (box310_gram48_right.bind (run signs 21 0x60b88673b06386538053658250626052823085b632b6b2868265326576b365b360b38673765365828230)) = box310_gram50_run0 := by decide +kernel

private theorem box310_gram50_run : box310_gram48_right.bind (run signs 21 0x60b88673b06386538053658250626052823085b632b6b2868265326576b365b360b38673765365828230) = box310_gram50_run0 :=
  box310_gram50_run0_eq

def box310_gram50 : Tree 12 := .close 21 0x60b88673b06386538053658250626052823085b632b6b2868265326576b365b360b38673765365828230
private theorem box310_gram50_checked : box310_gram50.checkToFrom signs ((TwelveFrame.finish placements) bounds310) box310_gram48_right = true :=
  Tree.checkToFrom_close_eq box310_gram50_run (by decide +kernel)

def box310_gram48 : Tree 12 := .split 10 0x5083867385b753b732b687b376b365b360b3b083 6 11 (35917277210853) box310_gram49 box310_gram50
theorem box310_gram48_checked : box310_gram48.checkToFrom signs ((TwelveFrame.finish placements) bounds310) box310_gram47_left = true :=
  Tree.checkToFrom_split_eq box310_gram48_run box310_gram48_left_eq box310_gram48_right_eq box310_gram49_checked box310_gram50_checked

end LinePackings.Certificates.Geometry.Top30205
