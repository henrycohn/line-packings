module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27789_14_start : Option (Grid 12) := box27789_14_startRows.map Grid.ofRows
private theorem box27789_14_start_eq : (some (angleStart row27789Pattern row27789Cuts (208959985835573, 209329421742506))) = box27789_14_start := by decide +kernel

private def box27789_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_14_start.bind (run row27789Orientation.signs 17 0xa395b18495a3a953915384b1b741503164b953a961b8a39581b497a4b184a953b481))).map Grid.toRows)
private def box27789_14_gram0_run0 : Option (Grid 12) := box27789_14_gram0_run0Rows.map Grid.ofRows
private theorem box27789_14_gram0_run0_eq : (box27789_14_start.bind (run row27789Orientation.signs 17 0xa395b18495a3a953915384b1b741503164b953a961b8a39581b497a4b184a953b481)) = box27789_14_gram0_run0 := by decide +kernel

private theorem box27789_14_gram0_run : box27789_14_start.bind (run row27789Orientation.signs 17 0xa395b18495a3a953915384b1b741503164b953a961b8a39581b497a4b184a953b481) = box27789_14_gram0_run0 :=
  box27789_14_gram0_run0_eq

private def box27789_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_14_gram0_run0 0 0 1 10 (121920833612173) false).map Grid.toRows)
private def box27789_14_gram0_left : Option (Grid 12) := box27789_14_gram0_leftRows.map Grid.ofRows
private theorem box27789_14_gram0_left_eq : splitChild? row27789Orientation.signs box27789_14_gram0_run0 0 0 1 10 (121920833612173) false = box27789_14_gram0_left := by decide +kernel

private def box27789_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_14_gram0_run0 0 0 1 10 (121920833612173) true).map Grid.toRows)
private def box27789_14_gram0_right : Option (Grid 12) := box27789_14_gram0_rightRows.map Grid.ofRows
private theorem box27789_14_gram0_right_eq : splitChild? row27789Orientation.signs box27789_14_gram0_run0 0 0 1 10 (121920833612173) true = box27789_14_gram0_right := by decide +kernel

private def box27789_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_14_gram0_left.bind (run row27789Orientation.signs 30 0x706276b1b7a1ba51b751ba4161b96198b1a571a4a1947094b184608384b197a18091ba4198419031403143b8b3a5b1a591a54395a19591a454a1ba41))).map Grid.toRows)
private def box27789_14_gram1_run0 : Option (Grid 12) := box27789_14_gram1_run0Rows.map Grid.ofRows
private theorem box27789_14_gram1_run0_eq : (box27789_14_gram0_left.bind (run row27789Orientation.signs 30 0x706276b1b7a1ba51b751ba4161b96198b1a571a4a1947094b184608384b197a18091ba4198419031403143b8b3a5b1a591a54395a19591a454a1ba41)) = box27789_14_gram1_run0 := by decide +kernel

private theorem box27789_14_gram1_run : box27789_14_gram0_left.bind (run row27789Orientation.signs 30 0x706276b1b7a1ba51b751ba4161b96198b1a571a4a1947094b184608384b197a18091ba4198419031403143b8b3a5b1a591a54395a19591a454a1ba41) = box27789_14_gram1_run0 :=
  box27789_14_gram1_run0_eq

def box27789_14_gram1 : Tree 12 := .close 30 0x706276b1b7a1ba51b751ba4161b96198b1a571a4a1947094b184608384b197a18091ba4198419031403143b8b3a5b1a591a54395a19591a454a1ba41
private theorem box27789_14_gram1_checked : box27789_14_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box27789_14_gram1_run (by decide +kernel)

private def box27789_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_14_gram0_right.bind (run row27789Orientation.signs 7 0x71a4a18498b1a6b9b3a991a3ba81))).map Grid.toRows)
private def box27789_14_gram2_run0 : Option (Grid 12) := box27789_14_gram2_run0Rows.map Grid.ofRows
private theorem box27789_14_gram2_run0_eq : (box27789_14_gram0_right.bind (run row27789Orientation.signs 7 0x71a4a18498b1a6b9b3a991a3ba81)) = box27789_14_gram2_run0 := by decide +kernel

private theorem box27789_14_gram2_run : box27789_14_gram0_right.bind (run row27789Orientation.signs 7 0x71a4a18498b1a6b9b3a991a3ba81) = box27789_14_gram2_run0 :=
  box27789_14_gram2_run0_eq

private def box27789_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_14_gram2_run0 0 0 1 10 (154331747447865) false).map Grid.toRows)
private def box27789_14_gram2_left : Option (Grid 12) := box27789_14_gram2_leftRows.map Grid.ofRows
private theorem box27789_14_gram2_left_eq : splitChild? row27789Orientation.signs box27789_14_gram2_run0 0 0 1 10 (154331747447865) false = box27789_14_gram2_left := by decide +kernel

private def box27789_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_14_gram2_run0 0 0 1 10 (154331747447865) true).map Grid.toRows)
private def box27789_14_gram2_right : Option (Grid 12) := box27789_14_gram2_rightRows.map Grid.ofRows
private theorem box27789_14_gram2_right_eq : splitChild? row27789Orientation.signs box27789_14_gram2_run0 0 0 1 10 (154331747447865) true = box27789_14_gram2_right := by decide +kernel

private def box27789_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_14_gram2_left.bind (run row27789Orientation.signs 7 0xa693984163b9b3a591a571a4ba41))).map Grid.toRows)
private def box27789_14_gram3_run0 : Option (Grid 12) := box27789_14_gram3_run0Rows.map Grid.ofRows
private theorem box27789_14_gram3_run0_eq : (box27789_14_gram2_left.bind (run row27789Orientation.signs 7 0xa693984163b9b3a591a571a4ba41)) = box27789_14_gram3_run0 := by decide +kernel

private theorem box27789_14_gram3_run : box27789_14_gram2_left.bind (run row27789Orientation.signs 7 0xa693984163b9b3a591a571a4ba41) = box27789_14_gram3_run0 :=
  box27789_14_gram3_run0_eq

private def box27789_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_14_gram3_run0 0 0 1 10 (138126290530019) false).map Grid.toRows)
private def box27789_14_gram3_left : Option (Grid 12) := box27789_14_gram3_leftRows.map Grid.ofRows
private theorem box27789_14_gram3_left_eq : splitChild? row27789Orientation.signs box27789_14_gram3_run0 0 0 1 10 (138126290530019) false = box27789_14_gram3_left := by decide +kernel

private def box27789_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_14_gram3_run0 0 0 1 10 (138126290530019) true).map Grid.toRows)
private def box27789_14_gram3_right : Option (Grid 12) := box27789_14_gram3_rightRows.map Grid.ofRows
private theorem box27789_14_gram3_right_eq : splitChild? row27789Orientation.signs box27789_14_gram3_run0 0 0 1 10 (138126290530019) true = box27789_14_gram3_right := by decide +kernel

private def box27789_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_14_gram3_left.bind (run row27789Orientation.signs 31 0x861061a980b6b09660a3a693607276b1a091b781b741b04190317031403163b961b961a96198b3a591a57395439571a497a187a154a173a143a1ba41a031))).map Grid.toRows)
private def box27789_14_gram4_run0 : Option (Grid 12) := box27789_14_gram4_run0Rows.map Grid.ofRows
private theorem box27789_14_gram4_run0_eq : (box27789_14_gram3_left.bind (run row27789Orientation.signs 31 0x861061a980b6b09660a3a693607276b1a091b781b741b04190317031403163b961b961a96198b3a591a57395439571a497a187a154a173a143a1ba41a031)) = box27789_14_gram4_run0 := by decide +kernel

private theorem box27789_14_gram4_run : box27789_14_gram3_left.bind (run row27789Orientation.signs 31 0x861061a980b6b09660a3a693607276b1a091b781b741b04190317031403163b961b961a96198b3a591a57395439571a497a187a154a173a143a1ba41a031) = box27789_14_gram4_run0 :=
  box27789_14_gram4_run0_eq

def box27789_14_gram4 : Tree 12 := .close 31 0x861061a980b6b09660a3a693607276b1a091b781b741b04190317031403163b961b961a96198b3a591a57395439571a497a187a154a173a143a1ba41a031
private theorem box27789_14_gram4_checked : box27789_14_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27789_14_gram4_run (by decide +kernel)

private def box27789_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_14_gram3_right.bind (run row27789Orientation.signs 27 0x809698a560848063607276b180b1b7a1b0917051b74185415041b0319031403163b961b9b3a9b1a5439575a471a491a354a143a1ba81))).map Grid.toRows)
private def box27789_14_gram5_run0 : Option (Grid 12) := box27789_14_gram5_run0Rows.map Grid.ofRows
private theorem box27789_14_gram5_run0_eq : (box27789_14_gram3_right.bind (run row27789Orientation.signs 27 0x809698a560848063607276b180b1b7a1b0917051b74185415041b0319031403163b961b9b3a9b1a5439575a471a491a354a143a1ba81)) = box27789_14_gram5_run0 := by decide +kernel

private theorem box27789_14_gram5_run : box27789_14_gram3_right.bind (run row27789Orientation.signs 27 0x809698a560848063607276b180b1b7a1b0917051b74185415041b0319031403163b961b9b3a9b1a5439575a471a491a354a143a1ba81) = box27789_14_gram5_run0 :=
  box27789_14_gram5_run0_eq

def box27789_14_gram5 : Tree 12 := .close 27 0x809698a560848063607276b180b1b7a1b0917051b74185415041b0319031403163b961b9b3a9b1a5439575a471a491a354a143a1ba81
private theorem box27789_14_gram5_checked : box27789_14_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27789_14_gram5_run (by decide +kernel)

def box27789_14_gram3 : Tree 12 := .split 7 0xa693984163b9b3a591a571a4ba41 1 10 (138126290530019) box27789_14_gram4 box27789_14_gram5
private theorem box27789_14_gram3_checked : box27789_14_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27789_14_gram3_run box27789_14_gram3_left_eq box27789_14_gram3_right_eq box27789_14_gram4_checked box27789_14_gram5_checked

private def box27789_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_14_gram2_right.bind (run row27789Orientation.signs 25 0x10636143607276b143b170b1b7a143a1b0916481ba51b031903163b961b9b3a9b7a8b3a8a1b5b1a571a491a387a1ba81ba51))).map Grid.toRows)
private def box27789_14_gram6_run0 : Option (Grid 12) := box27789_14_gram6_run0Rows.map Grid.ofRows
private theorem box27789_14_gram6_run0_eq : (box27789_14_gram2_right.bind (run row27789Orientation.signs 25 0x10636143607276b143b170b1b7a143a1b0916481ba51b031903163b961b9b3a9b7a8b3a8a1b5b1a571a491a387a1ba81ba51)) = box27789_14_gram6_run0 := by decide +kernel

private theorem box27789_14_gram6_run : box27789_14_gram2_right.bind (run row27789Orientation.signs 25 0x10636143607276b143b170b1b7a143a1b0916481ba51b031903163b961b9b3a9b7a8b3a8a1b5b1a571a491a387a1ba81ba51) = box27789_14_gram6_run0 :=
  box27789_14_gram6_run0_eq

def box27789_14_gram6 : Tree 12 := .close 25 0x10636143607276b143b170b1b7a143a1b0916481ba51b031903163b961b9b3a9b7a8b3a8a1b5b1a571a491a387a1ba81ba51
private theorem box27789_14_gram6_checked : box27789_14_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box27789_14_gram6_run (by decide +kernel)

def box27789_14_gram2 : Tree 12 := .split 7 0x71a4a18498b1a6b9b3a991a3ba81 1 10 (154331747447865) box27789_14_gram3 box27789_14_gram6
private theorem box27789_14_gram2_checked : box27789_14_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_14_gram2_run box27789_14_gram2_left_eq box27789_14_gram2_right_eq box27789_14_gram3_checked box27789_14_gram6_checked

def box27789_14_gram0 : Tree 12 := .split 17 0xa395b18495a3a953915384b1b741503164b953a961b8a39581b497a4b184a953b481 1 10 (121920833612173) box27789_14_gram1 box27789_14_gram2
private theorem box27789_14_gram0_checked : box27789_14_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_14_start = true :=
  Tree.checkToFrom_split_eq box27789_14_gram0_run box27789_14_gram0_left_eq box27789_14_gram0_right_eq box27789_14_gram1_checked box27789_14_gram2_checked

def box27789_14 : CoherenceTree 12 := .box box27789_14_gram0

theorem box27789_14_checked : box27789_14.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27789_14_gram0)
    box27789_14_start_eq box27789_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
