module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

/-! # Gram checks for row 27719 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram33_right.bind (run row27719Orientation.signs 7 0x82b6b165b065b261506164512160))).map Grid.toRows)
private def box27719_13_gram45_run0 : Option (Grid 12) := box27719_13_gram45_run0Rows.map Grid.ofRows
private theorem box27719_13_gram45_run0_eq : (box27719_13_gram33_right.bind (run row27719Orientation.signs 7 0x82b6b165b065b261506164512160)) = box27719_13_gram45_run0 := by decide +kernel

private theorem box27719_13_gram45_run : box27719_13_gram33_right.bind (run row27719Orientation.signs 7 0x82b6b165b065b261506164512160) = box27719_13_gram45_run0 :=
  box27719_13_gram45_run0_eq

private def box27719_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram45_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27719_13_gram45_left : Option (Grid 12) := box27719_13_gram45_leftRows.map Grid.ofRows
private theorem box27719_13_gram45_left_eq : splitChild? row27719Orientation.signs box27719_13_gram45_run0 0 0 0 6 (186300274118917) false = box27719_13_gram45_left := by decide +kernel

private def box27719_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram45_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27719_13_gram45_right : Option (Grid 12) := box27719_13_gram45_rightRows.map Grid.ofRows
private theorem box27719_13_gram45_right_eq : splitChild? row27719Orientation.signs box27719_13_gram45_run0 0 0 0 6 (186300274118917) true = box27719_13_gram45_right := by decide +kernel

private def box27719_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram45_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310))).map Grid.toRows)
private def box27719_13_gram46_run0 : Option (Grid 12) := box27719_13_gram46_run0Rows.map Grid.ofRows
private theorem box27719_13_gram46_run0_eq : (box27719_13_gram45_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310)) = box27719_13_gram46_run0 := by decide +kernel

private theorem box27719_13_gram46_run : box27719_13_gram45_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310) = box27719_13_gram46_run0 :=
  box27719_13_gram46_run0_eq

private def box27719_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram46_run0 0 0 1 6 (98445169169519) false).map Grid.toRows)
private def box27719_13_gram46_left : Option (Grid 12) := box27719_13_gram46_leftRows.map Grid.ofRows
private theorem box27719_13_gram46_left_eq : splitChild? row27719Orientation.signs box27719_13_gram46_run0 0 0 1 6 (98445169169519) false = box27719_13_gram46_left := by decide +kernel

private def box27719_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram46_run0 0 0 1 6 (98445169169519) true).map Grid.toRows)
private def box27719_13_gram46_right : Option (Grid 12) := box27719_13_gram46_rightRows.map Grid.ofRows
private theorem box27719_13_gram46_right_eq : splitChild? row27719Orientation.signs box27719_13_gram46_run0 0 0 1 6 (98445169169519) true = box27719_13_gram46_right := by decide +kernel

private def box27719_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram46_left.bind (run row27719Orientation.signs 8 0x84b1ba6184b9b490b410a186b165b061))).map Grid.toRows)
private def box27719_13_gram47_run0 : Option (Grid 12) := box27719_13_gram47_run0Rows.map Grid.ofRows
private theorem box27719_13_gram47_run0_eq : (box27719_13_gram46_left.bind (run row27719Orientation.signs 8 0x84b1ba6184b9b490b410a186b165b061)) = box27719_13_gram47_run0 := by decide +kernel

private theorem box27719_13_gram47_run : box27719_13_gram46_left.bind (run row27719Orientation.signs 8 0x84b1ba6184b9b490b410a186b165b061) = box27719_13_gram47_run0 :=
  box27719_13_gram47_run0_eq

private def box27719_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram47_run0 0 0 0 6 (174970418260589) false).map Grid.toRows)
private def box27719_13_gram47_left : Option (Grid 12) := box27719_13_gram47_leftRows.map Grid.ofRows
private theorem box27719_13_gram47_left_eq : splitChild? row27719Orientation.signs box27719_13_gram47_run0 0 0 0 6 (174970418260589) false = box27719_13_gram47_left := by decide +kernel

private def box27719_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram47_run0 0 0 0 6 (174970418260589) true).map Grid.toRows)
private def box27719_13_gram47_right : Option (Grid 12) := box27719_13_gram47_rightRows.map Grid.ofRows
private theorem box27719_13_gram47_right_eq : splitChild? row27719Orientation.signs box27719_13_gram47_run0 0 0 0 6 (174970418260589) true = box27719_13_gram47_right := by decide +kernel

private def box27719_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram47_left.bind (run row27719Orientation.signs 9 0x84b1816386b1816386b16481b490b0616310))).map Grid.toRows)
private def box27719_13_gram48_run0 : Option (Grid 12) := box27719_13_gram48_run0Rows.map Grid.ofRows
private theorem box27719_13_gram48_run0_eq : (box27719_13_gram47_left.bind (run row27719Orientation.signs 9 0x84b1816386b1816386b16481b490b0616310)) = box27719_13_gram48_run0 := by decide +kernel

private theorem box27719_13_gram48_run : box27719_13_gram47_left.bind (run row27719Orientation.signs 9 0x84b1816386b1816386b16481b490b0616310) = box27719_13_gram48_run0 :=
  box27719_13_gram48_run0_eq

private def box27719_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram48_run0 0 0 1 6 (87506816759869) false).map Grid.toRows)
private def box27719_13_gram48_left : Option (Grid 12) := box27719_13_gram48_leftRows.map Grid.ofRows
private theorem box27719_13_gram48_left_eq : splitChild? row27719Orientation.signs box27719_13_gram48_run0 0 0 1 6 (87506816759869) false = box27719_13_gram48_left := by decide +kernel

private def box27719_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram48_run0 0 0 1 6 (87506816759869) true).map Grid.toRows)
private def box27719_13_gram48_right : Option (Grid 12) := box27719_13_gram48_rightRows.map Grid.ofRows
private theorem box27719_13_gram48_right_eq : splitChild? row27719Orientation.signs box27719_13_gram48_run0 0 0 1 6 (87506816759869) true = box27719_13_gram48_right := by decide +kernel

private def box27719_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram48_left.bind (run row27719Orientation.signs 32 0xa074a05454a3a46354b243b270b240b2a472b742b04264b142b140b152613261b241b42121b0b490531043b9b7a8b3a842a7a486a386a2b5ba65b165a65386b164b142b140b1b361b2615261b061506121606310))).map Grid.toRows)
private def box27719_13_gram49_run0 : Option (Grid 12) := box27719_13_gram49_run0Rows.map Grid.ofRows
private theorem box27719_13_gram49_run0_eq : (box27719_13_gram48_left.bind (run row27719Orientation.signs 32 0xa074a05454a3a46354b243b270b240b2a472b742b04264b142b140b152613261b241b42121b0b490531043b9b7a8b3a842a7a486a386a2b5ba65b165a65386b164b142b140b1b361b2615261b061506121606310)) = box27719_13_gram49_run0 := by decide +kernel

private def box27719_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram49_run0.bind (run row27719Orientation.signs 10 0xa074a05454a3a46354b243b270b240b2a472b742))).map Grid.toRows)
private def box27719_13_gram49_run32 : Option (Grid 12) := box27719_13_gram49_run32Rows.map Grid.ofRows
private theorem box27719_13_gram49_run32_eq : (box27719_13_gram49_run0.bind (run row27719Orientation.signs 10 0xa074a05454a3a46354b243b270b240b2a472b742)) = box27719_13_gram49_run32 := by decide +kernel

private theorem box27719_13_gram49_run : box27719_13_gram48_left.bind (run row27719Orientation.signs 42 0xa074a05454a3a46354b243b270b240b2a472b742b04264b142b140b152613261b241b42121b0b490531043b9b7a8b3a842a7a486a386a2b5ba65b165a65386b164b142b140b1b361b2615261b061506121606310) = box27719_13_gram49_run32 :=
  run_from_eq row27719Orientation.signs 32 10 0xa074a05454a3a46354b243b270b240b2a472b742b04264b142b140b152613261b241b42121b0b490531043b9b7a8b3a842a7a486a386a2b5ba65b165a65386b164b142b140b1b361b2615261b061506121606310 box27719_13_gram49_run0_eq (box27719_13_gram49_run32_eq)

def box27719_13_gram49 : Tree 12 := .close 42 0xa074a05454a3a46354b243b270b240b2a472b742b04264b142b140b152613261b241b42121b0b490531043b9b7a8b3a842a7a486a386a2b5ba65b165a65386b164b142b140b1b361b2615261b061506121606310
private theorem box27719_13_gram49_checked : box27719_13_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram49_run (by decide +kernel)

private def box27719_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram48_right.bind (run row27719Orientation.signs 14 0xb421b49042a7a486a2b5ba65b165a65364b142b1b2615261b0612160))).map Grid.toRows)
private def box27719_13_gram50_run0 : Option (Grid 12) := box27719_13_gram50_run0Rows.map Grid.ofRows
private theorem box27719_13_gram50_run0_eq : (box27719_13_gram48_right.bind (run row27719Orientation.signs 14 0xb421b49042a7a486a2b5ba65b165a65364b142b1b2615261b0612160)) = box27719_13_gram50_run0 := by decide +kernel

private theorem box27719_13_gram50_run : box27719_13_gram48_right.bind (run row27719Orientation.signs 14 0xb421b49042a7a486a2b5ba65b165a65364b142b1b2615261b0612160) = box27719_13_gram50_run0 :=
  box27719_13_gram50_run0_eq

def box27719_13_gram50 : Tree 12 := .close 14 0xb421b49042a7a486a2b5ba65b165a65364b142b1b2615261b0612160
private theorem box27719_13_gram50_checked : box27719_13_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram50_run (by decide +kernel)

def box27719_13_gram48 : Tree 12 := .split 9 0x84b1816386b1816386b16481b490b0616310 1 6 (87506816759869) box27719_13_gram49 box27719_13_gram50
private theorem box27719_13_gram48_checked : box27719_13_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram48_run box27719_13_gram48_left_eq box27719_13_gram48_right_eq box27719_13_gram49_checked box27719_13_gram50_checked

private def box27719_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram47_right.bind (run row27719Orientation.signs 11 0x84b1a386816386b1816386b164b16481b490b0616310))).map Grid.toRows)
private def box27719_13_gram51_run0 : Option (Grid 12) := box27719_13_gram51_run0Rows.map Grid.ofRows
private theorem box27719_13_gram51_run0_eq : (box27719_13_gram47_right.bind (run row27719Orientation.signs 11 0x84b1a386816386b1816386b164b16481b490b0616310)) = box27719_13_gram51_run0 := by decide +kernel

private theorem box27719_13_gram51_run : box27719_13_gram47_right.bind (run row27719Orientation.signs 11 0x84b1a386816386b1816386b164b16481b490b0616310) = box27719_13_gram51_run0 :=
  box27719_13_gram51_run0_eq

private def box27719_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram51_run0 0 0 1 6 (87506816759869) false).map Grid.toRows)
private def box27719_13_gram51_left : Option (Grid 12) := box27719_13_gram51_leftRows.map Grid.ofRows
private theorem box27719_13_gram51_left_eq : splitChild? row27719Orientation.signs box27719_13_gram51_run0 0 0 1 6 (87506816759869) false = box27719_13_gram51_left := by decide +kernel

private def box27719_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram51_run0 0 0 1 6 (87506816759869) true).map Grid.toRows)
private def box27719_13_gram51_right : Option (Grid 12) := box27719_13_gram51_rightRows.map Grid.ofRows
private theorem box27719_13_gram51_right_eq : splitChild? row27719Orientation.signs box27719_13_gram51_run0 0 0 1 6 (87506816759869) true = box27719_13_gram51_right := by decide +kernel

private def box27719_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram51_left.bind (run row27719Orientation.signs 19 0xb24121b0b49042a7a486a2b5ba65b165a65386b164b140b164815361b2615261b06121606310))).map Grid.toRows)
private def box27719_13_gram52_run0 : Option (Grid 12) := box27719_13_gram52_run0Rows.map Grid.ofRows
private theorem box27719_13_gram52_run0_eq : (box27719_13_gram51_left.bind (run row27719Orientation.signs 19 0xb24121b0b49042a7a486a2b5ba65b165a65386b164b140b164815361b2615261b06121606310)) = box27719_13_gram52_run0 := by decide +kernel

private theorem box27719_13_gram52_run : box27719_13_gram51_left.bind (run row27719Orientation.signs 19 0xb24121b0b49042a7a486a2b5ba65b165a65386b164b140b164815361b2615261b06121606310) = box27719_13_gram52_run0 :=
  box27719_13_gram52_run0_eq

def box27719_13_gram52 : Tree 12 := .close 19 0xb24121b0b49042a7a486a2b5ba65b165a65386b164b140b164815361b2615261b06121606310
private theorem box27719_13_gram52_checked : box27719_13_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram52_run (by decide +kernel)

private def box27719_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram51_right.bind (run row27719Orientation.signs 14 0xb490b42042a7a486a2b5ba65a65386b164815361b2615261b0612160))).map Grid.toRows)
private def box27719_13_gram53_run0 : Option (Grid 12) := box27719_13_gram53_run0Rows.map Grid.ofRows
private theorem box27719_13_gram53_run0_eq : (box27719_13_gram51_right.bind (run row27719Orientation.signs 14 0xb490b42042a7a486a2b5ba65a65386b164815361b2615261b0612160)) = box27719_13_gram53_run0 := by decide +kernel

private theorem box27719_13_gram53_run : box27719_13_gram51_right.bind (run row27719Orientation.signs 14 0xb490b42042a7a486a2b5ba65a65386b164815361b2615261b0612160) = box27719_13_gram53_run0 :=
  box27719_13_gram53_run0_eq

def box27719_13_gram53 : Tree 12 := .close 14 0xb490b42042a7a486a2b5ba65a65386b164815361b2615261b0612160
private theorem box27719_13_gram53_checked : box27719_13_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram53_run (by decide +kernel)

def box27719_13_gram51 : Tree 12 := .split 11 0x84b1a386816386b1816386b164b16481b490b0616310 1 6 (87506816759869) box27719_13_gram52 box27719_13_gram53
private theorem box27719_13_gram51_checked : box27719_13_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram51_run box27719_13_gram51_left_eq box27719_13_gram51_right_eq box27719_13_gram52_checked box27719_13_gram53_checked

def box27719_13_gram47 : Tree 12 := .split 8 0x84b1ba6184b9b490b410a186b165b061 0 6 (174970418260589) box27719_13_gram48 box27719_13_gram51
private theorem box27719_13_gram47_checked : box27719_13_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram47_run box27719_13_gram47_left_eq box27719_13_gram47_right_eq box27719_13_gram48_checked box27719_13_gram51_checked

private def box27719_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram46_right.bind (run row27719Orientation.signs 5 0x84b986b1b490b165b061))).map Grid.toRows)
private def box27719_13_gram54_run0 : Option (Grid 12) := box27719_13_gram54_run0Rows.map Grid.ofRows
private theorem box27719_13_gram54_run0_eq : (box27719_13_gram46_right.bind (run row27719Orientation.signs 5 0x84b986b1b490b165b061)) = box27719_13_gram54_run0 := by decide +kernel

private theorem box27719_13_gram54_run : box27719_13_gram46_right.bind (run row27719Orientation.signs 5 0x84b986b1b490b165b061) = box27719_13_gram54_run0 :=
  box27719_13_gram54_run0_eq

private def box27719_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram54_run0 0 0 0 6 (174970418260589) false).map Grid.toRows)
private def box27719_13_gram54_left : Option (Grid 12) := box27719_13_gram54_leftRows.map Grid.ofRows
private theorem box27719_13_gram54_left_eq : splitChild? row27719Orientation.signs box27719_13_gram54_run0 0 0 0 6 (174970418260589) false = box27719_13_gram54_left := by decide +kernel

private def box27719_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram54_run0 0 0 0 6 (174970418260589) true).map Grid.toRows)
private def box27719_13_gram54_right : Option (Grid 12) := box27719_13_gram54_rightRows.map Grid.ofRows
private theorem box27719_13_gram54_right_eq : splitChild? row27719Orientation.signs box27719_13_gram54_run0 0 0 0 6 (174970418260589) true = box27719_13_gram54_right := by decide +kernel

private def box27719_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram54_left.bind (run row27719Orientation.signs 26 0x4031431043b94386406264b1b42142a7a486a26384b164b142b1b4903250b310a3865263a65340b1b2615261b061506121606310))).map Grid.toRows)
private def box27719_13_gram55_run0 : Option (Grid 12) := box27719_13_gram55_run0Rows.map Grid.ofRows
private theorem box27719_13_gram55_run0_eq : (box27719_13_gram54_left.bind (run row27719Orientation.signs 26 0x4031431043b94386406264b1b42142a7a486a26384b164b142b1b4903250b310a3865263a65340b1b2615261b061506121606310)) = box27719_13_gram55_run0 := by decide +kernel

private theorem box27719_13_gram55_run : box27719_13_gram54_left.bind (run row27719Orientation.signs 26 0x4031431043b94386406264b1b42142a7a486a26384b164b142b1b4903250b310a3865263a65340b1b2615261b061506121606310) = box27719_13_gram55_run0 :=
  box27719_13_gram55_run0_eq

def box27719_13_gram55 : Tree 12 := .close 26 0x4031431043b94386406264b1b42142a7a486a26384b164b142b1b4903250b310a3865263a65340b1b2615261b061506121606310
private theorem box27719_13_gram55_checked : box27719_13_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram55_run (by decide +kernel)

private def box27719_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram54_right.bind (run row27719Orientation.signs 21 0x431043b9406264b143b1b42142a7a486a26386b184b164b142b1b490b3103210a3868163b06121606310))).map Grid.toRows)
private def box27719_13_gram56_run0 : Option (Grid 12) := box27719_13_gram56_run0Rows.map Grid.ofRows
private theorem box27719_13_gram56_run0_eq : (box27719_13_gram54_right.bind (run row27719Orientation.signs 21 0x431043b9406264b143b1b42142a7a486a26386b184b164b142b1b490b3103210a3868163b06121606310)) = box27719_13_gram56_run0 := by decide +kernel

private theorem box27719_13_gram56_run : box27719_13_gram54_right.bind (run row27719Orientation.signs 21 0x431043b9406264b143b1b42142a7a486a26386b184b164b142b1b490b3103210a3868163b06121606310) = box27719_13_gram56_run0 :=
  box27719_13_gram56_run0_eq

def box27719_13_gram56 : Tree 12 := .close 21 0x431043b9406264b143b1b42142a7a486a26386b184b164b142b1b490b3103210a3868163b06121606310
private theorem box27719_13_gram56_checked : box27719_13_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram56_run (by decide +kernel)

def box27719_13_gram54 : Tree 12 := .split 5 0x84b986b1b490b165b061 0 6 (174970418260589) box27719_13_gram55 box27719_13_gram56
private theorem box27719_13_gram54_checked : box27719_13_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram54_run box27719_13_gram54_left_eq box27719_13_gram54_right_eq box27719_13_gram55_checked box27719_13_gram56_checked

def box27719_13_gram46 : Tree 12 := .split 6 0x64b9965396a3a983a3866310 1 6 (98445169169519) box27719_13_gram47 box27719_13_gram54
private theorem box27719_13_gram46_checked : box27719_13_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram46_run box27719_13_gram46_left_eq box27719_13_gram46_right_eq box27719_13_gram47_checked box27719_13_gram54_checked

private def box27719_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram45_right.bind (run row27719Orientation.signs 3 0x923032102160))).map Grid.toRows)
private def box27719_13_gram57_run0 : Option (Grid 12) := box27719_13_gram57_run0Rows.map Grid.ofRows
private theorem box27719_13_gram57_run0_eq : (box27719_13_gram45_right.bind (run row27719Orientation.signs 3 0x923032102160)) = box27719_13_gram57_run0 := by decide +kernel

private theorem box27719_13_gram57_run : box27719_13_gram45_right.bind (run row27719Orientation.signs 3 0x923032102160) = box27719_13_gram57_run0 :=
  box27719_13_gram57_run0_eq

private def box27719_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram57_run0 0 0 1 6 (98445169169519) false).map Grid.toRows)
private def box27719_13_gram57_left : Option (Grid 12) := box27719_13_gram57_leftRows.map Grid.ofRows
private theorem box27719_13_gram57_left_eq : splitChild? row27719Orientation.signs box27719_13_gram57_run0 0 0 1 6 (98445169169519) false = box27719_13_gram57_left := by decide +kernel

private def box27719_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram57_run0 0 0 1 6 (98445169169519) true).map Grid.toRows)
private def box27719_13_gram57_right : Option (Grid 12) := box27719_13_gram57_rightRows.map Grid.ofRows
private theorem box27719_13_gram57_right_eq : splitChild? row27719Orientation.signs box27719_13_gram57_run0 0 0 1 6 (98445169169519) true = box27719_13_gram57_right := by decide +kernel

private def box27719_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram57_left.bind (run row27719Orientation.signs 6 0xb261321021b0b165b261b061))).map Grid.toRows)
private def box27719_13_gram58_run0 : Option (Grid 12) := box27719_13_gram58_run0Rows.map Grid.ofRows
private theorem box27719_13_gram58_run0_eq : (box27719_13_gram57_left.bind (run row27719Orientation.signs 6 0xb261321021b0b165b261b061)) = box27719_13_gram58_run0 := by decide +kernel

private theorem box27719_13_gram58_run : box27719_13_gram57_left.bind (run row27719Orientation.signs 6 0xb261321021b0b165b261b061) = box27719_13_gram58_run0 :=
  box27719_13_gram58_run0_eq

private def box27719_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram58_run0 0 0 0 6 (197630129977245) false).map Grid.toRows)
private def box27719_13_gram58_left : Option (Grid 12) := box27719_13_gram58_leftRows.map Grid.ofRows
private theorem box27719_13_gram58_left_eq : splitChild? row27719Orientation.signs box27719_13_gram58_run0 0 0 0 6 (197630129977245) false = box27719_13_gram58_left := by decide +kernel

private def box27719_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram58_run0 0 0 0 6 (197630129977245) true).map Grid.toRows)
private def box27719_13_gram58_right : Option (Grid 12) := box27719_13_gram58_rightRows.map Grid.ofRows
private theorem box27719_13_gram58_right_eq : splitChild? row27719Orientation.signs box27719_13_gram58_run0 0 0 0 6 (197630129977245) true = box27719_13_gram58_right := by decide +kernel

private def box27719_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram58_left.bind (run row27719Orientation.signs 32 0x42a7a48686b184b16481a263816386b184b13210a386a1868163b75286b121b0816386b1b261526121b084b9816386b164b1b261643121b0b490b410816343b1b2613261b061b32121606310))).map Grid.toRows)
private def box27719_13_gram59_run0 : Option (Grid 12) := box27719_13_gram59_run0Rows.map Grid.ofRows
private theorem box27719_13_gram59_run0_eq : (box27719_13_gram58_left.bind (run row27719Orientation.signs 32 0x42a7a48686b184b16481a263816386b184b13210a386a1868163b75286b121b0816386b1b261526121b084b9816386b164b1b261643121b0b490b410816343b1b2613261b061b32121606310)) = box27719_13_gram59_run0 := by decide +kernel

private def box27719_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram59_run0.bind (run row27719Orientation.signs 6 0x42a7a48686b184b16481a263))).map Grid.toRows)
private def box27719_13_gram59_run32 : Option (Grid 12) := box27719_13_gram59_run32Rows.map Grid.ofRows
private theorem box27719_13_gram59_run32_eq : (box27719_13_gram59_run0.bind (run row27719Orientation.signs 6 0x42a7a48686b184b16481a263)) = box27719_13_gram59_run32 := by decide +kernel

private theorem box27719_13_gram59_run : box27719_13_gram58_left.bind (run row27719Orientation.signs 38 0x42a7a48686b184b16481a263816386b184b13210a386a1868163b75286b121b0816386b1b261526121b084b9816386b164b1b261643121b0b490b410816343b1b2613261b061b32121606310) = box27719_13_gram59_run32 :=
  run_from_eq row27719Orientation.signs 32 6 0x42a7a48686b184b16481a263816386b184b13210a386a1868163b75286b121b0816386b1b261526121b084b9816386b164b1b261643121b0b490b410816343b1b2613261b061b32121606310 box27719_13_gram59_run0_eq (box27719_13_gram59_run32_eq)

private def box27719_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram59_run32 0 0 1 6 (87506816759869) false).map Grid.toRows)
private def box27719_13_gram59_left : Option (Grid 12) := box27719_13_gram59_leftRows.map Grid.ofRows
private theorem box27719_13_gram59_left_eq : splitChild? row27719Orientation.signs box27719_13_gram59_run32 0 0 1 6 (87506816759869) false = box27719_13_gram59_left := by decide +kernel

private def box27719_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram59_run32 0 0 1 6 (87506816759869) true).map Grid.toRows)
private def box27719_13_gram59_right : Option (Grid 12) := box27719_13_gram59_rightRows.map Grid.ofRows
private theorem box27719_13_gram59_right_eq : splitChild? row27719Orientation.signs box27719_13_gram59_run32 0 0 1 6 (87506816759869) true = box27719_13_gram59_right := by decide +kernel

private def box27719_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram59_left.bind (run row27719Orientation.signs 32 0x408787a684a6a476a6b587a585a4ba8476a375a373b270b27382a4727062b74287427642754284b164b154b182b142b180b140b16481ba618561b26182615261b0618061b42184215421b32121b0b49042a7a486a386a2b5b1658764a263816354b2764286b164b182b142b140b16481b261826152613261b0616310))).map Grid.toRows)
private def box27719_13_gram60_run0 : Option (Grid 12) := box27719_13_gram60_run0Rows.map Grid.ofRows
private theorem box27719_13_gram60_run0_eq : (box27719_13_gram59_left.bind (run row27719Orientation.signs 32 0x408787a684a6a476a6b587a585a4ba8476a375a373b270b27382a4727062b74287427642754284b164b154b182b142b180b140b16481ba618561b26182615261b0618061b42184215421b32121b0b49042a7a486a386a2b5b1658764a263816354b2764286b164b182b142b140b16481b261826152613261b0616310)) = box27719_13_gram60_run0 := by decide +kernel

private def box27719_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram60_run0.bind (run row27719Orientation.signs 30 0x408787a684a6a476a6b587a585a4ba8476a375a373b270b27382a4727062b74287427642754284b164b154b182b142b180b140b16481ba618561b261))).map Grid.toRows)
private def box27719_13_gram60_run32 : Option (Grid 12) := box27719_13_gram60_run32Rows.map Grid.ofRows
private theorem box27719_13_gram60_run32_eq : (box27719_13_gram60_run0.bind (run row27719Orientation.signs 30 0x408787a684a6a476a6b587a585a4ba8476a375a373b270b27382a4727062b74287427642754284b164b154b182b142b180b140b16481ba618561b261)) = box27719_13_gram60_run32 := by decide +kernel

private theorem box27719_13_gram60_run : box27719_13_gram59_left.bind (run row27719Orientation.signs 62 0x408787a684a6a476a6b587a585a4ba8476a375a373b270b27382a4727062b74287427642754284b164b154b182b142b180b140b16481ba618561b26182615261b0618061b42184215421b32121b0b49042a7a486a386a2b5b1658764a263816354b2764286b164b182b142b140b16481b261826152613261b0616310) = box27719_13_gram60_run32 :=
  run_from_eq row27719Orientation.signs 32 30 0x408787a684a6a476a6b587a585a4ba8476a375a373b270b27382a4727062b74287427642754284b164b154b182b142b180b140b16481ba618561b26182615261b0618061b42184215421b32121b0b49042a7a486a386a2b5b1658764a263816354b2764286b164b182b142b140b16481b261826152613261b0616310 box27719_13_gram60_run0_eq (box27719_13_gram60_run32_eq)

def box27719_13_gram60 : Tree 12 := .close 62 0x408787a684a6a476a6b587a585a4ba8476a375a373b270b27382a4727062b74287427642754284b164b154b182b142b180b140b16481ba618561b26182615261b0618061b42184215421b32121b0b49042a7a486a386a2b5b1658764a263816354b2764286b164b182b142b140b16481b261826152613261b0616310
private theorem box27719_13_gram60_checked : box27719_13_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram60_run (by decide +kernel)

private def box27719_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram59_right.bind (run row27719Orientation.signs 11 0xb24121b0b49042a7a486a2b5b1656481ba615261b061))).map Grid.toRows)
private def box27719_13_gram61_run0 : Option (Grid 12) := box27719_13_gram61_run0Rows.map Grid.ofRows
private theorem box27719_13_gram61_run0_eq : (box27719_13_gram59_right.bind (run row27719Orientation.signs 11 0xb24121b0b49042a7a486a2b5b1656481ba615261b061)) = box27719_13_gram61_run0 := by decide +kernel

private theorem box27719_13_gram61_run : box27719_13_gram59_right.bind (run row27719Orientation.signs 11 0xb24121b0b49042a7a486a2b5b1656481ba615261b061) = box27719_13_gram61_run0 :=
  box27719_13_gram61_run0_eq

def box27719_13_gram61 : Tree 12 := .close 11 0xb24121b0b49042a7a486a2b5b1656481ba615261b061
private theorem box27719_13_gram61_checked : box27719_13_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram61_run (by decide +kernel)

def box27719_13_gram59 : Tree 12 := .split 38 0x42a7a48686b184b16481a263816386b184b13210a386a1868163b75286b121b0816386b1b261526121b084b9816386b164b1b261643121b0b490b410816343b1b2613261b061b32121606310 1 6 (87506816759869) box27719_13_gram60 box27719_13_gram61
private theorem box27719_13_gram59_checked : box27719_13_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram59_run box27719_13_gram59_left_eq box27719_13_gram59_right_eq box27719_13_gram60_checked box27719_13_gram61_checked

private def box27719_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram58_right.bind (run row27719Orientation.signs 32 0xb294b42142a7a486a263925386b184b164b142b1b26152616431632192b021b0b490321084b943b9a386816386b1b2613261b061b32121b0b49063103210b165b493816386b143b1b361b261b061b321216061206310))).map Grid.toRows)
private def box27719_13_gram62_run0 : Option (Grid 12) := box27719_13_gram62_run0Rows.map Grid.ofRows
private theorem box27719_13_gram62_run0_eq : (box27719_13_gram58_right.bind (run row27719Orientation.signs 32 0xb294b42142a7a486a263925386b184b164b142b1b26152616431632192b021b0b490321084b943b9a386816386b1b2613261b061b32121b0b49063103210b165b493816386b143b1b361b261b061b321216061206310)) = box27719_13_gram62_run0 := by decide +kernel

private def box27719_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram62_run0.bind (run row27719Orientation.signs 11 0xb294b42142a7a486a263925386b184b164b142b1b261))).map Grid.toRows)
private def box27719_13_gram62_run32 : Option (Grid 12) := box27719_13_gram62_run32Rows.map Grid.ofRows
private theorem box27719_13_gram62_run32_eq : (box27719_13_gram62_run0.bind (run row27719Orientation.signs 11 0xb294b42142a7a486a263925386b184b164b142b1b261)) = box27719_13_gram62_run32 := by decide +kernel

private theorem box27719_13_gram62_run : box27719_13_gram58_right.bind (run row27719Orientation.signs 43 0xb294b42142a7a486a263925386b184b164b142b1b26152616431632192b021b0b490321084b943b9a386816386b1b2613261b061b32121b0b49063103210b165b493816386b143b1b361b261b061b321216061206310) = box27719_13_gram62_run32 :=
  run_from_eq row27719Orientation.signs 32 11 0xb294b42142a7a486a263925386b184b164b142b1b26152616431632192b021b0b490321084b943b9a386816386b1b2613261b061b32121b0b49063103210b165b493816386b143b1b361b261b061b321216061206310 box27719_13_gram62_run0_eq (box27719_13_gram62_run32_eq)

def box27719_13_gram62 : Tree 12 := .close 43 0xb294b42142a7a486a263925386b184b164b142b1b26152616431632192b021b0b490321084b943b9a386816386b1b2613261b061b32121b0b49063103210b165b493816386b143b1b361b261b061b321216061206310
private theorem box27719_13_gram62_checked : box27719_13_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram62_run (by decide +kernel)

def box27719_13_gram58 : Tree 12 := .split 6 0xb261321021b0b165b261b061 0 6 (197630129977245) box27719_13_gram59 box27719_13_gram62
private theorem box27719_13_gram58_checked : box27719_13_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram58_run box27719_13_gram58_left_eq box27719_13_gram58_right_eq box27719_13_gram59_checked box27719_13_gram62_checked

private def box27719_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram57_right.bind (run row27719Orientation.signs 7 0x84b9b490b41086b184b1b061b165))).map Grid.toRows)
private def box27719_13_gram63_run0 : Option (Grid 12) := box27719_13_gram63_run0Rows.map Grid.ofRows
private theorem box27719_13_gram63_run0_eq : (box27719_13_gram57_right.bind (run row27719Orientation.signs 7 0x84b9b490b41086b184b1b061b165)) = box27719_13_gram63_run0 := by decide +kernel

private theorem box27719_13_gram63_run : box27719_13_gram57_right.bind (run row27719Orientation.signs 7 0x84b9b490b41086b184b1b061b165) = box27719_13_gram63_run0 :=
  box27719_13_gram63_run0_eq

private def box27719_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram63_run0 0 0 0 6 (197630129977245) false).map Grid.toRows)
private def box27719_13_gram63_left : Option (Grid 12) := box27719_13_gram63_leftRows.map Grid.ofRows
private theorem box27719_13_gram63_left_eq : splitChild? row27719Orientation.signs box27719_13_gram63_run0 0 0 0 6 (197630129977245) false = box27719_13_gram63_left := by decide +kernel

private def box27719_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram63_run0 0 0 0 6 (197630129977245) true).map Grid.toRows)
private def box27719_13_gram63_right : Option (Grid 12) := box27719_13_gram63_rightRows.map Grid.ofRows
private theorem box27719_13_gram63_right_eq : splitChild? row27719Orientation.signs box27719_13_gram63_run0 0 0 0 6 (197630129977245) true = box27719_13_gram63_right := by decide +kernel

private def box27719_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram63_left.bind (run row27719Orientation.signs 32 0x30414031432143b942a7a486a263406286b184b16481b42142a7a486a386a263816386b184b164b143b142b16481b490b3103210a3868163b2613261b06121606310))).map Grid.toRows)
private def box27719_13_gram64_run0 : Option (Grid 12) := box27719_13_gram64_run0Rows.map Grid.ofRows
private theorem box27719_13_gram64_run0_eq : (box27719_13_gram63_left.bind (run row27719Orientation.signs 32 0x30414031432143b942a7a486a263406286b184b16481b42142a7a486a386a263816386b184b164b143b142b16481b490b3103210a3868163b2613261b06121606310)) = box27719_13_gram64_run0 := by decide +kernel

private def box27719_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram64_run0.bind (run row27719Orientation.signs 1 0x3041))).map Grid.toRows)
private def box27719_13_gram64_run32 : Option (Grid 12) := box27719_13_gram64_run32Rows.map Grid.ofRows
private theorem box27719_13_gram64_run32_eq : (box27719_13_gram64_run0.bind (run row27719Orientation.signs 1 0x3041)) = box27719_13_gram64_run32 := by decide +kernel

private theorem box27719_13_gram64_run : box27719_13_gram63_left.bind (run row27719Orientation.signs 33 0x30414031432143b942a7a486a263406286b184b16481b42142a7a486a386a263816386b184b164b143b142b16481b490b3103210a3868163b2613261b06121606310) = box27719_13_gram64_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0x30414031432143b942a7a486a263406286b184b16481b42142a7a486a386a263816386b184b164b143b142b16481b490b3103210a3868163b2613261b06121606310 box27719_13_gram64_run0_eq (box27719_13_gram64_run32_eq)

def box27719_13_gram64 : Tree 12 := .close 33 0x30414031432143b942a7a486a263406286b184b16481b42142a7a486a386a263816386b184b164b143b142b16481b490b3103210a3868163b2613261b06121606310
private theorem box27719_13_gram64_checked : box27719_13_gram64.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram64_run (by decide +kernel)

private def box27719_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram63_right.bind (run row27719Orientation.signs 32 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a47286b184b164b142b1b421b32142a784a6a486a274a263a472648142a784a6a486a386a274a2638163a47286b184b16481321042a7a486a386a274a2638163a47286b184b142b1648121b0321042a7a486a386a263816386b184b16481b26121b03210a386816386b184b164b16481b26121b0b4908163b2613261b06121606310))).map Grid.toRows)
private def box27719_13_gram65_run0 : Option (Grid 12) := box27719_13_gram65_run0Rows.map Grid.ofRows
private theorem box27719_13_gram65_run0_eq : (box27719_13_gram63_right.bind (run row27719Orientation.signs 32 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a47286b184b164b142b1b421b32142a784a6a486a274a263a472648142a784a6a486a386a274a2638163a47286b184b16481321042a7a486a386a274a2638163a47286b184b142b1648121b0321042a7a486a386a263816386b184b16481b26121b03210a386816386b184b164b16481b26121b0b4908163b2613261b06121606310)) = box27719_13_gram65_run0 := by decide +kernel

private def box27719_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram65_run0.bind (run row27719Orientation.signs 32 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a47286b184b164b142b1b421b32142a784a6a486a274a263a472648142a784a6a486a386a274a2638163a47286b184b16481321042a7a486a386a274a2638163a472))).map Grid.toRows)
private def box27719_13_gram65_run32 : Option (Grid 12) := box27719_13_gram65_run32Rows.map Grid.ofRows
private theorem box27719_13_gram65_run32_eq : (box27719_13_gram65_run0.bind (run row27719Orientation.signs 32 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a47286b184b164b142b1b421b32142a784a6a486a274a263a472648142a784a6a486a386a274a2638163a47286b184b16481321042a7a486a386a274a2638163a472)) = box27719_13_gram65_run32 := by decide +kernel

private def box27719_13_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram65_run32.bind (run row27719Orientation.signs 28 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a472))).map Grid.toRows)
private def box27719_13_gram65_run64 : Option (Grid 12) := box27719_13_gram65_run64Rows.map Grid.ofRows
private theorem box27719_13_gram65_run64_eq : (box27719_13_gram65_run32.bind (run row27719Orientation.signs 28 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a472)) = box27719_13_gram65_run64 := by decide +kernel

private theorem box27719_13_gram65_run : box27719_13_gram63_right.bind (run row27719Orientation.signs 92 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a47286b184b164b142b1b421b32142a784a6a486a274a263a472648142a784a6a486a386a274a2638163a47286b184b16481321042a7a486a386a274a2638163a47286b184b142b1648121b0321042a7a486a386a263816386b184b16481b26121b03210a386816386b184b164b16481b26121b0b4908163b2613261b06121606310) = box27719_13_gram65_run64 :=
  run_from_eq row27719Orientation.signs 32 60 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a47286b184b164b142b1b421b32142a784a6a486a274a263a472648142a784a6a486a386a274a2638163a47286b184b16481321042a7a486a386a274a2638163a47286b184b142b1648121b0321042a7a486a386a263816386b184b16481b26121b03210a386816386b184b164b16481b26121b0b4908163b2613261b06121606310 box27719_13_gram65_run0_eq (run_from_eq row27719Orientation.signs 32 28 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a47286b184b164b142b1b421b32142a784a6a486a274a263a472648142a784a6a486a386a274a2638163a47286b184b16481321042a7a486a386a274a2638163a472 box27719_13_gram65_run32_eq (box27719_13_gram65_run64_eq))

def box27719_13_gram65 : Tree 12 := .close 92 0x6240642042a7a4636431403143b943b1b42142a7a48664b142b16431b42143b942a784a6a486a47264b142b1b42142a784a6a486a274a47286b184b164b142b1b421b32142a784a6a486a274a263a472648142a784a6a486a386a274a2638163a47286b184b16481321042a7a486a386a274a2638163a47286b184b142b1648121b0321042a7a486a386a263816386b184b16481b26121b03210a386816386b184b164b16481b26121b0b4908163b2613261b06121606310
private theorem box27719_13_gram65_checked : box27719_13_gram65.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram65_run (by decide +kernel)

def box27719_13_gram63 : Tree 12 := .split 7 0x84b9b490b41086b184b1b061b165 0 6 (197630129977245) box27719_13_gram64 box27719_13_gram65
private theorem box27719_13_gram63_checked : box27719_13_gram63.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram63_run box27719_13_gram63_left_eq box27719_13_gram63_right_eq box27719_13_gram64_checked box27719_13_gram65_checked

def box27719_13_gram57 : Tree 12 := .split 3 0x923032102160 1 6 (98445169169519) box27719_13_gram58 box27719_13_gram63
private theorem box27719_13_gram57_checked : box27719_13_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram57_run box27719_13_gram57_left_eq box27719_13_gram57_right_eq box27719_13_gram58_checked box27719_13_gram63_checked

def box27719_13_gram45 : Tree 12 := .split 7 0x82b6b165b065b261506164512160 0 6 (186300274118917) box27719_13_gram46 box27719_13_gram57
theorem box27719_13_gram45_checked : box27719_13_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram45_run box27719_13_gram45_left_eq box27719_13_gram45_right_eq box27719_13_gram46_checked box27719_13_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
