module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box14.Bounds

/-! # Gram checks for row 5148 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_14_gram38_run0 : Option (Grid 12) := box5148_14_gram38_run0Rows.map Grid.ofRows
private theorem box5148_14_gram38_run0_eq : (box5148_14_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_14_gram38_run0 := by decide +kernel

private theorem box5148_14_gram38_run : box5148_14_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_14_gram38_run0 :=
  box5148_14_gram38_run0_eq

private def box5148_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram38_run0 0 0 2 10 (164191656871557) false).map Grid.toRows)
private def box5148_14_gram38_left : Option (Grid 12) := box5148_14_gram38_leftRows.map Grid.ofRows
private theorem box5148_14_gram38_left_eq : splitChild? row5148Orientation.signs box5148_14_gram38_run0 0 0 2 10 (164191656871557) false = box5148_14_gram38_left := by decide +kernel

private def box5148_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram38_run0 0 0 2 10 (164191656871557) true).map Grid.toRows)
private def box5148_14_gram38_right : Option (Grid 12) := box5148_14_gram38_rightRows.map Grid.ofRows
private theorem box5148_14_gram38_right_eq : splitChild? row5148Orientation.signs box5148_14_gram38_run0 0 0 2 10 (164191656871557) true = box5148_14_gram38_right := by decide +kernel

private def box5148_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram38_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2))).map Grid.toRows)
private def box5148_14_gram39_run0 : Option (Grid 12) := box5148_14_gram39_run0Rows.map Grid.ofRows
private theorem box5148_14_gram39_run0_eq : (box5148_14_gram38_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2)) = box5148_14_gram39_run0 := by decide +kernel

private theorem box5148_14_gram39_run : box5148_14_gram38_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2) = box5148_14_gram39_run0 :=
  box5148_14_gram39_run0_eq

private def box5148_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram39_run0 0 0 2 3 (87413832796539) false).map Grid.toRows)
private def box5148_14_gram39_left : Option (Grid 12) := box5148_14_gram39_leftRows.map Grid.ofRows
private theorem box5148_14_gram39_left_eq : splitChild? row5148Orientation.signs box5148_14_gram39_run0 0 0 2 3 (87413832796539) false = box5148_14_gram39_left := by decide +kernel

private def box5148_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram39_run0 0 0 2 3 (87413832796539) true).map Grid.toRows)
private def box5148_14_gram39_right : Option (Grid 12) := box5148_14_gram39_rightRows.map Grid.ofRows
private theorem box5148_14_gram39_right_eq : splitChild? row5148Orientation.signs box5148_14_gram39_run0 0 0 2 3 (87413832796539) true = box5148_14_gram39_right := by decide +kernel

private def box5148_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram39_left.bind (run row5148Orientation.signs 8 0xba60b0a7a062a6b1ba61a630a0b7b1a3b063a062ba32b132a13260323261b1732163a6b2b362ba326132))).map Grid.toRows)
private def box5148_14_gram40_run0 : Option (Grid 12) := box5148_14_gram40_run0Rows.map Grid.ofRows
private theorem box5148_14_gram40_run0_eq : (box5148_14_gram39_left.bind (run row5148Orientation.signs 8 0xba60b0a7a062a6b1ba61a630a0b7b1a3b063a062ba32b132a13260323261b1732163a6b2b362ba326132)) = box5148_14_gram40_run0 := by decide +kernel

private def box5148_14_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram40_run0.bind (run row5148Orientation.signs 8 0xba60b0a7a062a6b1ba61a630a0b7b1a3b063a062ba32b132a132))).map Grid.toRows)
private def box5148_14_gram40_run8 : Option (Grid 12) := box5148_14_gram40_run8Rows.map Grid.ofRows
private theorem box5148_14_gram40_run8_eq : (box5148_14_gram40_run0.bind (run row5148Orientation.signs 8 0xba60b0a7a062a6b1ba61a630a0b7b1a3b063a062ba32b132a132)) = box5148_14_gram40_run8 := by decide +kernel

private def box5148_14_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram40_run8.bind (run row5148Orientation.signs 5 0xba60b0a7a062a6b1ba61))).map Grid.toRows)
private def box5148_14_gram40_run16 : Option (Grid 12) := box5148_14_gram40_run16Rows.map Grid.ofRows
private theorem box5148_14_gram40_run16_eq : (box5148_14_gram40_run8.bind (run row5148Orientation.signs 5 0xba60b0a7a062a6b1ba61)) = box5148_14_gram40_run16 := by decide +kernel

private theorem box5148_14_gram40_run : box5148_14_gram39_left.bind (run row5148Orientation.signs 21 0xba60b0a7a062a6b1ba61a630a0b7b1a3b063a062ba32b132a13260323261b1732163a6b2b362ba326132) = box5148_14_gram40_run16 :=
  run_from_eq row5148Orientation.signs 8 13 0xba60b0a7a062a6b1ba61a630a0b7b1a3b063a062ba32b132a13260323261b1732163a6b2b362ba326132 box5148_14_gram40_run0_eq (run_from_eq row5148Orientation.signs 8 5 0xba60b0a7a062a6b1ba61a630a0b7b1a3b063a062ba32b132a132 box5148_14_gram40_run8_eq (box5148_14_gram40_run16_eq))

def box5148_14_gram40 : Tree 12 := .close 21 0xba60b0a7a062a6b1ba61a630a0b7b1a3b063a062ba32b132a13260323261b1732163a6b2b362ba326132
private theorem box5148_14_gram40_checked : box5148_14_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram40_run (by decide +kernel)

private def box5148_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram39_right.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a483a43140314321423042a88263a1324031432121304210321042a8a4314031213032108263a132213032102130))).map Grid.toRows)
private def box5148_14_gram41_run0 : Option (Grid 12) := box5148_14_gram41_run0Rows.map Grid.ofRows
private theorem box5148_14_gram41_run0_eq : (box5148_14_gram39_right.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a483a43140314321423042a88263a1324031432121304210321042a8a4314031213032108263a132213032102130)) = box5148_14_gram41_run0 := by decide +kernel

private def box5148_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram41_run0.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a483a43140314321423042a88263a1324031432121304210321042a8a431))).map Grid.toRows)
private def box5148_14_gram41_run8 : Option (Grid 12) := box5148_14_gram41_run8Rows.map Grid.ofRows
private theorem box5148_14_gram41_run8_eq : (box5148_14_gram41_run0.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a483a43140314321423042a88263a1324031432121304210321042a8a431)) = box5148_14_gram41_run8 := by decide +kernel

private def box5148_14_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram41_run8.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a483a43140314321423042a88263))).map Grid.toRows)
private def box5148_14_gram41_run16 : Option (Grid 12) := box5148_14_gram41_run16Rows.map Grid.ofRows
private theorem box5148_14_gram41_run16_eq : (box5148_14_gram41_run8.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a483a43140314321423042a88263)) = box5148_14_gram41_run16 := by decide +kernel

private def box5148_14_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram41_run16.bind (run row5148Orientation.signs 6 0x324142a3a483a43243214230))).map Grid.toRows)
private def box5148_14_gram41_run24 : Option (Grid 12) := box5148_14_gram41_run24Rows.map Grid.ofRows
private theorem box5148_14_gram41_run24_eq : (box5148_14_gram41_run16.bind (run row5148Orientation.signs 6 0x324142a3a483a43243214230)) = box5148_14_gram41_run24 := by decide +kernel

private theorem box5148_14_gram41_run : box5148_14_gram39_right.bind (run row5148Orientation.signs 30 0x324142a3a483a4324321423042a8a483a43140314321423042a88263a1324031432121304210321042a8a4314031213032108263a132213032102130) = box5148_14_gram41_run24 :=
  run_from_eq row5148Orientation.signs 8 22 0x324142a3a483a4324321423042a8a483a43140314321423042a88263a1324031432121304210321042a8a4314031213032108263a132213032102130 box5148_14_gram41_run0_eq (run_from_eq row5148Orientation.signs 8 14 0x324142a3a483a4324321423042a8a483a43140314321423042a88263a1324031432121304210321042a8a431 box5148_14_gram41_run8_eq (run_from_eq row5148Orientation.signs 8 6 0x324142a3a483a4324321423042a8a483a43140314321423042a88263 box5148_14_gram41_run16_eq (box5148_14_gram41_run24_eq)))

def box5148_14_gram41 : Tree 12 := .close 30 0x324142a3a483a4324321423042a8a483a43140314321423042a88263a1324031432121304210321042a8a4314031213032108263a132213032102130
private theorem box5148_14_gram41_checked : box5148_14_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram41_run (by decide +kernel)

def box5148_14_gram39 : Tree 12 := .split 3 0x71a3a162a6b2 2 3 (87413832796539) box5148_14_gram40 box5148_14_gram41
private theorem box5148_14_gram39_checked : box5148_14_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram39_run box5148_14_gram39_left_eq box5148_14_gram39_right_eq box5148_14_gram40_checked box5148_14_gram41_checked

private theorem box5148_14_gram42_run : box5148_14_gram38_right.bind (run row5148Orientation.signs 0 0x0) = box5148_14_gram38_right :=
  run_from_zero row5148Orientation.signs 0 box5148_14_gram38_right

private def box5148_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram38_right 0 0 2 3 (87413832796539) false).map Grid.toRows)
private def box5148_14_gram42_left : Option (Grid 12) := box5148_14_gram42_leftRows.map Grid.ofRows
private theorem box5148_14_gram42_left_eq : splitChild? row5148Orientation.signs box5148_14_gram38_right 0 0 2 3 (87413832796539) false = box5148_14_gram42_left := by decide +kernel

private def box5148_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram38_right 0 0 2 3 (87413832796539) true).map Grid.toRows)
private def box5148_14_gram42_right : Option (Grid 12) := box5148_14_gram42_rightRows.map Grid.ofRows
private theorem box5148_14_gram42_right_eq : splitChild? row5148Orientation.signs box5148_14_gram38_right 0 0 2 3 (87413832796539) true = box5148_14_gram42_right := by decide +kernel

private def box5148_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram42_left.bind (run row5148Orientation.signs 8 0x806260323261613021308263b362603232612130))).map Grid.toRows)
private def box5148_14_gram43_run0 : Option (Grid 12) := box5148_14_gram43_run0Rows.map Grid.ofRows
private theorem box5148_14_gram43_run0_eq : (box5148_14_gram42_left.bind (run row5148Orientation.signs 8 0x806260323261613021308263b362603232612130)) = box5148_14_gram43_run0 := by decide +kernel

private def box5148_14_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram43_run0.bind (run row5148Orientation.signs 2 0x80626032))).map Grid.toRows)
private def box5148_14_gram43_run8 : Option (Grid 12) := box5148_14_gram43_run8Rows.map Grid.ofRows
private theorem box5148_14_gram43_run8_eq : (box5148_14_gram43_run0.bind (run row5148Orientation.signs 2 0x80626032)) = box5148_14_gram43_run8 := by decide +kernel

private theorem box5148_14_gram43_run : box5148_14_gram42_left.bind (run row5148Orientation.signs 10 0x806260323261613021308263b362603232612130) = box5148_14_gram43_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x806260323261613021308263b362603232612130 box5148_14_gram43_run0_eq (box5148_14_gram43_run8_eq)

private def box5148_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram43_run8 0 0 3 10 (-57961003630782) false).map Grid.toRows)
private def box5148_14_gram43_left : Option (Grid 12) := box5148_14_gram43_leftRows.map Grid.ofRows
private theorem box5148_14_gram43_left_eq : splitChild? row5148Orientation.signs box5148_14_gram43_run8 0 0 3 10 (-57961003630782) false = box5148_14_gram43_left := by decide +kernel

private def box5148_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram43_run8 0 0 3 10 (-57961003630782) true).map Grid.toRows)
private def box5148_14_gram43_right : Option (Grid 12) := box5148_14_gram43_rightRows.map Grid.ofRows
private theorem box5148_14_gram43_right_eq : splitChild? row5148Orientation.signs box5148_14_gram43_run8 0 0 3 10 (-57961003630782) true = box5148_14_gram43_right := by decide +kernel

private def box5148_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram43_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_14_gram44_run0 : Option (Grid 12) := box5148_14_gram44_run0Rows.map Grid.ofRows
private theorem box5148_14_gram44_run0_eq : (box5148_14_gram43_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_14_gram44_run0 := by decide +kernel

private theorem box5148_14_gram44_run : box5148_14_gram43_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_14_gram44_run0 :=
  box5148_14_gram44_run0_eq

private def box5148_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram44_run0 0 0 2 10 (186760539307031) false).map Grid.toRows)
private def box5148_14_gram44_left : Option (Grid 12) := box5148_14_gram44_leftRows.map Grid.ofRows
private theorem box5148_14_gram44_left_eq : splitChild? row5148Orientation.signs box5148_14_gram44_run0 0 0 2 10 (186760539307031) false = box5148_14_gram44_left := by decide +kernel

private def box5148_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram44_run0 0 0 2 10 (186760539307031) true).map Grid.toRows)
private def box5148_14_gram44_right : Option (Grid 12) := box5148_14_gram44_rightRows.map Grid.ofRows
private theorem box5148_14_gram44_right_eq : splitChild? row5148Orientation.signs box5148_14_gram44_run0 0 0 2 10 (186760539307031) true = box5148_14_gram44_right := by decide +kernel

private def box5148_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram44_left.bind (run row5148Orientation.signs 6 0xa35253a775a353a2536265a2))).map Grid.toRows)
private def box5148_14_gram45_run0 : Option (Grid 12) := box5148_14_gram45_run0Rows.map Grid.ofRows
private theorem box5148_14_gram45_run0_eq : (box5148_14_gram44_left.bind (run row5148Orientation.signs 6 0xa35253a775a353a2536265a2)) = box5148_14_gram45_run0 := by decide +kernel

private theorem box5148_14_gram45_run : box5148_14_gram44_left.bind (run row5148Orientation.signs 6 0xa35253a775a353a2536265a2) = box5148_14_gram45_run0 :=
  box5148_14_gram45_run0_eq

def box5148_14_gram45 : Tree 12 := .close 6 0xa35253a775a353a2536265a2
private theorem box5148_14_gram45_checked : box5148_14_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram45_run (by decide +kernel)

private def box5148_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram44_right.bind (run row5148Orientation.signs 8 0x503253a7508732a587a3758353a2a352853253a7758085a353a25362506285a265a2a652a632))).map Grid.toRows)
private def box5148_14_gram46_run0 : Option (Grid 12) := box5148_14_gram46_run0Rows.map Grid.ofRows
private theorem box5148_14_gram46_run0_eq : (box5148_14_gram44_right.bind (run row5148Orientation.signs 8 0x503253a7508732a587a3758353a2a352853253a7758085a353a25362506285a265a2a652a632)) = box5148_14_gram46_run0 := by decide +kernel

private def box5148_14_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram46_run0.bind (run row5148Orientation.signs 8 0x503253a7508732a587a3758353a2a352853253a77580))).map Grid.toRows)
private def box5148_14_gram46_run8 : Option (Grid 12) := box5148_14_gram46_run8Rows.map Grid.ofRows
private theorem box5148_14_gram46_run8_eq : (box5148_14_gram46_run0.bind (run row5148Orientation.signs 8 0x503253a7508732a587a3758353a2a352853253a77580)) = box5148_14_gram46_run8 := by decide +kernel

private def box5148_14_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram46_run8.bind (run row5148Orientation.signs 3 0x503253a75087))).map Grid.toRows)
private def box5148_14_gram46_run16 : Option (Grid 12) := box5148_14_gram46_run16Rows.map Grid.ofRows
private theorem box5148_14_gram46_run16_eq : (box5148_14_gram46_run8.bind (run row5148Orientation.signs 3 0x503253a75087)) = box5148_14_gram46_run16 := by decide +kernel

private theorem box5148_14_gram46_run : box5148_14_gram44_right.bind (run row5148Orientation.signs 19 0x503253a7508732a587a3758353a2a352853253a7758085a353a25362506285a265a2a652a632) = box5148_14_gram46_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x503253a7508732a587a3758353a2a352853253a7758085a353a25362506285a265a2a652a632 box5148_14_gram46_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x503253a7508732a587a3758353a2a352853253a77580 box5148_14_gram46_run8_eq (box5148_14_gram46_run16_eq))

def box5148_14_gram46 : Tree 12 := .close 19 0x503253a7508732a587a3758353a2a352853253a7758085a353a25362506285a265a2a652a632
private theorem box5148_14_gram46_checked : box5148_14_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram46_run (by decide +kernel)

def box5148_14_gram44 : Tree 12 := .split 1 0x87a3 2 10 (186760539307031) box5148_14_gram45 box5148_14_gram46
private theorem box5148_14_gram44_checked : box5148_14_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram44_run box5148_14_gram44_left_eq box5148_14_gram44_right_eq box5148_14_gram45_checked box5148_14_gram46_checked

private theorem box5148_14_gram47_run : box5148_14_gram43_right.bind (run row5148Orientation.signs 0 0x0) = box5148_14_gram43_right :=
  run_from_zero row5148Orientation.signs 0 box5148_14_gram43_right

private def box5148_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram43_right 0 0 2 10 (186760539307031) false).map Grid.toRows)
private def box5148_14_gram47_left : Option (Grid 12) := box5148_14_gram47_leftRows.map Grid.ofRows
private theorem box5148_14_gram47_left_eq : splitChild? row5148Orientation.signs box5148_14_gram43_right 0 0 2 10 (186760539307031) false = box5148_14_gram47_left := by decide +kernel

private def box5148_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram43_right 0 0 2 10 (186760539307031) true).map Grid.toRows)
private def box5148_14_gram47_right : Option (Grid 12) := box5148_14_gram47_rightRows.map Grid.ofRows
private theorem box5148_14_gram47_right_eq : splitChild? row5148Orientation.signs box5148_14_gram43_right 0 0 2 10 (186760539307031) true = box5148_14_gram47_right := by decide +kernel

private def box5148_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram47_left.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_14_gram48_run0 : Option (Grid 12) := box5148_14_gram48_run0Rows.map Grid.ofRows
private theorem box5148_14_gram48_run0_eq : (box5148_14_gram47_left.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_14_gram48_run0 := by decide +kernel

private theorem box5148_14_gram48_run : box5148_14_gram47_left.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_14_gram48_run0 :=
  box5148_14_gram48_run0_eq

def box5148_14_gram48 : Tree 12 := .close 2 0x328682a3
private theorem box5148_14_gram48_checked : box5148_14_gram48.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram48_run (by decide +kernel)

private def box5148_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram47_right.bind (run row5148Orientation.signs 8 0xa3b2b3a2ba82ba32b83282bab3a7ba86b2868263a682ba32b832328682a3))).map Grid.toRows)
private def box5148_14_gram49_run0 : Option (Grid 12) := box5148_14_gram49_run0Rows.map Grid.ofRows
private theorem box5148_14_gram49_run0_eq : (box5148_14_gram47_right.bind (run row5148Orientation.signs 8 0xa3b2b3a2ba82ba32b83282bab3a7ba86b2868263a682ba32b832328682a3)) = box5148_14_gram49_run0 := by decide +kernel

private def box5148_14_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram49_run0.bind (run row5148Orientation.signs 7 0xa3b2b3a2ba82ba32b83282bab3a7))).map Grid.toRows)
private def box5148_14_gram49_run8 : Option (Grid 12) := box5148_14_gram49_run8Rows.map Grid.ofRows
private theorem box5148_14_gram49_run8_eq : (box5148_14_gram49_run0.bind (run row5148Orientation.signs 7 0xa3b2b3a2ba82ba32b83282bab3a7)) = box5148_14_gram49_run8 := by decide +kernel

private theorem box5148_14_gram49_run : box5148_14_gram47_right.bind (run row5148Orientation.signs 15 0xa3b2b3a2ba82ba32b83282bab3a7ba86b2868263a682ba32b832328682a3) = box5148_14_gram49_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0xa3b2b3a2ba82ba32b83282bab3a7ba86b2868263a682ba32b832328682a3 box5148_14_gram49_run0_eq (box5148_14_gram49_run8_eq)

def box5148_14_gram49 : Tree 12 := .close 15 0xa3b2b3a2ba82ba32b83282bab3a7ba86b2868263a682ba32b832328682a3
private theorem box5148_14_gram49_checked : box5148_14_gram49.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram49_run (by decide +kernel)

def box5148_14_gram47 : Tree 12 := .split 0 0x0 2 10 (186760539307031) box5148_14_gram48 box5148_14_gram49
private theorem box5148_14_gram47_checked : box5148_14_gram47.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram47_run box5148_14_gram47_left_eq box5148_14_gram47_right_eq box5148_14_gram48_checked box5148_14_gram49_checked

def box5148_14_gram43 : Tree 12 := .split 10 0x806260323261613021308263b362603232612130 3 10 (-57961003630782) box5148_14_gram44 box5148_14_gram47
private theorem box5148_14_gram43_checked : box5148_14_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram43_run box5148_14_gram43_left_eq box5148_14_gram43_right_eq box5148_14_gram44_checked box5148_14_gram47_checked

private def box5148_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram42_right.bind (run row5148Orientation.signs 8 0x43818263b3628162603221303210213032102130321021303210))).map Grid.toRows)
private def box5148_14_gram50_run0 : Option (Grid 12) := box5148_14_gram50_run0Rows.map Grid.ofRows
private theorem box5148_14_gram50_run0_eq : (box5148_14_gram42_right.bind (run row5148Orientation.signs 8 0x43818263b3628162603221303210213032102130321021303210)) = box5148_14_gram50_run0 := by decide +kernel

private def box5148_14_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram50_run0.bind (run row5148Orientation.signs 5 0x43818263b36281626032))).map Grid.toRows)
private def box5148_14_gram50_run8 : Option (Grid 12) := box5148_14_gram50_run8Rows.map Grid.ofRows
private theorem box5148_14_gram50_run8_eq : (box5148_14_gram50_run0.bind (run row5148Orientation.signs 5 0x43818263b36281626032)) = box5148_14_gram50_run8 := by decide +kernel

private theorem box5148_14_gram50_run : box5148_14_gram42_right.bind (run row5148Orientation.signs 13 0x43818263b3628162603221303210213032102130321021303210) = box5148_14_gram50_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x43818263b3628162603221303210213032102130321021303210 box5148_14_gram50_run0_eq (box5148_14_gram50_run8_eq)

private def box5148_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram50_run8 0 0 3 10 (-57961003630782) false).map Grid.toRows)
private def box5148_14_gram50_left : Option (Grid 12) := box5148_14_gram50_leftRows.map Grid.ofRows
private theorem box5148_14_gram50_left_eq : splitChild? row5148Orientation.signs box5148_14_gram50_run8 0 0 3 10 (-57961003630782) false = box5148_14_gram50_left := by decide +kernel

private def box5148_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram50_run8 0 0 3 10 (-57961003630782) true).map Grid.toRows)
private def box5148_14_gram50_right : Option (Grid 12) := box5148_14_gram50_rightRows.map Grid.ofRows
private theorem box5148_14_gram50_right_eq : splitChild? row5148Orientation.signs box5148_14_gram50_run8 0 0 3 10 (-57961003630782) true = box5148_14_gram50_right := by decide +kernel

private def box5148_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram50_left.bind (run row5148Orientation.signs 3 0x4210a4834031))).map Grid.toRows)
private def box5148_14_gram51_run0 : Option (Grid 12) := box5148_14_gram51_run0Rows.map Grid.ofRows
private theorem box5148_14_gram51_run0_eq : (box5148_14_gram50_left.bind (run row5148Orientation.signs 3 0x4210a4834031)) = box5148_14_gram51_run0 := by decide +kernel

private theorem box5148_14_gram51_run : box5148_14_gram50_left.bind (run row5148Orientation.signs 3 0x4210a4834031) = box5148_14_gram51_run0 :=
  box5148_14_gram51_run0_eq

private def box5148_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram51_run0 0 0 2 10 (186760539307031) false).map Grid.toRows)
private def box5148_14_gram51_left : Option (Grid 12) := box5148_14_gram51_leftRows.map Grid.ofRows
private theorem box5148_14_gram51_left_eq : splitChild? row5148Orientation.signs box5148_14_gram51_run0 0 0 2 10 (186760539307031) false = box5148_14_gram51_left := by decide +kernel

private def box5148_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram51_run0 0 0 2 10 (186760539307031) true).map Grid.toRows)
private def box5148_14_gram51_right : Option (Grid 12) := box5148_14_gram51_rightRows.map Grid.ofRows
private theorem box5148_14_gram51_right_eq : splitChild? row5148Orientation.signs box5148_14_gram51_run0 0 0 2 10 (186760539307031) true = box5148_14_gram51_right := by decide +kernel

private def box5148_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram51_left.bind (run row5148Orientation.signs 8 0xa43232414321423042a3a483a43240314321423042a8a4838243a43140314321423042a8a483a43140314321421042a8a431403143214210a1324031432142a8a162))).map Grid.toRows)
private def box5148_14_gram52_run0 : Option (Grid 12) := box5148_14_gram52_run0Rows.map Grid.ofRows
private theorem box5148_14_gram52_run0_eq : (box5148_14_gram51_left.bind (run row5148Orientation.signs 8 0xa43232414321423042a3a483a43240314321423042a8a4838243a43140314321423042a8a483a43140314321421042a8a431403143214210a1324031432142a8a162)) = box5148_14_gram52_run0 := by decide +kernel

private def box5148_14_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram52_run0.bind (run row5148Orientation.signs 8 0xa43232414321423042a3a483a43240314321423042a8a4838243a43140314321423042a8a483a43140314321421042a8a431))).map Grid.toRows)
private def box5148_14_gram52_run8 : Option (Grid 12) := box5148_14_gram52_run8Rows.map Grid.ofRows
private theorem box5148_14_gram52_run8_eq : (box5148_14_gram52_run0.bind (run row5148Orientation.signs 8 0xa43232414321423042a3a483a43240314321423042a8a4838243a43140314321423042a8a483a43140314321421042a8a431)) = box5148_14_gram52_run8 := by decide +kernel

private def box5148_14_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram52_run8.bind (run row5148Orientation.signs 8 0xa43232414321423042a3a483a43240314321423042a8a4838243a431403143214230))).map Grid.toRows)
private def box5148_14_gram52_run16 : Option (Grid 12) := box5148_14_gram52_run16Rows.map Grid.ofRows
private theorem box5148_14_gram52_run16_eq : (box5148_14_gram52_run8.bind (run row5148Orientation.signs 8 0xa43232414321423042a3a483a43240314321423042a8a4838243a431403143214230)) = box5148_14_gram52_run16 := by decide +kernel

private def box5148_14_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram52_run16.bind (run row5148Orientation.signs 8 0xa43232414321423042a3a483a43240314321))).map Grid.toRows)
private def box5148_14_gram52_run24 : Option (Grid 12) := box5148_14_gram52_run24Rows.map Grid.ofRows
private theorem box5148_14_gram52_run24_eq : (box5148_14_gram52_run16.bind (run row5148Orientation.signs 8 0xa43232414321423042a3a483a43240314321)) = box5148_14_gram52_run24 := by decide +kernel

private def box5148_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram52_run24.bind (run row5148Orientation.signs 1 0xa432))).map Grid.toRows)
private def box5148_14_gram52_run32 : Option (Grid 12) := box5148_14_gram52_run32Rows.map Grid.ofRows
private theorem box5148_14_gram52_run32_eq : (box5148_14_gram52_run24.bind (run row5148Orientation.signs 1 0xa432)) = box5148_14_gram52_run32 := by decide +kernel

private theorem box5148_14_gram52_run : box5148_14_gram51_left.bind (run row5148Orientation.signs 33 0xa43232414321423042a3a483a43240314321423042a8a4838243a43140314321423042a8a483a43140314321421042a8a431403143214210a1324031432142a8a162) = box5148_14_gram52_run32 :=
  run_from_eq row5148Orientation.signs 8 25 0xa43232414321423042a3a483a43240314321423042a8a4838243a43140314321423042a8a483a43140314321421042a8a431403143214210a1324031432142a8a162 box5148_14_gram52_run0_eq (run_from_eq row5148Orientation.signs 8 17 0xa43232414321423042a3a483a43240314321423042a8a4838243a43140314321423042a8a483a43140314321421042a8a431 box5148_14_gram52_run8_eq (run_from_eq row5148Orientation.signs 8 9 0xa43232414321423042a3a483a43240314321423042a8a4838243a431403143214230 box5148_14_gram52_run16_eq (run_from_eq row5148Orientation.signs 8 1 0xa43232414321423042a3a483a43240314321 box5148_14_gram52_run24_eq (box5148_14_gram52_run32_eq))))

def box5148_14_gram52 : Tree 12 := .close 33 0xa43232414321423042a3a483a43240314321423042a8a4838243a43140314321423042a8a483a43140314321421042a8a431403143214210a1324031432142a8a162
private theorem box5148_14_gram52_checked : box5148_14_gram52.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram52_run (by decide +kernel)

private def box5148_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram51_right.bind (run row5148Orientation.signs 5 0x536285a265a2a652a632))).map Grid.toRows)
private def box5148_14_gram53_run0 : Option (Grid 12) := box5148_14_gram53_run0Rows.map Grid.ofRows
private theorem box5148_14_gram53_run0_eq : (box5148_14_gram51_right.bind (run row5148Orientation.signs 5 0x536285a265a2a652a632)) = box5148_14_gram53_run0 := by decide +kernel

private theorem box5148_14_gram53_run : box5148_14_gram51_right.bind (run row5148Orientation.signs 5 0x536285a265a2a652a632) = box5148_14_gram53_run0 :=
  box5148_14_gram53_run0_eq

private def box5148_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram53_run0 0 0 3 10 (-72552324316818) false).map Grid.toRows)
private def box5148_14_gram53_left : Option (Grid 12) := box5148_14_gram53_leftRows.map Grid.ofRows
private theorem box5148_14_gram53_left_eq : splitChild? row5148Orientation.signs box5148_14_gram53_run0 0 0 3 10 (-72552324316818) false = box5148_14_gram53_left := by decide +kernel

private def box5148_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram53_run0 0 0 3 10 (-72552324316818) true).map Grid.toRows)
private def box5148_14_gram53_right : Option (Grid 12) := box5148_14_gram53_rightRows.map Grid.ofRows
private theorem box5148_14_gram53_right_eq : splitChild? row5148Orientation.signs box5148_14_gram53_run0 0 0 3 10 (-72552324316818) true = box5148_14_gram53_right := by decide +kernel

private def box5148_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram53_left.bind (run row5148Orientation.signs 5 0x8062506287a382a3a483))).map Grid.toRows)
private def box5148_14_gram54_run0 : Option (Grid 12) := box5148_14_gram54_run0Rows.map Grid.ofRows
private theorem box5148_14_gram54_run0_eq : (box5148_14_gram53_left.bind (run row5148Orientation.signs 5 0x8062506287a382a3a483)) = box5148_14_gram54_run0 := by decide +kernel

private theorem box5148_14_gram54_run : box5148_14_gram53_left.bind (run row5148Orientation.signs 5 0x8062506287a382a3a483) = box5148_14_gram54_run0 :=
  box5148_14_gram54_run0_eq

private def box5148_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram54_run0 0 0 2 10 (198044980524768) false).map Grid.toRows)
private def box5148_14_gram54_left : Option (Grid 12) := box5148_14_gram54_leftRows.map Grid.ofRows
private theorem box5148_14_gram54_left_eq : splitChild? row5148Orientation.signs box5148_14_gram54_run0 0 0 2 10 (198044980524768) false = box5148_14_gram54_left := by decide +kernel

private def box5148_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram54_run0 0 0 2 10 (198044980524768) true).map Grid.toRows)
private def box5148_14_gram54_right : Option (Grid 12) := box5148_14_gram54_rightRows.map Grid.ofRows
private theorem box5148_14_gram54_right_eq : splitChild? row5148Orientation.signs box5148_14_gram54_run0 0 0 2 10 (198044980524768) true = box5148_14_gram54_right := by decide +kernel

private def box5148_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram54_left.bind (run row5148Orientation.signs 5 0xa53253a7758085a353a2))).map Grid.toRows)
private def box5148_14_gram55_run0 : Option (Grid 12) := box5148_14_gram55_run0Rows.map Grid.ofRows
private theorem box5148_14_gram55_run0_eq : (box5148_14_gram54_left.bind (run row5148Orientation.signs 5 0xa53253a7758085a353a2)) = box5148_14_gram55_run0 := by decide +kernel

private theorem box5148_14_gram55_run : box5148_14_gram54_left.bind (run row5148Orientation.signs 5 0xa53253a7758085a353a2) = box5148_14_gram55_run0 :=
  box5148_14_gram55_run0_eq

def box5148_14_gram55 : Tree 12 := .close 5 0xa53253a7758085a353a2
private theorem box5148_14_gram55_checked : box5148_14_gram55.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram55_run (by decide +kernel)

private def box5148_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram54_right.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a842a853a785a353a25362a43140314321758042a882a385a265a2a162a652a632))).map Grid.toRows)
private def box5148_14_gram56_run0 : Option (Grid 12) := box5148_14_gram56_run0Rows.map Grid.ofRows
private theorem box5148_14_gram56_run0_eq : (box5148_14_gram54_right.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a842a853a785a353a25362a43140314321758042a882a385a265a2a162a652a632)) = box5148_14_gram56_run0 := by decide +kernel

private def box5148_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram56_run0.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a842a853a785a353a25362a43140314321))).map Grid.toRows)
private def box5148_14_gram56_run8 : Option (Grid 12) := box5148_14_gram56_run8Rows.map Grid.ofRows
private theorem box5148_14_gram56_run8_eq : (box5148_14_gram56_run0.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a842a853a785a353a25362a43140314321)) = box5148_14_gram56_run8 := by decide +kernel

private def box5148_14_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram56_run8.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a8))).map Grid.toRows)
private def box5148_14_gram56_run16 : Option (Grid 12) := box5148_14_gram56_run16Rows.map Grid.ofRows
private theorem box5148_14_gram56_run16_eq : (box5148_14_gram56_run8.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a8)) = box5148_14_gram56_run16 := by decide +kernel

private def box5148_14_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram56_run16.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a8))).map Grid.toRows)
private def box5148_14_gram56_run24 : Option (Grid 12) := box5148_14_gram56_run24Rows.map Grid.ofRows
private theorem box5148_14_gram56_run24_eq : (box5148_14_gram56_run16.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a8)) = box5148_14_gram56_run24 := by decide +kernel

private def box5148_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram56_run24.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483))).map Grid.toRows)
private def box5148_14_gram56_run32 : Option (Grid 12) := box5148_14_gram56_run32Rows.map Grid.ofRows
private theorem box5148_14_gram56_run32_eq : (box5148_14_gram56_run24.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483)) = box5148_14_gram56_run32 := by decide +kernel

private def box5148_14_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram56_run32.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031))).map Grid.toRows)
private def box5148_14_gram56_run40 : Option (Grid 12) := box5148_14_gram56_run40Rows.map Grid.ofRows
private theorem box5148_14_gram56_run40_eq : (box5148_14_gram56_run32.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031)) = box5148_14_gram56_run40 := by decide +kernel

private def box5148_14_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram56_run40.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043))).map Grid.toRows)
private def box5148_14_gram56_run48 : Option (Grid 12) := box5148_14_gram56_run48Rows.map Grid.ofRows
private theorem box5148_14_gram56_run48_eq : (box5148_14_gram56_run40.bind (run row5148Orientation.signs 8 0x604242614031642143a0a480423032a5a4838043)) = box5148_14_gram56_run48 := by decide +kernel

private def box5148_14_gram56_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram56_run48.bind (run row5148Orientation.signs 2 0x60424261))).map Grid.toRows)
private def box5148_14_gram56_run56 : Option (Grid 12) := box5148_14_gram56_run56Rows.map Grid.ofRows
private theorem box5148_14_gram56_run56_eq : (box5148_14_gram56_run48.bind (run row5148Orientation.signs 2 0x60424261)) = box5148_14_gram56_run56 := by decide +kernel

private theorem box5148_14_gram56_run : box5148_14_gram54_right.bind (run row5148Orientation.signs 58 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a842a853a785a353a25362a43140314321758042a882a385a265a2a162a652a632) = box5148_14_gram56_run56 :=
  run_from_eq row5148Orientation.signs 8 50 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a842a853a785a353a25362a43140314321758042a882a385a265a2a162a652a632 box5148_14_gram56_run0_eq (run_from_eq row5148Orientation.signs 8 42 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a842a853a785a353a25362a43140314321 box5148_14_gram56_run8_eq (run_from_eq row5148Orientation.signs 8 34 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a8 box5148_14_gram56_run16_eq (run_from_eq row5148Orientation.signs 8 26 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a8 box5148_14_gram56_run24_eq (run_from_eq row5148Orientation.signs 8 18 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483 box5148_14_gram56_run32_eq (run_from_eq row5148Orientation.signs 8 10 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031 box5148_14_gram56_run40_eq (run_from_eq row5148Orientation.signs 8 2 0x604242614031642143a0a480423032a5a4838043 box5148_14_gram56_run48_eq (box5148_14_gram56_run56_eq)))))))

def box5148_14_gram56 : Tree 12 := .close 58 0x604242614031642143a0a480423032a5a4838043806240626152a0526052513250324031432142305320512042a8836585a3a483506382538532653240314321423042a853a77583a483403143214230421064a842a853a785a353a25362a43140314321758042a882a385a265a2a162a652a632
private theorem box5148_14_gram56_checked : box5148_14_gram56.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram56_run (by decide +kernel)

def box5148_14_gram54 : Tree 12 := .split 5 0x8062506287a382a3a483 2 10 (198044980524768) box5148_14_gram55 box5148_14_gram56
private theorem box5148_14_gram54_checked : box5148_14_gram54.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram54_run box5148_14_gram54_left_eq box5148_14_gram54_right_eq box5148_14_gram55_checked box5148_14_gram56_checked

private def box5148_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram53_right.bind (run row5148Orientation.signs 8 0xa53253a7758353a787a385a375a353a2))).map Grid.toRows)
private def box5148_14_gram57_run0 : Option (Grid 12) := box5148_14_gram57_run0Rows.map Grid.ofRows
private theorem box5148_14_gram57_run0_eq : (box5148_14_gram53_right.bind (run row5148Orientation.signs 8 0xa53253a7758353a787a385a375a353a2)) = box5148_14_gram57_run0 := by decide +kernel

private theorem box5148_14_gram57_run : box5148_14_gram53_right.bind (run row5148Orientation.signs 8 0xa53253a7758353a787a385a375a353a2) = box5148_14_gram57_run0 :=
  box5148_14_gram57_run0_eq

def box5148_14_gram57 : Tree 12 := .close 8 0xa53253a7758353a787a385a375a353a2
private theorem box5148_14_gram57_checked : box5148_14_gram57.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram57_run (by decide +kernel)

def box5148_14_gram53 : Tree 12 := .split 5 0x536285a265a2a652a632 3 10 (-72552324316818) box5148_14_gram54 box5148_14_gram57
private theorem box5148_14_gram53_checked : box5148_14_gram53.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram53_run box5148_14_gram53_left_eq box5148_14_gram53_right_eq box5148_14_gram54_checked box5148_14_gram57_checked

def box5148_14_gram51 : Tree 12 := .split 3 0x4210a4834031 2 10 (186760539307031) box5148_14_gram52 box5148_14_gram53
private theorem box5148_14_gram51_checked : box5148_14_gram51.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram51_run box5148_14_gram51_left_eq box5148_14_gram51_right_eq box5148_14_gram52_checked box5148_14_gram53_checked

private def box5148_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram50_right.bind (run row5148Orientation.signs 1 0x53a7))).map Grid.toRows)
private def box5148_14_gram58_run0 : Option (Grid 12) := box5148_14_gram58_run0Rows.map Grid.ofRows
private theorem box5148_14_gram58_run0_eq : (box5148_14_gram50_right.bind (run row5148Orientation.signs 1 0x53a7)) = box5148_14_gram58_run0 := by decide +kernel

private theorem box5148_14_gram58_run : box5148_14_gram50_right.bind (run row5148Orientation.signs 1 0x53a7) = box5148_14_gram58_run0 :=
  box5148_14_gram58_run0_eq

private def box5148_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram58_run0 0 0 2 10 (186760539307031) false).map Grid.toRows)
private def box5148_14_gram58_left : Option (Grid 12) := box5148_14_gram58_leftRows.map Grid.ofRows
private theorem box5148_14_gram58_left_eq : splitChild? row5148Orientation.signs box5148_14_gram58_run0 0 0 2 10 (186760539307031) false = box5148_14_gram58_left := by decide +kernel

private def box5148_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram58_run0 0 0 2 10 (186760539307031) true).map Grid.toRows)
private def box5148_14_gram58_right : Option (Grid 12) := box5148_14_gram58_rightRows.map Grid.ofRows
private theorem box5148_14_gram58_right_eq : splitChild? row5148Orientation.signs box5148_14_gram58_run0 0 0 2 10 (186760539307031) true = box5148_14_gram58_right := by decide +kernel

private def box5148_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram58_left.bind (run row5148Orientation.signs 8 0xb28682b5b5a3b2a3a3b2b8a2b5a2b3a253a2ba8253825362b83282a385a2ba32))).map Grid.toRows)
private def box5148_14_gram59_run0 : Option (Grid 12) := box5148_14_gram59_run0Rows.map Grid.ofRows
private theorem box5148_14_gram59_run0_eq : (box5148_14_gram58_left.bind (run row5148Orientation.signs 8 0xb28682b5b5a3b2a3a3b2b8a2b5a2b3a253a2ba8253825362b83282a385a2ba32)) = box5148_14_gram59_run0 := by decide +kernel

private def box5148_14_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram59_run0.bind (run row5148Orientation.signs 8 0xb28682b5b5a3b2a3a3b2b8a2b5a2b3a2))).map Grid.toRows)
private def box5148_14_gram59_run8 : Option (Grid 12) := box5148_14_gram59_run8Rows.map Grid.ofRows
private theorem box5148_14_gram59_run8_eq : (box5148_14_gram59_run0.bind (run row5148Orientation.signs 8 0xb28682b5b5a3b2a3a3b2b8a2b5a2b3a2)) = box5148_14_gram59_run8 := by decide +kernel

private theorem box5148_14_gram59_run : box5148_14_gram58_left.bind (run row5148Orientation.signs 16 0xb28682b5b5a3b2a3a3b2b8a2b5a2b3a253a2ba8253825362b83282a385a2ba32) = box5148_14_gram59_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0xb28682b5b5a3b2a3a3b2b8a2b5a2b3a253a2ba8253825362b83282a385a2ba32 box5148_14_gram59_run0_eq (box5148_14_gram59_run8_eq)

def box5148_14_gram59 : Tree 12 := .close 16 0xb28682b5b5a3b2a3a3b2b8a2b5a2b3a253a2ba8253825362b83282a385a2ba32
private theorem box5148_14_gram59_checked : box5148_14_gram59.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram59_run (by decide +kernel)

private def box5148_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram58_right.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a48340314321421042a8a4314031a13282a3a162a652))).map Grid.toRows)
private def box5148_14_gram60_run0 : Option (Grid 12) := box5148_14_gram60_run0Rows.map Grid.ofRows
private theorem box5148_14_gram60_run0_eq : (box5148_14_gram58_right.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a48340314321421042a8a4314031a13282a3a162a652)) = box5148_14_gram60_run0 := by decide +kernel

private def box5148_14_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram60_run0.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a48340314321))).map Grid.toRows)
private def box5148_14_gram60_run8 : Option (Grid 12) := box5148_14_gram60_run8Rows.map Grid.ofRows
private theorem box5148_14_gram60_run8_eq : (box5148_14_gram60_run0.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a48340314321)) = box5148_14_gram60_run8 := by decide +kernel

private def box5148_14_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram60_run8.bind (run row5148Orientation.signs 2 0x432042a3))).map Grid.toRows)
private def box5148_14_gram60_run16 : Option (Grid 12) := box5148_14_gram60_run16Rows.map Grid.ofRows
private theorem box5148_14_gram60_run16_eq : (box5148_14_gram60_run8.bind (run row5148Orientation.signs 2 0x432042a3)) = box5148_14_gram60_run16 := by decide +kernel

private theorem box5148_14_gram60_run : box5148_14_gram58_right.bind (run row5148Orientation.signs 18 0x432042a3a48340314321423042a8a48340314321421042a8a4314031a13282a3a162a652) = box5148_14_gram60_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x432042a3a48340314321423042a8a48340314321421042a8a4314031a13282a3a162a652 box5148_14_gram60_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x432042a3a48340314321423042a8a48340314321 box5148_14_gram60_run8_eq (box5148_14_gram60_run16_eq))

def box5148_14_gram60 : Tree 12 := .close 18 0x432042a3a48340314321423042a8a48340314321421042a8a4314031a13282a3a162a652
private theorem box5148_14_gram60_checked : box5148_14_gram60.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram60_run (by decide +kernel)

def box5148_14_gram58 : Tree 12 := .split 1 0x53a7 2 10 (186760539307031) box5148_14_gram59 box5148_14_gram60
private theorem box5148_14_gram58_checked : box5148_14_gram58.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram58_run box5148_14_gram58_left_eq box5148_14_gram58_right_eq box5148_14_gram59_checked box5148_14_gram60_checked

def box5148_14_gram50 : Tree 12 := .split 13 0x43818263b3628162603221303210213032102130321021303210 3 10 (-57961003630782) box5148_14_gram51 box5148_14_gram58
private theorem box5148_14_gram50_checked : box5148_14_gram50.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram50_run box5148_14_gram50_left_eq box5148_14_gram50_right_eq box5148_14_gram51_checked box5148_14_gram58_checked

def box5148_14_gram42 : Tree 12 := .split 0 0x0 2 3 (87413832796539) box5148_14_gram43 box5148_14_gram50
private theorem box5148_14_gram42_checked : box5148_14_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram42_run box5148_14_gram42_left_eq box5148_14_gram42_right_eq box5148_14_gram43_checked box5148_14_gram50_checked

def box5148_14_gram38 : Tree 12 := .split 2 0x53a7a073 2 10 (164191656871557) box5148_14_gram39 box5148_14_gram42
theorem box5148_14_gram38_checked : box5148_14_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram38_run box5148_14_gram38_left_eq box5148_14_gram38_right_eq box5148_14_gram39_checked box5148_14_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
