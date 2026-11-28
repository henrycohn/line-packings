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
private def box27719_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram33_left.bind (run row27719Orientation.signs 10 0xb1a5a05182b6a186a165ba61b261506163512160))).map Grid.toRows)
private def box27719_13_gram34_run0 : Option (Grid 12) := box27719_13_gram34_run0Rows.map Grid.ofRows
private theorem box27719_13_gram34_run0_eq : (box27719_13_gram33_left.bind (run row27719Orientation.signs 10 0xb1a5a05182b6a186a165ba61b261506163512160)) = box27719_13_gram34_run0 := by decide +kernel

private theorem box27719_13_gram34_run : box27719_13_gram33_left.bind (run row27719Orientation.signs 10 0xb1a5a05182b6a186a165ba61b261506163512160) = box27719_13_gram34_run0 :=
  box27719_13_gram34_run0_eq

private def box27719_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram34_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27719_13_gram34_left : Option (Grid 12) := box27719_13_gram34_leftRows.map Grid.ofRows
private theorem box27719_13_gram34_left_eq : splitChild? row27719Orientation.signs box27719_13_gram34_run0 0 0 0 6 (186300274118917) false = box27719_13_gram34_left := by decide +kernel

private def box27719_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram34_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27719_13_gram34_right : Option (Grid 12) := box27719_13_gram34_rightRows.map Grid.ofRows
private theorem box27719_13_gram34_right_eq : splitChild? row27719Orientation.signs box27719_13_gram34_run0 0 0 0 6 (186300274118917) true = box27719_13_gram34_right := by decide +kernel

private def box27719_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram34_left.bind (run row27719Orientation.signs 3 0xa983a3866310))).map Grid.toRows)
private def box27719_13_gram35_run0 : Option (Grid 12) := box27719_13_gram35_run0Rows.map Grid.ofRows
private theorem box27719_13_gram35_run0_eq : (box27719_13_gram34_left.bind (run row27719Orientation.signs 3 0xa983a3866310)) = box27719_13_gram35_run0 := by decide +kernel

private theorem box27719_13_gram35_run : box27719_13_gram34_left.bind (run row27719Orientation.signs 3 0xa983a3866310) = box27719_13_gram35_run0 :=
  box27719_13_gram35_run0_eq

private def box27719_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram35_run0 0 0 1 6 (54691759530919) false).map Grid.toRows)
private def box27719_13_gram35_left : Option (Grid 12) := box27719_13_gram35_leftRows.map Grid.ofRows
private theorem box27719_13_gram35_left_eq : splitChild? row27719Orientation.signs box27719_13_gram35_run0 0 0 1 6 (54691759530919) false = box27719_13_gram35_left := by decide +kernel

private def box27719_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram35_run0 0 0 1 6 (54691759530919) true).map Grid.toRows)
private def box27719_13_gram35_right : Option (Grid 12) := box27719_13_gram35_rightRows.map Grid.ofRows
private theorem box27719_13_gram35_right_eq : splitChild? row27719Orientation.signs box27719_13_gram35_run0 0 0 1 6 (54691759530919) true = box27719_13_gram35_right := by decide +kernel

private def box27719_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram35_left.bind (run row27719Orientation.signs 32 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b2615261b061a051602121b0b490a490a3b8b3a842a752b6a186a2b5b065a953b16286b1b2615261b061a051b321602121b0a4903210a3b8b3a852b681a6a386a186ba65b365b065a953a653b16286b1b261b061a0516021a9b021b0b4105310a3b8b3a8b1a5ba65b365b165a165b065a1638163a6535361b2615061635121606310))).map Grid.toRows)
private def box27719_13_gram36_run0 : Option (Grid 12) := box27719_13_gram36_run0Rows.map Grid.ofRows
private theorem box27719_13_gram36_run0_eq : (box27719_13_gram35_left.bind (run row27719Orientation.signs 32 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b2615261b061a051602121b0b490a490a3b8b3a842a752b6a186a2b5b065a953b16286b1b2615261b061a051b321602121b0a4903210a3b8b3a852b681a6a386a186ba65b365b065a953a653b16286b1b261b061a0516021a9b021b0b4105310a3b8b3a8b1a5ba65b365b165a165b065a1638163a6535361b2615061635121606310)) = box27719_13_gram36_run0 := by decide +kernel

private def box27719_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram36_run0.bind (run row27719Orientation.signs 32 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b2615261b061a051602121b0b490a490a3b8b3a842a752b6a186a2b5b065a953b16286b1b2615261b061a051b321602121b0a4903210a3b8b3a852b681a6a386a186))).map Grid.toRows)
private def box27719_13_gram36_run32 : Option (Grid 12) := box27719_13_gram36_run32Rows.map Grid.ofRows
private theorem box27719_13_gram36_run32_eq : (box27719_13_gram36_run0.bind (run row27719Orientation.signs 32 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b2615261b061a051602121b0b490a490a3b8b3a842a752b6a186a2b5b065a953b16286b1b2615261b061a051b321602121b0a4903210a3b8b3a852b681a6a386a186)) = box27719_13_gram36_run32 := by decide +kernel

private def box27719_13_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram36_run32.bind (run row27719Orientation.signs 24 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b261))).map Grid.toRows)
private def box27719_13_gram36_run64 : Option (Grid 12) := box27719_13_gram36_run64Rows.map Grid.ofRows
private theorem box27719_13_gram36_run64_eq : (box27719_13_gram36_run32.bind (run row27719Orientation.signs 24 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b261)) = box27719_13_gram36_run64 := by decide +kernel

private theorem box27719_13_gram36_run : box27719_13_gram35_left.bind (run row27719Orientation.signs 88 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b2615261b061a051602121b0b490a490a3b8b3a842a752b6a186a2b5b065a953b16286b1b2615261b061a051b321602121b0a4903210a3b8b3a852b681a6a386a186ba65b365b065a953a653b16286b1b261b061a0516021a9b021b0b4105310a3b8b3a8b1a5ba65b365b165a165b065a1638163a6535361b2615061635121606310) = box27719_13_gram36_run64 :=
  run_from_eq row27719Orientation.signs 32 56 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b2615261b061a051602121b0b490a490a3b8b3a842a752b6a186a2b5b065a953b16286b1b2615261b061a051b321602121b0a4903210a3b8b3a852b681a6a386a186ba65b365b065a953a653b16286b1b261b061a0516021a9b021b0b4105310a3b8b3a8b1a5ba65b365b165a165b065a1638163a6535361b2615061635121606310 box27719_13_gram36_run0_eq (run_from_eq row27719Orientation.signs 32 24 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b2615261b061a051602121b0b490a490a3b8b3a842a752b6a186a2b5b065a953b16286b1b2615261b061a051b321602121b0a4903210a3b8b3a852b681a6a386a186 box27719_13_gram36_run32_eq (box27719_13_gram36_run64_eq))

def box27719_13_gram36 : Tree 12 := .close 88 0x432121b0321043b942a7a2b5b162b26152613261b421b32121b0a490321042a752b6a2b5b065a95343b2b16242b1b2615261b061a051602121b0b490a490a3b8b3a842a752b6a186a2b5b065a953b16286b1b2615261b061a051b321602121b0a4903210a3b8b3a852b681a6a386a186ba65b365b065a953a653b16286b1b261b061a0516021a9b021b0b4105310a3b8b3a8b1a5ba65b365b165a165b065a1638163a6535361b2615061635121606310
private theorem box27719_13_gram36_checked : box27719_13_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram36_run (by decide +kernel)

private def box27719_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram35_right.bind (run row27719Orientation.signs 7 0x92b686b1b165b06596a381636310))).map Grid.toRows)
private def box27719_13_gram37_run0 : Option (Grid 12) := box27719_13_gram37_run0Rows.map Grid.ofRows
private theorem box27719_13_gram37_run0_eq : (box27719_13_gram35_right.bind (run row27719Orientation.signs 7 0x92b686b1b165b06596a381636310)) = box27719_13_gram37_run0 := by decide +kernel

private theorem box27719_13_gram37_run : box27719_13_gram35_right.bind (run row27719Orientation.signs 7 0x92b686b1b165b06596a381636310) = box27719_13_gram37_run0 :=
  box27719_13_gram37_run0_eq

private def box27719_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram37_run0 0 0 0 6 (174970418260589) false).map Grid.toRows)
private def box27719_13_gram37_left : Option (Grid 12) := box27719_13_gram37_leftRows.map Grid.ofRows
private theorem box27719_13_gram37_left_eq : splitChild? row27719Orientation.signs box27719_13_gram37_run0 0 0 0 6 (174970418260589) false = box27719_13_gram37_left := by decide +kernel

private def box27719_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram37_run0 0 0 0 6 (174970418260589) true).map Grid.toRows)
private def box27719_13_gram37_right : Option (Grid 12) := box27719_13_gram37_rightRows.map Grid.ofRows
private theorem box27719_13_gram37_right_eq : splitChild? row27719Orientation.signs box27719_13_gram37_run0 0 0 0 6 (174970418260589) true = box27719_13_gram37_right := by decide +kernel

private def box27719_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram37_left.bind (run row27719Orientation.signs 18 0xa490a083a9538061a38686b1816386b1816386b1816386b1a9b0ba658163a653b0616310))).map Grid.toRows)
private def box27719_13_gram38_run0 : Option (Grid 12) := box27719_13_gram38_run0Rows.map Grid.ofRows
private theorem box27719_13_gram38_run0_eq : (box27719_13_gram37_left.bind (run row27719Orientation.signs 18 0xa490a083a9538061a38686b1816386b1816386b1816386b1a9b0ba658163a653b0616310)) = box27719_13_gram38_run0 := by decide +kernel

private theorem box27719_13_gram38_run : box27719_13_gram37_left.bind (run row27719Orientation.signs 18 0xa490a083a9538061a38686b1816386b1816386b1816386b1a9b0ba658163a653b0616310) = box27719_13_gram38_run0 :=
  box27719_13_gram38_run0_eq

private def box27719_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram38_run0 0 0 1 6 (65630111940569) false).map Grid.toRows)
private def box27719_13_gram38_left : Option (Grid 12) := box27719_13_gram38_leftRows.map Grid.ofRows
private theorem box27719_13_gram38_left_eq : splitChild? row27719Orientation.signs box27719_13_gram38_run0 0 0 1 6 (65630111940569) false = box27719_13_gram38_left := by decide +kernel

private def box27719_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram38_run0 0 0 1 6 (65630111940569) true).map Grid.toRows)
private def box27719_13_gram38_right : Option (Grid 12) := box27719_13_gram38_rightRows.map Grid.ofRows
private theorem box27719_13_gram38_right_eq : splitChild? row27719Orientation.signs box27719_13_gram38_run0 0 0 1 6 (65630111940569) true = box27719_13_gram38_right := by decide +kernel

private def box27719_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram38_left.bind (run row27719Orientation.signs 32 0xb09490a3a083a95340b242b18061b42121b0b490a94042a7a386a283a0838163a47286b182b142b140b1b261a261b0618061a251a05121b0b490a490321042a7a386a186a2b5ba65b165a165a065a0838163a65386b15361b26152613261b0618061506121606310))).map Grid.toRows)
private def box27719_13_gram39_run0 : Option (Grid 12) := box27719_13_gram39_run0Rows.map Grid.ofRows
private theorem box27719_13_gram39_run0_eq : (box27719_13_gram38_left.bind (run row27719Orientation.signs 32 0xb09490a3a083a95340b242b18061b42121b0b490a94042a7a386a283a0838163a47286b182b142b140b1b261a261b0618061a251a05121b0b490a490321042a7a386a186a2b5ba65b165a165a065a0838163a65386b15361b26152613261b0618061506121606310)) = box27719_13_gram39_run0 := by decide +kernel

private def box27719_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram39_run0.bind (run row27719Orientation.signs 20 0xb09490a3a083a95340b242b18061b42121b0b490a94042a7a386a283a0838163a47286b182b142b1))).map Grid.toRows)
private def box27719_13_gram39_run32 : Option (Grid 12) := box27719_13_gram39_run32Rows.map Grid.ofRows
private theorem box27719_13_gram39_run32_eq : (box27719_13_gram39_run0.bind (run row27719Orientation.signs 20 0xb09490a3a083a95340b242b18061b42121b0b490a94042a7a386a283a0838163a47286b182b142b1)) = box27719_13_gram39_run32 := by decide +kernel

private theorem box27719_13_gram39_run : box27719_13_gram38_left.bind (run row27719Orientation.signs 52 0xb09490a3a083a95340b242b18061b42121b0b490a94042a7a386a283a0838163a47286b182b142b140b1b261a261b0618061a251a05121b0b490a490321042a7a386a186a2b5ba65b165a165a065a0838163a65386b15361b26152613261b0618061506121606310) = box27719_13_gram39_run32 :=
  run_from_eq row27719Orientation.signs 32 20 0xb09490a3a083a95340b242b18061b42121b0b490a94042a7a386a283a0838163a47286b182b142b140b1b261a261b0618061a251a05121b0b490a490321042a7a386a186a2b5ba65b165a165a065a0838163a65386b15361b26152613261b0618061506121606310 box27719_13_gram39_run0_eq (box27719_13_gram39_run32_eq)

def box27719_13_gram39 : Tree 12 := .close 52 0xb09490a3a083a95340b242b18061b42121b0b490a94042a7a386a283a0838163a47286b182b142b140b1b261a261b0618061a251a05121b0b490a490321042a7a386a186a2b5ba65b165a165a065a0838163a65386b15361b26152613261b0618061506121606310
private theorem box27719_13_gram39_checked : box27719_13_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram39_run (by decide +kernel)

private def box27719_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram38_right.bind (run row27719Orientation.signs 32 0xb42121b0b49042a7a2b5ba65a65340b242b140b1b2615261b06121b0b490a490531042a7a2b5ba65b165a083a953a6535361b2615261b0618061506121606310))).map Grid.toRows)
private def box27719_13_gram40_run0 : Option (Grid 12) := box27719_13_gram40_run0Rows.map Grid.ofRows
private theorem box27719_13_gram40_run0_eq : (box27719_13_gram38_right.bind (run row27719Orientation.signs 32 0xb42121b0b49042a7a2b5ba65a65340b242b140b1b2615261b06121b0b490a490531042a7a2b5ba65b165a083a953a6535361b2615261b0618061506121606310)) = box27719_13_gram40_run0 := by decide +kernel

private theorem box27719_13_gram40_run : box27719_13_gram38_right.bind (run row27719Orientation.signs 32 0xb42121b0b49042a7a2b5ba65a65340b242b140b1b2615261b06121b0b490a490531042a7a2b5ba65b165a083a953a6535361b2615261b0618061506121606310) = box27719_13_gram40_run0 :=
  box27719_13_gram40_run0_eq

def box27719_13_gram40 : Tree 12 := .close 32 0xb42121b0b49042a7a2b5ba65a65340b242b140b1b2615261b06121b0b490a490531042a7a2b5ba65b165a083a953a6535361b2615261b0618061506121606310
private theorem box27719_13_gram40_checked : box27719_13_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram40_run (by decide +kernel)

def box27719_13_gram38 : Tree 12 := .split 18 0xa490a083a9538061a38686b1816386b1816386b1816386b1a9b0ba658163a653b0616310 1 6 (65630111940569) box27719_13_gram39 box27719_13_gram40
private theorem box27719_13_gram38_checked : box27719_13_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram38_run box27719_13_gram38_left_eq box27719_13_gram38_right_eq box27719_13_gram39_checked box27719_13_gram40_checked

private def box27719_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram37_right.bind (run row27719Orientation.signs 21 0x321052b691b6a3868163a65386b1b261a051a983816386b1b4105310a386b06581639653506121606310))).map Grid.toRows)
private def box27719_13_gram41_run0 : Option (Grid 12) := box27719_13_gram41_run0Rows.map Grid.ofRows
private theorem box27719_13_gram41_run0_eq : (box27719_13_gram37_right.bind (run row27719Orientation.signs 21 0x321052b691b6a3868163a65386b1b261a051a983816386b1b4105310a386b06581639653506121606310)) = box27719_13_gram41_run0 := by decide +kernel

private theorem box27719_13_gram41_run : box27719_13_gram37_right.bind (run row27719Orientation.signs 21 0x321052b691b6a3868163a65386b1b261a051a983816386b1b4105310a386b06581639653506121606310) = box27719_13_gram41_run0 :=
  box27719_13_gram41_run0_eq

private def box27719_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram41_run0 0 0 1 6 (65630111940569) false).map Grid.toRows)
private def box27719_13_gram41_left : Option (Grid 12) := box27719_13_gram41_leftRows.map Grid.ofRows
private theorem box27719_13_gram41_left_eq : splitChild? row27719Orientation.signs box27719_13_gram41_run0 0 0 1 6 (65630111940569) false = box27719_13_gram41_left := by decide +kernel

private def box27719_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram41_run0 0 0 1 6 (65630111940569) true).map Grid.toRows)
private def box27719_13_gram41_right : Option (Grid 12) := box27719_13_gram41_rightRows.map Grid.ofRows
private theorem box27719_13_gram41_right_eq : splitChild? row27719Orientation.signs box27719_13_gram41_run0 0 0 1 6 (65630111940569) true = box27719_13_gram41_right := by decide +kernel

private def box27719_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram41_left.bind (run row27719Orientation.signs 32 0xb29492b3b39242b192419231b421b32192b021b0321042a791b6a28391b282b142b1b261b061963121b0b490a490321091b6a386b165b065a065a0838163a953a653925386b15361b2613261b06180615061963121606310))).map Grid.toRows)
private def box27719_13_gram42_run0 : Option (Grid 12) := box27719_13_gram42_run0Rows.map Grid.ofRows
private theorem box27719_13_gram42_run0_eq : (box27719_13_gram41_left.bind (run row27719Orientation.signs 32 0xb29492b3b39242b192419231b421b32192b021b0321042a791b6a28391b282b142b1b261b061963121b0b490a490321091b6a386b165b065a065a0838163a953a653925386b15361b2613261b06180615061963121606310)) = box27719_13_gram42_run0 := by decide +kernel

private def box27719_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram42_run0.bind (run row27719Orientation.signs 12 0xb29492b3b39242b192419231b421b32192b021b0321042a7))).map Grid.toRows)
private def box27719_13_gram42_run32 : Option (Grid 12) := box27719_13_gram42_run32Rows.map Grid.ofRows
private theorem box27719_13_gram42_run32_eq : (box27719_13_gram42_run0.bind (run row27719Orientation.signs 12 0xb29492b3b39242b192419231b421b32192b021b0321042a7)) = box27719_13_gram42_run32 := by decide +kernel

private theorem box27719_13_gram42_run : box27719_13_gram41_left.bind (run row27719Orientation.signs 44 0xb29492b3b39242b192419231b421b32192b021b0321042a791b6a28391b282b142b1b261b061963121b0b490a490321091b6a386b165b065a065a0838163a953a653925386b15361b2613261b06180615061963121606310) = box27719_13_gram42_run32 :=
  run_from_eq row27719Orientation.signs 32 12 0xb29492b3b39242b192419231b421b32192b021b0321042a791b6a28391b282b142b1b261b061963121b0b490a490321091b6a386b165b065a065a0838163a953a653925386b15361b2613261b06180615061963121606310 box27719_13_gram42_run0_eq (box27719_13_gram42_run32_eq)

def box27719_13_gram42 : Tree 12 := .close 44 0xb29492b3b39242b192419231b421b32192b021b0321042a791b6a28391b282b142b1b261b061963121b0b490a490321091b6a386b165b065a065a0838163a953a653925386b15361b2613261b06180615061963121606310
private theorem box27719_13_gram42_checked : box27719_13_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram42_run (by decide +kernel)

private def box27719_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram41_right.bind (run row27719Orientation.signs 32 0xb192914242b192419231b42192b021b0b490321042a7a28391b282b142b140b1b261b061923121b0b490a490321091b6a386b165a0838163a953a6535361b2613261b0618061963121606310))).map Grid.toRows)
private def box27719_13_gram43_run0 : Option (Grid 12) := box27719_13_gram43_run0Rows.map Grid.ofRows
private theorem box27719_13_gram43_run0_eq : (box27719_13_gram41_right.bind (run row27719Orientation.signs 32 0xb192914242b192419231b42192b021b0b490321042a7a28391b282b142b140b1b261b061923121b0b490a490321091b6a386b165a0838163a953a6535361b2613261b0618061963121606310)) = box27719_13_gram43_run0 := by decide +kernel

private def box27719_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram43_run0.bind (run row27719Orientation.signs 6 0xb192914242b192419231b421))).map Grid.toRows)
private def box27719_13_gram43_run32 : Option (Grid 12) := box27719_13_gram43_run32Rows.map Grid.ofRows
private theorem box27719_13_gram43_run32_eq : (box27719_13_gram43_run0.bind (run row27719Orientation.signs 6 0xb192914242b192419231b421)) = box27719_13_gram43_run32 := by decide +kernel

private theorem box27719_13_gram43_run : box27719_13_gram41_right.bind (run row27719Orientation.signs 38 0xb192914242b192419231b42192b021b0b490321042a7a28391b282b142b140b1b261b061923121b0b490a490321091b6a386b165a0838163a953a6535361b2613261b0618061963121606310) = box27719_13_gram43_run32 :=
  run_from_eq row27719Orientation.signs 32 6 0xb192914242b192419231b42192b021b0b490321042a7a28391b282b142b140b1b261b061923121b0b490a490321091b6a386b165a0838163a953a6535361b2613261b0618061963121606310 box27719_13_gram43_run0_eq (box27719_13_gram43_run32_eq)

def box27719_13_gram43 : Tree 12 := .close 38 0xb192914242b192419231b42192b021b0b490321042a7a28391b282b142b140b1b261b061923121b0b490a490321091b6a386b165a0838163a953a6535361b2613261b0618061963121606310
private theorem box27719_13_gram43_checked : box27719_13_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram43_run (by decide +kernel)

def box27719_13_gram41 : Tree 12 := .split 21 0x321052b691b6a3868163a65386b1b261a051a983816386b1b4105310a386b06581639653506121606310 1 6 (65630111940569) box27719_13_gram42 box27719_13_gram43
private theorem box27719_13_gram41_checked : box27719_13_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram41_run box27719_13_gram41_left_eq box27719_13_gram41_right_eq box27719_13_gram42_checked box27719_13_gram43_checked

def box27719_13_gram37 : Tree 12 := .split 7 0x92b686b1b165b06596a381636310 0 6 (174970418260589) box27719_13_gram38 box27719_13_gram41
private theorem box27719_13_gram37_checked : box27719_13_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram37_run box27719_13_gram37_left_eq box27719_13_gram37_right_eq box27719_13_gram38_checked box27719_13_gram41_checked

def box27719_13_gram35 : Tree 12 := .split 3 0xa983a3866310 1 6 (54691759530919) box27719_13_gram36 box27719_13_gram37
private theorem box27719_13_gram35_checked : box27719_13_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram35_run box27719_13_gram35_left_eq box27719_13_gram35_right_eq box27719_13_gram36_checked box27719_13_gram37_checked

private def box27719_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram34_right.bind (run row27719Orientation.signs 32 0x419391b2b26192419231432192b021b0321043b942a791b6a486a263a65391b286b184b164b143b142b13261b0619631643192318421b3216321602142b021b0b490b4106310321091b6a3868163965386b143b182b1b261b0616321602121b09650631053103210b165b0658163b261b06150616021216092306120641063103210))).map Grid.toRows)
private def box27719_13_gram44_run0 : Option (Grid 12) := box27719_13_gram44_run0Rows.map Grid.ofRows
private theorem box27719_13_gram44_run0_eq : (box27719_13_gram34_right.bind (run row27719Orientation.signs 32 0x419391b2b26192419231432192b021b0321043b942a791b6a486a263a65391b286b184b164b143b142b13261b0619631643192318421b3216321602142b021b0b490b4106310321091b6a3868163965386b143b182b1b261b0616321602121b09650631053103210b165b0658163b261b06150616021216092306120641063103210)) = box27719_13_gram44_run0 := by decide +kernel

private def box27719_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram44_run0.bind (run row27719Orientation.signs 32 0x419391b2b26192419231432192b021b0321043b942a791b6a486a263a65391b286b184b164b143b142b13261b0619631643192318421b3216321602142b021b0b490))).map Grid.toRows)
private def box27719_13_gram44_run32 : Option (Grid 12) := box27719_13_gram44_run32Rows.map Grid.ofRows
private theorem box27719_13_gram44_run32_eq : (box27719_13_gram44_run0.bind (run row27719Orientation.signs 32 0x419391b2b26192419231432192b021b0321043b942a791b6a486a263a65391b286b184b164b143b142b13261b0619631643192318421b3216321602142b021b0b490)) = box27719_13_gram44_run32 := by decide +kernel

private def box27719_13_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram44_run32.bind (run row27719Orientation.signs 1 0x4193))).map Grid.toRows)
private def box27719_13_gram44_run64 : Option (Grid 12) := box27719_13_gram44_run64Rows.map Grid.ofRows
private theorem box27719_13_gram44_run64_eq : (box27719_13_gram44_run32.bind (run row27719Orientation.signs 1 0x4193)) = box27719_13_gram44_run64 := by decide +kernel

private theorem box27719_13_gram44_run : box27719_13_gram34_right.bind (run row27719Orientation.signs 65 0x419391b2b26192419231432192b021b0321043b942a791b6a486a263a65391b286b184b164b143b142b13261b0619631643192318421b3216321602142b021b0b490b4106310321091b6a3868163965386b143b182b1b261b0616321602121b09650631053103210b165b0658163b261b06150616021216092306120641063103210) = box27719_13_gram44_run64 :=
  run_from_eq row27719Orientation.signs 32 33 0x419391b2b26192419231432192b021b0321043b942a791b6a486a263a65391b286b184b164b143b142b13261b0619631643192318421b3216321602142b021b0b490b4106310321091b6a3868163965386b143b182b1b261b0616321602121b09650631053103210b165b0658163b261b06150616021216092306120641063103210 box27719_13_gram44_run0_eq (run_from_eq row27719Orientation.signs 32 1 0x419391b2b26192419231432192b021b0321043b942a791b6a486a263a65391b286b184b164b143b142b13261b0619631643192318421b3216321602142b021b0b490 box27719_13_gram44_run32_eq (box27719_13_gram44_run64_eq))

def box27719_13_gram44 : Tree 12 := .close 65 0x419391b2b26192419231432192b021b0321043b942a791b6a486a263a65391b286b184b164b143b142b13261b0619631643192318421b3216321602142b021b0b490b4106310321091b6a3868163965386b143b182b1b261b0616321602121b09650631053103210b165b0658163b261b06150616021216092306120641063103210
private theorem box27719_13_gram44_checked : box27719_13_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram44_run (by decide +kernel)

def box27719_13_gram34 : Tree 12 := .split 10 0xb1a5a05182b6a186a165ba61b261506163512160 0 6 (186300274118917) box27719_13_gram35 box27719_13_gram44
theorem box27719_13_gram34_checked : box27719_13_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram34_run box27719_13_gram34_left_eq box27719_13_gram34_right_eq box27719_13_gram35_checked box27719_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
