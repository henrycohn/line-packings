module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

/-! # Gram checks for row 27719 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram9_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27719_12_gram27_run0 : Option (Grid 12) := box27719_12_gram27_run0Rows.map Grid.ofRows
private theorem box27719_12_gram27_run0_eq : (box27719_12_gram9_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_12_gram27_run0 := by decide +kernel

private theorem box27719_12_gram27_run : box27719_12_gram9_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_12_gram27_run0 :=
  box27719_12_gram27_run0_eq

private def box27719_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram27_run0 0 0 1 6 (75782169123725) false).map Grid.toRows)
private def box27719_12_gram27_left : Option (Grid 12) := box27719_12_gram27_leftRows.map Grid.ofRows
private theorem box27719_12_gram27_left_eq : splitChild? row27719Orientation.signs box27719_12_gram27_run0 0 0 1 6 (75782169123725) false = box27719_12_gram27_left := by decide +kernel

private def box27719_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram27_run0 0 0 1 6 (75782169123725) true).map Grid.toRows)
private def box27719_12_gram27_right : Option (Grid 12) := box27719_12_gram27_rightRows.map Grid.ofRows
private theorem box27719_12_gram27_right_eq : splitChild? row27719Orientation.signs box27719_12_gram27_run0 0 0 1 6 (75782169123725) true = box27719_12_gram27_right := by decide +kernel

private def box27719_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram27_left.bind (run row27719Orientation.signs 6 0xa05182b6a165b26150612160))).map Grid.toRows)
private def box27719_12_gram28_run0 : Option (Grid 12) := box27719_12_gram28_run0Rows.map Grid.ofRows
private theorem box27719_12_gram28_run0_eq : (box27719_12_gram27_left.bind (run row27719Orientation.signs 6 0xa05182b6a165b26150612160)) = box27719_12_gram28_run0 := by decide +kernel

private theorem box27719_12_gram28_run : box27719_12_gram27_left.bind (run row27719Orientation.signs 6 0xa05182b6a165b26150612160) = box27719_12_gram28_run0 :=
  box27719_12_gram28_run0_eq

private def box27719_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram28_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27719_12_gram28_left : Option (Grid 12) := box27719_12_gram28_leftRows.map Grid.ofRows
private theorem box27719_12_gram28_left_eq : splitChild? row27719Orientation.signs box27719_12_gram28_run0 0 0 0 6 (185840251373117) false = box27719_12_gram28_left := by decide +kernel

private def box27719_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram28_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27719_12_gram28_right : Option (Grid 12) := box27719_12_gram28_rightRows.map Grid.ofRows
private theorem box27719_12_gram28_right_eq : splitChild? row27719Orientation.signs box27719_12_gram28_run0 0 0 0 6 (185840251373117) true = box27719_12_gram28_right := by decide +kernel

private def box27719_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram28_left.bind (run row27719Orientation.signs 3 0xa983a3866310))).map Grid.toRows)
private def box27719_12_gram29_run0 : Option (Grid 12) := box27719_12_gram29_run0Rows.map Grid.ofRows
private theorem box27719_12_gram29_run0_eq : (box27719_12_gram28_left.bind (run row27719Orientation.signs 3 0xa983a3866310)) = box27719_12_gram29_run0 := by decide +kernel

private theorem box27719_12_gram29_run : box27719_12_gram28_left.bind (run row27719Orientation.signs 3 0xa983a3866310) = box27719_12_gram29_run0 :=
  box27719_12_gram29_run0_eq

private def box27719_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram29_run0 0 0 1 6 (53862461826986) false).map Grid.toRows)
private def box27719_12_gram29_left : Option (Grid 12) := box27719_12_gram29_leftRows.map Grid.ofRows
private theorem box27719_12_gram29_left_eq : splitChild? row27719Orientation.signs box27719_12_gram29_run0 0 0 1 6 (53862461826986) false = box27719_12_gram29_left := by decide +kernel

private def box27719_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram29_run0 0 0 1 6 (53862461826986) true).map Grid.toRows)
private def box27719_12_gram29_right : Option (Grid 12) := box27719_12_gram29_rightRows.map Grid.ofRows
private theorem box27719_12_gram29_right_eq : splitChild? row27719Orientation.signs box27719_12_gram29_run0 0 0 1 6 (53862461826986) true = box27719_12_gram29_right := by decide +kernel

private def box27719_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram29_left.bind (run row27719Orientation.signs 32 0x431043b943b240b2b421b32142b021b0b490321042a7a2b5b162b26121b0a49052b6ba65b065a953a653b162b261a0516021a9b021b0b4105310a3b8b3a8a186b1a5ba65b365b165a165b065a163a653ba615361b26152615061635121606310))).map Grid.toRows)
private def box27719_12_gram30_run0 : Option (Grid 12) := box27719_12_gram30_run0Rows.map Grid.ofRows
private theorem box27719_12_gram30_run0_eq : (box27719_12_gram29_left.bind (run row27719Orientation.signs 32 0x431043b943b240b2b421b32142b021b0b490321042a7a2b5b162b26121b0a49052b6ba65b065a953a653b162b261a0516021a9b021b0b4105310a3b8b3a8a186b1a5ba65b365b165a165b065a163a653ba615361b26152615061635121606310)) = box27719_12_gram30_run0 := by decide +kernel

private def box27719_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram30_run0.bind (run row27719Orientation.signs 16 0x431043b943b240b2b421b32142b021b0b490321042a7a2b5b162b26121b0a490))).map Grid.toRows)
private def box27719_12_gram30_run32 : Option (Grid 12) := box27719_12_gram30_run32Rows.map Grid.ofRows
private theorem box27719_12_gram30_run32_eq : (box27719_12_gram30_run0.bind (run row27719Orientation.signs 16 0x431043b943b240b2b421b32142b021b0b490321042a7a2b5b162b26121b0a490)) = box27719_12_gram30_run32 := by decide +kernel

private theorem box27719_12_gram30_run : box27719_12_gram29_left.bind (run row27719Orientation.signs 48 0x431043b943b240b2b421b32142b021b0b490321042a7a2b5b162b26121b0a49052b6ba65b065a953a653b162b261a0516021a9b021b0b4105310a3b8b3a8a186b1a5ba65b365b165a165b065a163a653ba615361b26152615061635121606310) = box27719_12_gram30_run32 :=
  run_from_eq row27719Orientation.signs 32 16 0x431043b943b240b2b421b32142b021b0b490321042a7a2b5b162b26121b0a49052b6ba65b065a953a653b162b261a0516021a9b021b0b4105310a3b8b3a8a186b1a5ba65b365b165a165b065a163a653ba615361b26152615061635121606310 box27719_12_gram30_run0_eq (box27719_12_gram30_run32_eq)

def box27719_12_gram30 : Tree 12 := .close 48 0x431043b943b240b2b421b32142b021b0b490321042a7a2b5b162b26121b0a49052b6ba65b065a953a653b162b261a0516021a9b021b0b4105310a3b8b3a8a186b1a5ba65b365b165a165b065a163a653ba615361b26152615061635121606310
private theorem box27719_12_gram30_checked : box27719_12_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram30_run (by decide +kernel)

private def box27719_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram29_right.bind (run row27719Orientation.signs 11 0x84b9a051b490b41092b686b1ba61b061b165b0655061))).map Grid.toRows)
private def box27719_12_gram31_run0 : Option (Grid 12) := box27719_12_gram31_run0Rows.map Grid.ofRows
private theorem box27719_12_gram31_run0_eq : (box27719_12_gram29_right.bind (run row27719Orientation.signs 11 0x84b9a051b490b41092b686b1ba61b061b165b0655061)) = box27719_12_gram31_run0 := by decide +kernel

private theorem box27719_12_gram31_run : box27719_12_gram29_right.bind (run row27719Orientation.signs 11 0x84b9a051b490b41092b686b1ba61b061b165b0655061) = box27719_12_gram31_run0 :=
  box27719_12_gram31_run0_eq

private def box27719_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram31_run0 0 0 0 6 (174465102095355) false).map Grid.toRows)
private def box27719_12_gram31_left : Option (Grid 12) := box27719_12_gram31_leftRows.map Grid.ofRows
private theorem box27719_12_gram31_left_eq : splitChild? row27719Orientation.signs box27719_12_gram31_run0 0 0 0 6 (174465102095355) false = box27719_12_gram31_left := by decide +kernel

private def box27719_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram31_run0 0 0 0 6 (174465102095355) true).map Grid.toRows)
private def box27719_12_gram31_right : Option (Grid 12) := box27719_12_gram31_rightRows.map Grid.ofRows
private theorem box27719_12_gram31_right_eq : splitChild? row27719Orientation.signs box27719_12_gram31_run0 0 0 0 6 (174465102095355) true = box27719_12_gram31_right := by decide +kernel

private def box27719_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram31_left.bind (run row27719Orientation.signs 32 0x42a7a490a0838163a95340b2a472806142a7a38686b1b7a0a490a0838163a95386b18061a386a2b5816386b1a9b042b0b49052b6ba65a0838163a653b2615261b061806121606310))).map Grid.toRows)
private def box27719_12_gram32_run0 : Option (Grid 12) := box27719_12_gram32_run0Rows.map Grid.ofRows
private theorem box27719_12_gram32_run0_eq : (box27719_12_gram31_left.bind (run row27719Orientation.signs 32 0x42a7a490a0838163a95340b2a472806142a7a38686b1b7a0a490a0838163a95386b18061a386a2b5816386b1a9b042b0b49052b6ba65a0838163a653b2615261b061806121606310)) = box27719_12_gram32_run0 := by decide +kernel

private def box27719_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram32_run0.bind (run row27719Orientation.signs 4 0x42a7a490a0838163))).map Grid.toRows)
private def box27719_12_gram32_run32 : Option (Grid 12) := box27719_12_gram32_run32Rows.map Grid.ofRows
private theorem box27719_12_gram32_run32_eq : (box27719_12_gram32_run0.bind (run row27719Orientation.signs 4 0x42a7a490a0838163)) = box27719_12_gram32_run32 := by decide +kernel

private theorem box27719_12_gram32_run : box27719_12_gram31_left.bind (run row27719Orientation.signs 36 0x42a7a490a0838163a95340b2a472806142a7a38686b1b7a0a490a0838163a95386b18061a386a2b5816386b1a9b042b0b49052b6ba65a0838163a653b2615261b061806121606310) = box27719_12_gram32_run32 :=
  run_from_eq row27719Orientation.signs 32 4 0x42a7a490a0838163a95340b2a472806142a7a38686b1b7a0a490a0838163a95386b18061a386a2b5816386b1a9b042b0b49052b6ba65a0838163a653b2615261b061806121606310 box27719_12_gram32_run0_eq (box27719_12_gram32_run32_eq)

private def box27719_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram32_run32 0 0 1 6 (64822315475355) false).map Grid.toRows)
private def box27719_12_gram32_left : Option (Grid 12) := box27719_12_gram32_leftRows.map Grid.ofRows
private theorem box27719_12_gram32_left_eq : splitChild? row27719Orientation.signs box27719_12_gram32_run32 0 0 1 6 (64822315475355) false = box27719_12_gram32_left := by decide +kernel

private def box27719_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram32_run32 0 0 1 6 (64822315475355) true).map Grid.toRows)
private def box27719_12_gram32_right : Option (Grid 12) := box27719_12_gram32_rightRows.map Grid.ofRows
private theorem box27719_12_gram32_right_eq : splitChild? row27719Orientation.signs box27719_12_gram32_run32 0 0 1 6 (64822315475355) true = box27719_12_gram32_right := by decide +kernel

private def box27719_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram32_left.bind (run row27719Orientation.signs 32 0xb094908340b242b140b1b261b06180619841b421842121b0b49042a791b6a2b5ba65b16596a38163a65340b286b184b182b142b15361b2618261b061b4902160a9406310))).map Grid.toRows)
private def box27719_12_gram33_run0 : Option (Grid 12) := box27719_12_gram33_run0Rows.map Grid.ofRows
private theorem box27719_12_gram33_run0_eq : (box27719_12_gram32_left.bind (run row27719Orientation.signs 32 0xb094908340b242b140b1b261b06180619841b421842121b0b49042a791b6a2b5ba65b16596a38163a65340b286b184b182b142b15361b2618261b061b4902160a9406310)) = box27719_12_gram33_run0 := by decide +kernel

private def box27719_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram33_run0.bind (run row27719Orientation.signs 2 0xb0949083))).map Grid.toRows)
private def box27719_12_gram33_run32 : Option (Grid 12) := box27719_12_gram33_run32Rows.map Grid.ofRows
private theorem box27719_12_gram33_run32_eq : (box27719_12_gram33_run0.bind (run row27719Orientation.signs 2 0xb0949083)) = box27719_12_gram33_run32 := by decide +kernel

private theorem box27719_12_gram33_run : box27719_12_gram32_left.bind (run row27719Orientation.signs 34 0xb094908340b242b140b1b261b06180619841b421842121b0b49042a791b6a2b5ba65b16596a38163a65340b286b184b182b142b15361b2618261b061b4902160a9406310) = box27719_12_gram33_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0xb094908340b242b140b1b261b06180619841b421842121b0b49042a791b6a2b5ba65b16596a38163a65340b286b184b182b142b15361b2618261b061b4902160a9406310 box27719_12_gram33_run0_eq (box27719_12_gram33_run32_eq)

def box27719_12_gram33 : Tree 12 := .close 34 0xb094908340b242b140b1b261b06180619841b421842121b0b49042a791b6a2b5ba65b16596a38163a65340b286b184b182b142b15361b2618261b061b4902160a9406310
private theorem box27719_12_gram33_checked : box27719_12_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram33_run (by decide +kernel)

private def box27719_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram32_right.bind (run row27719Orientation.signs 32 0xa074a05454b270b240b2a472b742b04242b140b15261b061b241b421542121b0b490a49042a7a2b5ba65b165a274a083a953a65354b240b242b15361b2615261b0618061506121606310))).map Grid.toRows)
private def box27719_12_gram34_run0 : Option (Grid 12) := box27719_12_gram34_run0Rows.map Grid.ofRows
private theorem box27719_12_gram34_run0_eq : (box27719_12_gram32_right.bind (run row27719Orientation.signs 32 0xa074a05454b270b240b2a472b742b04242b140b15261b061b241b421542121b0b490a49042a7a2b5ba65b165a274a083a953a65354b240b242b15361b2615261b0618061506121606310)) = box27719_12_gram34_run0 := by decide +kernel

private def box27719_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram34_run0.bind (run row27719Orientation.signs 5 0xa074a05454b270b240b2))).map Grid.toRows)
private def box27719_12_gram34_run32 : Option (Grid 12) := box27719_12_gram34_run32Rows.map Grid.ofRows
private theorem box27719_12_gram34_run32_eq : (box27719_12_gram34_run0.bind (run row27719Orientation.signs 5 0xa074a05454b270b240b2)) = box27719_12_gram34_run32 := by decide +kernel

private theorem box27719_12_gram34_run : box27719_12_gram32_right.bind (run row27719Orientation.signs 37 0xa074a05454b270b240b2a472b742b04242b140b15261b061b241b421542121b0b490a49042a7a2b5ba65b165a274a083a953a65354b240b242b15361b2615261b0618061506121606310) = box27719_12_gram34_run32 :=
  run_from_eq row27719Orientation.signs 32 5 0xa074a05454b270b240b2a472b742b04242b140b15261b061b241b421542121b0b490a49042a7a2b5ba65b165a274a083a953a65354b240b242b15361b2615261b0618061506121606310 box27719_12_gram34_run0_eq (box27719_12_gram34_run32_eq)

def box27719_12_gram34 : Tree 12 := .close 37 0xa074a05454b270b240b2a472b742b04242b140b15261b061b241b421542121b0b490a49042a7a2b5ba65b165a274a083a953a65354b240b242b15361b2615261b0618061506121606310
private theorem box27719_12_gram34_checked : box27719_12_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram34_run (by decide +kernel)

def box27719_12_gram32 : Tree 12 := .split 36 0x42a7a490a0838163a95340b2a472806142a7a38686b1b7a0a490a0838163a95386b18061a386a2b5816386b1a9b042b0b49052b6ba65a0838163a653b2615261b061806121606310 1 6 (64822315475355) box27719_12_gram33 box27719_12_gram34
private theorem box27719_12_gram32_checked : box27719_12_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram32_run box27719_12_gram32_left_eq box27719_12_gram32_right_eq box27719_12_gram33_checked box27719_12_gram34_checked

private def box27719_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram31_right.bind (run row27719Orientation.signs 24 0xa4903210a05121b0a386a186a95386b1b26121b0a386a9838163a65386b1b2615310a386b0658163b061506121606310))).map Grid.toRows)
private def box27719_12_gram35_run0 : Option (Grid 12) := box27719_12_gram35_run0Rows.map Grid.ofRows
private theorem box27719_12_gram35_run0_eq : (box27719_12_gram31_right.bind (run row27719Orientation.signs 24 0xa4903210a05121b0a386a186a95386b1b26121b0a386a9838163a65386b1b2615310a386b0658163b061506121606310)) = box27719_12_gram35_run0 := by decide +kernel

private theorem box27719_12_gram35_run : box27719_12_gram31_right.bind (run row27719Orientation.signs 24 0xa4903210a05121b0a386a186a95386b1b26121b0a386a9838163a65386b1b2615310a386b0658163b061506121606310) = box27719_12_gram35_run0 :=
  box27719_12_gram35_run0_eq

private def box27719_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram35_run0 0 0 1 6 (64822315475355) false).map Grid.toRows)
private def box27719_12_gram35_left : Option (Grid 12) := box27719_12_gram35_leftRows.map Grid.ofRows
private theorem box27719_12_gram35_left_eq : splitChild? row27719Orientation.signs box27719_12_gram35_run0 0 0 1 6 (64822315475355) false = box27719_12_gram35_left := by decide +kernel

private def box27719_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram35_run0 0 0 1 6 (64822315475355) true).map Grid.toRows)
private def box27719_12_gram35_right : Option (Grid 12) := box27719_12_gram35_rightRows.map Grid.ofRows
private theorem box27719_12_gram35_right_eq : splitChild? row27719Orientation.signs box27719_12_gram35_run0 0 0 1 6 (64822315475355) true = box27719_12_gram35_right := by decide +kernel

private def box27719_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram35_left.bind (run row27719Orientation.signs 19 0xb29442b1b2619231b42192b042b021b0b49042a791b6b165b06596a3a2633261b06150616310))).map Grid.toRows)
private def box27719_12_gram36_run0 : Option (Grid 12) := box27719_12_gram36_run0Rows.map Grid.ofRows
private theorem box27719_12_gram36_run0_eq : (box27719_12_gram35_left.bind (run row27719Orientation.signs 19 0xb29442b1b2619231b42192b042b021b0b49042a791b6b165b06596a3a2633261b06150616310)) = box27719_12_gram36_run0 := by decide +kernel

private theorem box27719_12_gram36_run : box27719_12_gram35_left.bind (run row27719Orientation.signs 19 0xb29442b1b2619231b42192b042b021b0b49042a791b6b165b06596a3a2633261b06150616310) = box27719_12_gram36_run0 :=
  box27719_12_gram36_run0_eq

def box27719_12_gram36 : Tree 12 := .close 19 0xb29442b1b2619231b42192b042b021b0b49042a791b6b165b06596a3a2633261b06150616310
private theorem box27719_12_gram36_checked : box27719_12_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram36_run (by decide +kernel)

private def box27719_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram35_right.bind (run row27719Orientation.signs 17 0xb09440b242b140b1b261b061b42142b021b0b49042a7b165a263b2613261b0616310))).map Grid.toRows)
private def box27719_12_gram37_run0 : Option (Grid 12) := box27719_12_gram37_run0Rows.map Grid.ofRows
private theorem box27719_12_gram37_run0_eq : (box27719_12_gram35_right.bind (run row27719Orientation.signs 17 0xb09440b242b140b1b261b061b42142b021b0b49042a7b165a263b2613261b0616310)) = box27719_12_gram37_run0 := by decide +kernel

private theorem box27719_12_gram37_run : box27719_12_gram35_right.bind (run row27719Orientation.signs 17 0xb09440b242b140b1b261b061b42142b021b0b49042a7b165a263b2613261b0616310) = box27719_12_gram37_run0 :=
  box27719_12_gram37_run0_eq

def box27719_12_gram37 : Tree 12 := .close 17 0xb09440b242b140b1b261b061b42142b021b0b49042a7b165a263b2613261b0616310
private theorem box27719_12_gram37_checked : box27719_12_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram37_run (by decide +kernel)

def box27719_12_gram35 : Tree 12 := .split 24 0xa4903210a05121b0a386a186a95386b1b26121b0a386a9838163a65386b1b2615310a386b0658163b061506121606310 1 6 (64822315475355) box27719_12_gram36 box27719_12_gram37
private theorem box27719_12_gram35_checked : box27719_12_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram35_run box27719_12_gram35_left_eq box27719_12_gram35_right_eq box27719_12_gram36_checked box27719_12_gram37_checked

def box27719_12_gram31 : Tree 12 := .split 11 0x84b9a051b490b41092b686b1ba61b061b165b0655061 0 6 (174465102095355) box27719_12_gram32 box27719_12_gram35
private theorem box27719_12_gram31_checked : box27719_12_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram31_run box27719_12_gram31_left_eq box27719_12_gram31_right_eq box27719_12_gram32_checked box27719_12_gram35_checked

def box27719_12_gram29 : Tree 12 := .split 3 0xa983a3866310 1 6 (53862461826986) box27719_12_gram30 box27719_12_gram31
private theorem box27719_12_gram29_checked : box27719_12_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram29_run box27719_12_gram29_left_eq box27719_12_gram29_right_eq box27719_12_gram30_checked box27719_12_gram31_checked

private def box27719_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram28_right.bind (run row27719Orientation.signs 32 0xb42121b0b49042a7a486a26386b184b164b142b140b16481b2613261b06184216321602142b021b0b49063103210a386816386b184b182b1b0616321602121b0b41063103210b165b065b26150616021216061206410))).map Grid.toRows)
private def box27719_12_gram38_run0 : Option (Grid 12) := box27719_12_gram38_run0Rows.map Grid.ofRows
private theorem box27719_12_gram38_run0_eq : (box27719_12_gram28_right.bind (run row27719Orientation.signs 32 0xb42121b0b49042a7a486a26386b184b164b142b140b16481b2613261b06184216321602142b021b0b49063103210a386816386b184b182b1b0616321602121b0b41063103210b165b065b26150616021216061206410)) = box27719_12_gram38_run0 := by decide +kernel

private def box27719_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram38_run0.bind (run row27719Orientation.signs 11 0xb42121b0b49042a7a486a26386b184b164b142b140b1))).map Grid.toRows)
private def box27719_12_gram38_run32 : Option (Grid 12) := box27719_12_gram38_run32Rows.map Grid.ofRows
private theorem box27719_12_gram38_run32_eq : (box27719_12_gram38_run0.bind (run row27719Orientation.signs 11 0xb42121b0b49042a7a486a26386b184b164b142b140b1)) = box27719_12_gram38_run32 := by decide +kernel

private theorem box27719_12_gram38_run : box27719_12_gram28_right.bind (run row27719Orientation.signs 43 0xb42121b0b49042a7a486a26386b184b164b142b140b16481b2613261b06184216321602142b021b0b49063103210a386816386b184b182b1b0616321602121b0b41063103210b165b065b26150616021216061206410) = box27719_12_gram38_run32 :=
  run_from_eq row27719Orientation.signs 32 11 0xb42121b0b49042a7a486a26386b184b164b142b140b16481b2613261b06184216321602142b021b0b49063103210a386816386b184b182b1b0616321602121b0b41063103210b165b065b26150616021216061206410 box27719_12_gram38_run0_eq (box27719_12_gram38_run32_eq)

def box27719_12_gram38 : Tree 12 := .close 43 0xb42121b0b49042a7a486a26386b184b164b142b140b16481b2613261b06184216321602142b021b0b49063103210a386816386b184b182b1b0616321602121b0b41063103210b165b065b26150616021216061206410
private theorem box27719_12_gram38_checked : box27719_12_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram38_run (by decide +kernel)

def box27719_12_gram28 : Tree 12 := .split 6 0xa05182b6a165b26150612160 0 6 (185840251373117) box27719_12_gram29 box27719_12_gram38
private theorem box27719_12_gram28_checked : box27719_12_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram28_run box27719_12_gram28_left_eq box27719_12_gram28_right_eq box27719_12_gram29_checked box27719_12_gram38_checked

private def box27719_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram27_right.bind (run row27719Orientation.signs 6 0x82b6b165b065b26150612160))).map Grid.toRows)
private def box27719_12_gram39_run0 : Option (Grid 12) := box27719_12_gram39_run0Rows.map Grid.ofRows
private theorem box27719_12_gram39_run0_eq : (box27719_12_gram27_right.bind (run row27719Orientation.signs 6 0x82b6b165b065b26150612160)) = box27719_12_gram39_run0 := by decide +kernel

private theorem box27719_12_gram39_run : box27719_12_gram27_right.bind (run row27719Orientation.signs 6 0x82b6b165b065b26150612160) = box27719_12_gram39_run0 :=
  box27719_12_gram39_run0_eq

private def box27719_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram39_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27719_12_gram39_left : Option (Grid 12) := box27719_12_gram39_leftRows.map Grid.ofRows
private theorem box27719_12_gram39_left_eq : splitChild? row27719Orientation.signs box27719_12_gram39_run0 0 0 0 6 (185840251373117) false = box27719_12_gram39_left := by decide +kernel

private def box27719_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram39_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27719_12_gram39_right : Option (Grid 12) := box27719_12_gram39_rightRows.map Grid.ofRows
private theorem box27719_12_gram39_right_eq : splitChild? row27719Orientation.signs box27719_12_gram39_run0 0 0 0 6 (185840251373117) true = box27719_12_gram39_right := by decide +kernel

private def box27719_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram39_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310))).map Grid.toRows)
private def box27719_12_gram40_run0 : Option (Grid 12) := box27719_12_gram40_run0Rows.map Grid.ofRows
private theorem box27719_12_gram40_run0_eq : (box27719_12_gram39_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310)) = box27719_12_gram40_run0 := by decide +kernel

private theorem box27719_12_gram40_run : box27719_12_gram39_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310) = box27719_12_gram40_run0 :=
  box27719_12_gram40_run0_eq

private def box27719_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram40_run0 0 0 1 6 (97701876420464) false).map Grid.toRows)
private def box27719_12_gram40_left : Option (Grid 12) := box27719_12_gram40_leftRows.map Grid.ofRows
private theorem box27719_12_gram40_left_eq : splitChild? row27719Orientation.signs box27719_12_gram40_run0 0 0 1 6 (97701876420464) false = box27719_12_gram40_left := by decide +kernel

private def box27719_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram40_run0 0 0 1 6 (97701876420464) true).map Grid.toRows)
private def box27719_12_gram40_right : Option (Grid 12) := box27719_12_gram40_rightRows.map Grid.ofRows
private theorem box27719_12_gram40_right_eq : splitChild? row27719Orientation.signs box27719_12_gram40_run0 0 0 1 6 (97701876420464) true = box27719_12_gram40_right := by decide +kernel

private def box27719_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram40_left.bind (run row27719Orientation.signs 10 0xba61a05184b986b184b1b490b165a165b0615061))).map Grid.toRows)
private def box27719_12_gram41_run0 : Option (Grid 12) := box27719_12_gram41_run0Rows.map Grid.ofRows
private theorem box27719_12_gram41_run0_eq : (box27719_12_gram40_left.bind (run row27719Orientation.signs 10 0xba61a05184b986b184b1b490b165a165b0615061)) = box27719_12_gram41_run0 := by decide +kernel

private theorem box27719_12_gram41_run : box27719_12_gram40_left.bind (run row27719Orientation.signs 10 0xba61a05184b986b184b1b490b165a165b0615061) = box27719_12_gram41_run0 :=
  box27719_12_gram41_run0_eq

private def box27719_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram41_run0 0 0 0 6 (174465102095355) false).map Grid.toRows)
private def box27719_12_gram41_left : Option (Grid 12) := box27719_12_gram41_leftRows.map Grid.ofRows
private theorem box27719_12_gram41_left_eq : splitChild? row27719Orientation.signs box27719_12_gram41_run0 0 0 0 6 (174465102095355) false = box27719_12_gram41_left := by decide +kernel

private def box27719_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram41_run0 0 0 0 6 (174465102095355) true).map Grid.toRows)
private def box27719_12_gram41_right : Option (Grid 12) := box27719_12_gram41_rightRows.map Grid.ofRows
private theorem box27719_12_gram41_right_eq : splitChild? row27719Orientation.signs box27719_12_gram41_run0 0 0 0 6 (174465102095355) true = box27719_12_gram41_right := by decide +kernel

private def box27719_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram41_left.bind (run row27719Orientation.signs 32 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a94042a784a6a486a27490a3a472a94042a784a6a486a386a274a083a472406286b184b164b142b180b1b49042a7a486a2748163a953a472406284b164b142b1b49042a7a486a27440b2a47286b184b143b942a7a486a386816386b184b164b142b16481a9b0b490b3105310a2b5ba6552638163a653b2615261b061506121606310))).map Grid.toRows)
private def box27719_12_gram42_run0 : Option (Grid 12) := box27719_12_gram42_run0Rows.map Grid.ofRows
private theorem box27719_12_gram42_run0_eq : (box27719_12_gram41_left.bind (run row27719Orientation.signs 32 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a94042a784a6a486a27490a3a472a94042a784a6a486a386a274a083a472406286b184b164b142b180b1b49042a7a486a2748163a953a472406284b164b142b1b49042a7a486a27440b2a47286b184b143b942a7a486a386816386b184b164b142b16481a9b0b490b3105310a2b5ba6552638163a653b2615261b061506121606310)) = box27719_12_gram42_run0 := by decide +kernel

private def box27719_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram42_run0.bind (run row27719Orientation.signs 32 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a94042a784a6a486a27490a3a472a94042a784a6a486a386a274a083a472406286b184b164b142b180b1b49042a7a486a2748163a953a472406284b164b142b1b490))).map Grid.toRows)
private def box27719_12_gram42_run32 : Option (Grid 12) := box27719_12_gram42_run32Rows.map Grid.ofRows
private theorem box27719_12_gram42_run32_eq : (box27719_12_gram42_run0.bind (run row27719Orientation.signs 32 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a94042a784a6a486a27490a3a472a94042a784a6a486a386a274a083a472406286b184b164b142b180b1b49042a7a486a2748163a953a472406284b164b142b1b490)) = box27719_12_gram42_run32 := by decide +kernel

private def box27719_12_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram42_run32.bind (run row27719Orientation.signs 32 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a940))).map Grid.toRows)
private def box27719_12_gram42_run64 : Option (Grid 12) := box27719_12_gram42_run64Rows.map Grid.ofRows
private theorem box27719_12_gram42_run64_eq : (box27719_12_gram42_run32.bind (run row27719Orientation.signs 32 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a940)) = box27719_12_gram42_run64 := by decide +kernel

private def box27719_12_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram42_run64.bind (run row27719Orientation.signs 32 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a8))).map Grid.toRows)
private def box27719_12_gram42_run96 : Option (Grid 12) := box27719_12_gram42_run96Rows.map Grid.ofRows
private theorem box27719_12_gram42_run96_eq : (box27719_12_gram42_run64.bind (run row27719Orientation.signs 32 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a8)) = box27719_12_gram42_run96 := by decide +kernel

private def box27719_12_gram42_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram42_run96.bind (run row27719Orientation.signs 8 0x43b943a9a3b8b3a8a476a6b5ba8476a3))).map Grid.toRows)
private def box27719_12_gram42_run128 : Option (Grid 12) := box27719_12_gram42_run128Rows.map Grid.ofRows
private theorem box27719_12_gram42_run128_eq : (box27719_12_gram42_run96.bind (run row27719Orientation.signs 8 0x43b943a9a3b8b3a8a476a6b5ba8476a3)) = box27719_12_gram42_run128 := by decide +kernel

private theorem box27719_12_gram42_run : box27719_12_gram41_left.bind (run row27719Orientation.signs 136 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a94042a784a6a486a27490a3a472a94042a784a6a486a386a274a083a472406286b184b164b142b180b1b49042a7a486a2748163a953a472406284b164b142b1b49042a7a486a27440b2a47286b184b143b942a7a486a386816386b184b164b142b16481a9b0b490b3105310a2b5ba6552638163a653b2615261b061506121606310) = box27719_12_gram42_run128 :=
  run_from_eq row27719Orientation.signs 32 104 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a94042a784a6a486a27490a3a472a94042a784a6a486a386a274a083a472406286b184b164b142b180b1b49042a7a486a2748163a953a472406284b164b142b1b49042a7a486a27440b2a47286b184b143b942a7a486a386816386b184b164b142b16481a9b0b490b3105310a2b5ba6552638163a653b2615261b061506121606310 box27719_12_gram42_run0_eq (run_from_eq row27719Orientation.signs 32 72 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a94042a784a6a486a27490a3a472a94042a784a6a486a386a274a083a472406286b184b164b142b180b1b49042a7a486a2748163a953a472406284b164b142b1b490 box27719_12_gram42_run32_eq (run_from_eq row27719Orientation.signs 32 40 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a940 box27719_12_gram42_run64_eq (run_from_eq row27719Orientation.signs 32 8 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a8 box27719_12_gram42_run96_eq (box27719_12_gram42_run128_eq))))

def box27719_12_gram42 : Tree 12 := .close 136 0x43b943a9a3b8b3a8a476a6b5ba8476a373b264a2a472b742764284b164b142b17341b421b490a940431032a842a784a6a2b571b4a27490a3a4935263a4724062b74264b142b14031b490a9404310b7a832a842a743a6a486a2b5a274876490a35263a4724062764284b164b142b1b490a94032a842a784a6a486a27490a3a953a472406284b164b182b142b1b490a94042a784a6a486a27490a3a472a94042a784a6a486a386a274a083a472406286b184b164b142b180b1b49042a7a486a2748163a953a472406284b164b142b1b49042a7a486a27440b2a47286b184b143b942a7a486a386816386b184b164b142b16481a9b0b490b3105310a2b5ba6552638163a653b2615261b061506121606310
private theorem box27719_12_gram42_checked : box27719_12_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram42_run (by decide +kernel)

private def box27719_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram41_right.bind (run row27719Orientation.signs 32 0xb04242314031b421b490431043b942a7a48640b284b164b143b1b421b32121b042a7a486a26386b184b164b16481b261b4903210a3868163a65386b184b142b140b121b0b4908163b2613261b06121606310))).map Grid.toRows)
private def box27719_12_gram43_run0 : Option (Grid 12) := box27719_12_gram43_run0Rows.map Grid.ofRows
private theorem box27719_12_gram43_run0_eq : (box27719_12_gram41_right.bind (run row27719Orientation.signs 32 0xb04242314031b421b490431043b942a7a48640b284b164b143b1b421b32121b042a7a486a26386b184b164b16481b261b4903210a3868163a65386b184b142b140b121b0b4908163b2613261b06121606310)) = box27719_12_gram43_run0 := by decide +kernel

private def box27719_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram43_run0.bind (run row27719Orientation.signs 9 0xb04242314031b421b490431043b942a7a486))).map Grid.toRows)
private def box27719_12_gram43_run32 : Option (Grid 12) := box27719_12_gram43_run32Rows.map Grid.ofRows
private theorem box27719_12_gram43_run32_eq : (box27719_12_gram43_run0.bind (run row27719Orientation.signs 9 0xb04242314031b421b490431043b942a7a486)) = box27719_12_gram43_run32 := by decide +kernel

private theorem box27719_12_gram43_run : box27719_12_gram41_right.bind (run row27719Orientation.signs 41 0xb04242314031b421b490431043b942a7a48640b284b164b143b1b421b32121b042a7a486a26386b184b164b16481b261b4903210a3868163a65386b184b142b140b121b0b4908163b2613261b06121606310) = box27719_12_gram43_run32 :=
  run_from_eq row27719Orientation.signs 32 9 0xb04242314031b421b490431043b942a7a48640b284b164b143b1b421b32121b042a7a486a26386b184b164b16481b261b4903210a3868163a65386b184b142b140b121b0b4908163b2613261b06121606310 box27719_12_gram43_run0_eq (box27719_12_gram43_run32_eq)

def box27719_12_gram43 : Tree 12 := .close 41 0xb04242314031b421b490431043b942a7a48640b284b164b143b1b421b32121b042a7a486a26386b184b164b16481b261b4903210a3868163a65386b184b142b140b121b0b4908163b2613261b06121606310
private theorem box27719_12_gram43_checked : box27719_12_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram43_run (by decide +kernel)

def box27719_12_gram41 : Tree 12 := .split 10 0xba61a05184b986b184b1b490b165a165b0615061 0 6 (174465102095355) box27719_12_gram42 box27719_12_gram43
private theorem box27719_12_gram41_checked : box27719_12_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram41_run box27719_12_gram41_left_eq box27719_12_gram41_right_eq box27719_12_gram42_checked box27719_12_gram43_checked

private def box27719_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram40_right.bind (run row27719Orientation.signs 14 0xba61a65384b164b1b49084b9a386a18686b1b061b490b165b0616310))).map Grid.toRows)
private def box27719_12_gram44_run0 : Option (Grid 12) := box27719_12_gram44_run0Rows.map Grid.ofRows
private theorem box27719_12_gram44_run0_eq : (box27719_12_gram40_right.bind (run row27719Orientation.signs 14 0xba61a65384b164b1b49084b9a386a18686b1b061b490b165b0616310)) = box27719_12_gram44_run0 := by decide +kernel

private theorem box27719_12_gram44_run : box27719_12_gram40_right.bind (run row27719Orientation.signs 14 0xba61a65384b164b1b49084b9a386a18686b1b061b490b165b0616310) = box27719_12_gram44_run0 :=
  box27719_12_gram44_run0_eq

private def box27719_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram44_run0 0 0 0 6 (174465102095355) false).map Grid.toRows)
private def box27719_12_gram44_left : Option (Grid 12) := box27719_12_gram44_leftRows.map Grid.ofRows
private theorem box27719_12_gram44_left_eq : splitChild? row27719Orientation.signs box27719_12_gram44_run0 0 0 0 6 (174465102095355) false = box27719_12_gram44_left := by decide +kernel

private def box27719_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram44_run0 0 0 0 6 (174465102095355) true).map Grid.toRows)
private def box27719_12_gram44_right : Option (Grid 12) := box27719_12_gram44_rightRows.map Grid.ofRows
private theorem box27719_12_gram44_right_eq : splitChild? row27719Orientation.signs box27719_12_gram44_run0 0 0 0 6 (174465102095355) true = box27719_12_gram44_right := by decide +kernel

private def box27719_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram44_left.bind (run row27719Orientation.signs 26 0x62406420641042a7a486a263406284b164b142b1b490325042a7a486a386a2b5ba655263a65340b1b2615261b061506121606310))).map Grid.toRows)
private def box27719_12_gram45_run0 : Option (Grid 12) := box27719_12_gram45_run0Rows.map Grid.ofRows
private theorem box27719_12_gram45_run0_eq : (box27719_12_gram44_left.bind (run row27719Orientation.signs 26 0x62406420641042a7a486a263406284b164b142b1b490325042a7a486a386a2b5ba655263a65340b1b2615261b061506121606310)) = box27719_12_gram45_run0 := by decide +kernel

private theorem box27719_12_gram45_run : box27719_12_gram44_left.bind (run row27719Orientation.signs 26 0x62406420641042a7a486a263406284b164b142b1b490325042a7a486a386a2b5ba655263a65340b1b2615261b061506121606310) = box27719_12_gram45_run0 :=
  box27719_12_gram45_run0_eq

def box27719_12_gram45 : Tree 12 := .close 26 0x62406420641042a7a486a263406284b164b142b1b490325042a7a486a386a2b5ba655263a65340b1b2615261b061506121606310
private theorem box27719_12_gram45_checked : box27719_12_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram45_run (by decide +kernel)

private def box27719_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram44_right.bind (run row27719Orientation.signs 17 0xb421b24042a7a486a26386b184b164b142b1b4903210a3868163b261b06121606310))).map Grid.toRows)
private def box27719_12_gram46_run0 : Option (Grid 12) := box27719_12_gram46_run0Rows.map Grid.ofRows
private theorem box27719_12_gram46_run0_eq : (box27719_12_gram44_right.bind (run row27719Orientation.signs 17 0xb421b24042a7a486a26386b184b164b142b1b4903210a3868163b261b06121606310)) = box27719_12_gram46_run0 := by decide +kernel

private theorem box27719_12_gram46_run : box27719_12_gram44_right.bind (run row27719Orientation.signs 17 0xb421b24042a7a486a26386b184b164b142b1b4903210a3868163b261b06121606310) = box27719_12_gram46_run0 :=
  box27719_12_gram46_run0_eq

def box27719_12_gram46 : Tree 12 := .close 17 0xb421b24042a7a486a26386b184b164b142b1b4903210a3868163b261b06121606310
private theorem box27719_12_gram46_checked : box27719_12_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram46_run (by decide +kernel)

def box27719_12_gram44 : Tree 12 := .split 14 0xba61a65384b164b1b49084b9a386a18686b1b061b490b165b0616310 0 6 (174465102095355) box27719_12_gram45 box27719_12_gram46
private theorem box27719_12_gram44_checked : box27719_12_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram44_run box27719_12_gram44_left_eq box27719_12_gram44_right_eq box27719_12_gram45_checked box27719_12_gram46_checked

def box27719_12_gram40 : Tree 12 := .split 6 0x64b9965396a3a983a3866310 1 6 (97701876420464) box27719_12_gram41 box27719_12_gram44
private theorem box27719_12_gram40_checked : box27719_12_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram40_run box27719_12_gram40_left_eq box27719_12_gram40_right_eq box27719_12_gram41_checked box27719_12_gram44_checked

private theorem box27719_12_gram47_run : box27719_12_gram39_right.bind (run row27719Orientation.signs 0 0x0) = box27719_12_gram39_right :=
  run_from_zero row27719Orientation.signs 0 box27719_12_gram39_right

private def box27719_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram39_right 0 0 1 6 (97701876420464) false).map Grid.toRows)
private def box27719_12_gram47_left : Option (Grid 12) := box27719_12_gram47_leftRows.map Grid.ofRows
private theorem box27719_12_gram47_left_eq : splitChild? row27719Orientation.signs box27719_12_gram39_right 0 0 1 6 (97701876420464) false = box27719_12_gram47_left := by decide +kernel

private def box27719_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram39_right 0 0 1 6 (97701876420464) true).map Grid.toRows)
private def box27719_12_gram47_right : Option (Grid 12) := box27719_12_gram47_rightRows.map Grid.ofRows
private theorem box27719_12_gram47_right_eq : splitChild? row27719Orientation.signs box27719_12_gram39_right 0 0 1 6 (97701876420464) true = box27719_12_gram47_right := by decide +kernel

private def box27719_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram47_left.bind (run row27719Orientation.signs 20 0x84b9b490b493b32143b986b143b1b261b321321021b0b261b06121b0b165b2613261b06121606310))).map Grid.toRows)
private def box27719_12_gram48_run0 : Option (Grid 12) := box27719_12_gram48_run0Rows.map Grid.ofRows
private theorem box27719_12_gram48_run0_eq : (box27719_12_gram47_left.bind (run row27719Orientation.signs 20 0x84b9b490b493b32143b986b143b1b261b321321021b0b261b06121b0b165b2613261b06121606310)) = box27719_12_gram48_run0 := by decide +kernel

private theorem box27719_12_gram48_run : box27719_12_gram47_left.bind (run row27719Orientation.signs 20 0x84b9b490b493b32143b986b143b1b261b321321021b0b261b06121b0b165b2613261b06121606310) = box27719_12_gram48_run0 :=
  box27719_12_gram48_run0_eq

private def box27719_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram48_run0 0 0 0 6 (197215400650878) false).map Grid.toRows)
private def box27719_12_gram48_left : Option (Grid 12) := box27719_12_gram48_leftRows.map Grid.ofRows
private theorem box27719_12_gram48_left_eq : splitChild? row27719Orientation.signs box27719_12_gram48_run0 0 0 0 6 (197215400650878) false = box27719_12_gram48_left := by decide +kernel

private def box27719_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram48_run0 0 0 0 6 (197215400650878) true).map Grid.toRows)
private def box27719_12_gram48_right : Option (Grid 12) := box27719_12_gram48_rightRows.map Grid.ofRows
private theorem box27719_12_gram48_right_eq : splitChild? row27719Orientation.signs box27719_12_gram48_run0 0 0 0 6 (197215400650878) true = box27719_12_gram48_right := by decide +kernel

private def box27719_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram48_left.bind (run row27719Orientation.signs 25 0x431043b940b243b1b421b32142a7a486a26386b184b142b164813210a386816386b184b164b121b0b49081633261b0616310))).map Grid.toRows)
private def box27719_12_gram49_run0 : Option (Grid 12) := box27719_12_gram49_run0Rows.map Grid.ofRows
private theorem box27719_12_gram49_run0_eq : (box27719_12_gram48_left.bind (run row27719Orientation.signs 25 0x431043b940b243b1b421b32142a7a486a26386b184b142b164813210a386816386b184b164b121b0b49081633261b0616310)) = box27719_12_gram49_run0 := by decide +kernel

private theorem box27719_12_gram49_run : box27719_12_gram48_left.bind (run row27719Orientation.signs 25 0x431043b940b243b1b421b32142a7a486a26386b184b142b164813210a386816386b184b164b121b0b49081633261b0616310) = box27719_12_gram49_run0 :=
  box27719_12_gram49_run0_eq

def box27719_12_gram49 : Tree 12 := .close 25 0x431043b940b243b1b421b32142a7a486a26386b184b142b164813210a386816386b184b164b121b0b49081633261b0616310
private theorem box27719_12_gram49_checked : box27719_12_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram49_run (by decide +kernel)

private def box27719_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram48_right.bind (run row27719Orientation.signs 26 0x42a7a486a26386b184b164b142b1648121b0b4903210a386816386b184b164b1b06121b0b4906310b16581633261b06161206310))).map Grid.toRows)
private def box27719_12_gram50_run0 : Option (Grid 12) := box27719_12_gram50_run0Rows.map Grid.ofRows
private theorem box27719_12_gram50_run0_eq : (box27719_12_gram48_right.bind (run row27719Orientation.signs 26 0x42a7a486a26386b184b164b142b1648121b0b4903210a386816386b184b164b1b06121b0b4906310b16581633261b06161206310)) = box27719_12_gram50_run0 := by decide +kernel

private theorem box27719_12_gram50_run : box27719_12_gram48_right.bind (run row27719Orientation.signs 26 0x42a7a486a26386b184b164b142b1648121b0b4903210a386816386b184b164b1b06121b0b4906310b16581633261b06161206310) = box27719_12_gram50_run0 :=
  box27719_12_gram50_run0_eq

def box27719_12_gram50 : Tree 12 := .close 26 0x42a7a486a26386b184b164b142b1648121b0b4903210a386816386b184b164b1b06121b0b4906310b16581633261b06161206310
private theorem box27719_12_gram50_checked : box27719_12_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram50_run (by decide +kernel)

def box27719_12_gram48 : Tree 12 := .split 20 0x84b9b490b493b32143b986b143b1b261b321321021b0b261b06121b0b165b2613261b06121606310 0 6 (197215400650878) box27719_12_gram49 box27719_12_gram50
private theorem box27719_12_gram48_checked : box27719_12_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram48_run box27719_12_gram48_left_eq box27719_12_gram48_right_eq box27719_12_gram49_checked box27719_12_gram50_checked

private def box27719_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram47_right.bind (run row27719Orientation.signs 8 0x84b184b964b1b490b41086b1b061b165))).map Grid.toRows)
private def box27719_12_gram51_run0 : Option (Grid 12) := box27719_12_gram51_run0Rows.map Grid.ofRows
private theorem box27719_12_gram51_run0_eq : (box27719_12_gram47_right.bind (run row27719Orientation.signs 8 0x84b184b964b1b490b41086b1b061b165)) = box27719_12_gram51_run0 := by decide +kernel

private theorem box27719_12_gram51_run : box27719_12_gram47_right.bind (run row27719Orientation.signs 8 0x84b184b964b1b490b41086b1b061b165) = box27719_12_gram51_run0 :=
  box27719_12_gram51_run0_eq

private def box27719_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram51_run0 0 0 0 6 (197215400650878) false).map Grid.toRows)
private def box27719_12_gram51_left : Option (Grid 12) := box27719_12_gram51_leftRows.map Grid.ofRows
private theorem box27719_12_gram51_left_eq : splitChild? row27719Orientation.signs box27719_12_gram51_run0 0 0 0 6 (197215400650878) false = box27719_12_gram51_left := by decide +kernel

private def box27719_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram51_run0 0 0 0 6 (197215400650878) true).map Grid.toRows)
private def box27719_12_gram51_right : Option (Grid 12) := box27719_12_gram51_rightRows.map Grid.ofRows
private theorem box27719_12_gram51_right_eq : splitChild? row27719Orientation.signs box27719_12_gram51_run0 0 0 0 6 (197215400650878) true = box27719_12_gram51_right := by decide +kernel

private def box27719_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram51_left.bind (run row27719Orientation.signs 20 0xb42121b0b240b42042a7a486a26384b164b142b140b16481b4903210a3868163b261b06121606310))).map Grid.toRows)
private def box27719_12_gram52_run0 : Option (Grid 12) := box27719_12_gram52_run0Rows.map Grid.ofRows
private theorem box27719_12_gram52_run0_eq : (box27719_12_gram51_left.bind (run row27719Orientation.signs 20 0xb42121b0b240b42042a7a486a26384b164b142b140b16481b4903210a3868163b261b06121606310)) = box27719_12_gram52_run0 := by decide +kernel

private theorem box27719_12_gram52_run : box27719_12_gram51_left.bind (run row27719Orientation.signs 20 0xb42121b0b240b42042a7a486a26384b164b142b140b16481b4903210a3868163b261b06121606310) = box27719_12_gram52_run0 :=
  box27719_12_gram52_run0_eq

def box27719_12_gram52 : Tree 12 := .close 20 0xb42121b0b240b42042a7a486a26384b164b142b140b16481b4903210a3868163b261b06121606310
private theorem box27719_12_gram52_checked : box27719_12_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram52_run (by decide +kernel)

private def box27719_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram51_right.bind (run row27719Orientation.signs 28 0x432143b942a7a486436284b164b1b421b321321042a7a486a26386b184b164b142b1648121b0b4903210a3868163b2613261b06121606310))).map Grid.toRows)
private def box27719_12_gram53_run0 : Option (Grid 12) := box27719_12_gram53_run0Rows.map Grid.ofRows
private theorem box27719_12_gram53_run0_eq : (box27719_12_gram51_right.bind (run row27719Orientation.signs 28 0x432143b942a7a486436284b164b1b421b321321042a7a486a26386b184b164b142b1648121b0b4903210a3868163b2613261b06121606310)) = box27719_12_gram53_run0 := by decide +kernel

private theorem box27719_12_gram53_run : box27719_12_gram51_right.bind (run row27719Orientation.signs 28 0x432143b942a7a486436284b164b1b421b321321042a7a486a26386b184b164b142b1648121b0b4903210a3868163b2613261b06121606310) = box27719_12_gram53_run0 :=
  box27719_12_gram53_run0_eq

def box27719_12_gram53 : Tree 12 := .close 28 0x432143b942a7a486436284b164b1b421b321321042a7a486a26386b184b164b142b1648121b0b4903210a3868163b2613261b06121606310
private theorem box27719_12_gram53_checked : box27719_12_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram53_run (by decide +kernel)

def box27719_12_gram51 : Tree 12 := .split 8 0x84b184b964b1b490b41086b1b061b165 0 6 (197215400650878) box27719_12_gram52 box27719_12_gram53
private theorem box27719_12_gram51_checked : box27719_12_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram51_run box27719_12_gram51_left_eq box27719_12_gram51_right_eq box27719_12_gram52_checked box27719_12_gram53_checked

def box27719_12_gram47 : Tree 12 := .split 0 0x0 1 6 (97701876420464) box27719_12_gram48 box27719_12_gram51
private theorem box27719_12_gram47_checked : box27719_12_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram47_run box27719_12_gram47_left_eq box27719_12_gram47_right_eq box27719_12_gram48_checked box27719_12_gram51_checked

def box27719_12_gram39 : Tree 12 := .split 6 0x82b6b165b065b26150612160 0 6 (185840251373117) box27719_12_gram40 box27719_12_gram47
private theorem box27719_12_gram39_checked : box27719_12_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram39_run box27719_12_gram39_left_eq box27719_12_gram39_right_eq box27719_12_gram40_checked box27719_12_gram47_checked

def box27719_12_gram27 : Tree 12 := .split 1 0x6120 1 6 (75782169123725) box27719_12_gram28 box27719_12_gram39
theorem box27719_12_gram27_checked : box27719_12_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram27_run box27719_12_gram27_left_eq box27719_12_gram27_right_eq box27719_12_gram28_checked box27719_12_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
