module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

/-! # Gram checks for row 27719 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram33_right.bind (run row27719Orientation.signs 6 0x645184b154b1b165b0655061))).map Grid.toRows)
private def box27719_14_gram45_run0 : Option (Grid 12) := box27719_14_gram45_run0Rows.map Grid.ofRows
private theorem box27719_14_gram45_run0_eq : (box27719_14_gram33_right.bind (run row27719Orientation.signs 6 0x645184b154b1b165b0655061)) = box27719_14_gram45_run0 := by decide +kernel

private theorem box27719_14_gram45_run : box27719_14_gram33_right.bind (run row27719Orientation.signs 6 0x645184b154b1b165b0655061) = box27719_14_gram45_run0 :=
  box27719_14_gram45_run0_eq

private def box27719_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram45_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27719_14_gram45_left : Option (Grid 12) := box27719_14_gram45_leftRows.map Grid.ofRows
private theorem box27719_14_gram45_left_eq : splitChild? row27719Orientation.signs box27719_14_gram45_run0 0 0 0 6 (186760539307031) false = box27719_14_gram45_left := by decide +kernel

private def box27719_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram45_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27719_14_gram45_right : Option (Grid 12) := box27719_14_gram45_rightRows.map Grid.ofRows
private theorem box27719_14_gram45_right_eq : splitChild? row27719Orientation.signs box27719_14_gram45_run0 0 0 0 6 (186760539307031) true = box27719_14_gram45_right := by decide +kernel

private def box27719_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram45_left.bind (run row27719Orientation.signs 9 0x64b9965396a38493a98343b1a386b3656310))).map Grid.toRows)
private def box27719_14_gram46_run0 : Option (Grid 12) := box27719_14_gram46_run0Rows.map Grid.ofRows
private theorem box27719_14_gram46_run0_eq : (box27719_14_gram45_left.bind (run row27719Orientation.signs 9 0x64b9965396a38493a98343b1a386b3656310)) = box27719_14_gram46_run0 := by decide +kernel

private theorem box27719_14_gram46_run : box27719_14_gram45_left.bind (run row27719Orientation.signs 9 0x64b9965396a38493a98343b1a386b3656310) = box27719_14_gram46_run0 :=
  box27719_14_gram46_run0_eq

private def box27719_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram46_run0 0 0 1 6 (99190343181918) false).map Grid.toRows)
private def box27719_14_gram46_left : Option (Grid 12) := box27719_14_gram46_leftRows.map Grid.ofRows
private theorem box27719_14_gram46_left_eq : splitChild? row27719Orientation.signs box27719_14_gram46_run0 0 0 1 6 (99190343181918) false = box27719_14_gram46_left := by decide +kernel

private def box27719_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram46_run0 0 0 1 6 (99190343181918) true).map Grid.toRows)
private def box27719_14_gram46_right : Option (Grid 12) := box27719_14_gram46_rightRows.map Grid.ofRows
private theorem box27719_14_gram46_right_eq : splitChild? row27719Orientation.signs box27719_14_gram46_run0 0 0 1 6 (99190343181918) true = box27719_14_gram46_right := by decide +kernel

private def box27719_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram46_left.bind (run row27719Orientation.signs 7 0x84b9ba61b490b410a186b165b061))).map Grid.toRows)
private def box27719_14_gram47_run0 : Option (Grid 12) := box27719_14_gram47_run0Rows.map Grid.ofRows
private theorem box27719_14_gram47_run0_eq : (box27719_14_gram46_left.bind (run row27719Orientation.signs 7 0x84b9ba61b490b410a186b165b061)) = box27719_14_gram47_run0 := by decide +kernel

private theorem box27719_14_gram47_run : box27719_14_gram46_left.bind (run row27719Orientation.signs 7 0x84b9ba61b490b410a186b165b061) = box27719_14_gram47_run0 :=
  box27719_14_gram47_run0_eq

private def box27719_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram47_run0 0 0 0 6 (175476098089294) false).map Grid.toRows)
private def box27719_14_gram47_left : Option (Grid 12) := box27719_14_gram47_leftRows.map Grid.ofRows
private theorem box27719_14_gram47_left_eq : splitChild? row27719Orientation.signs box27719_14_gram47_run0 0 0 0 6 (175476098089294) false = box27719_14_gram47_left := by decide +kernel

private def box27719_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram47_run0 0 0 0 6 (175476098089294) true).map Grid.toRows)
private def box27719_14_gram47_right : Option (Grid 12) := box27719_14_gram47_rightRows.map Grid.ofRows
private theorem box27719_14_gram47_right_eq : splitChild? row27719Orientation.signs box27719_14_gram47_run0 0 0 0 6 (175476098089294) true = box27719_14_gram47_right := by decide +kernel

private def box27719_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram47_left.bind (run row27719Orientation.signs 6 0x84b1816386b1b490b0616310))).map Grid.toRows)
private def box27719_14_gram48_run0 : Option (Grid 12) := box27719_14_gram48_run0Rows.map Grid.ofRows
private theorem box27719_14_gram48_run0_eq : (box27719_14_gram47_left.bind (run row27719Orientation.signs 6 0x84b1816386b1b490b0616310)) = box27719_14_gram48_run0 := by decide +kernel

private theorem box27719_14_gram48_run : box27719_14_gram47_left.bind (run row27719Orientation.signs 6 0x84b1816386b1b490b0616310) = box27719_14_gram48_run0 :=
  box27719_14_gram48_run0_eq

private def box27719_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram48_run0 0 0 1 6 (88273779629582) false).map Grid.toRows)
private def box27719_14_gram48_left : Option (Grid 12) := box27719_14_gram48_leftRows.map Grid.ofRows
private theorem box27719_14_gram48_left_eq : splitChild? row27719Orientation.signs box27719_14_gram48_run0 0 0 1 6 (88273779629582) false = box27719_14_gram48_left := by decide +kernel

private def box27719_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram48_run0 0 0 1 6 (88273779629582) true).map Grid.toRows)
private def box27719_14_gram48_right : Option (Grid 12) := box27719_14_gram48_rightRows.map Grid.ofRows
private theorem box27719_14_gram48_right_eq : splitChild? row27719Orientation.signs box27719_14_gram48_run0 0 0 1 6 (88273779629582) true = box27719_14_gram48_right := by decide +kernel

private def box27719_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram48_left.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481526121b0b490ba65b165a653b261b0612160))).map Grid.toRows)
private def box27719_14_gram49_run0 : Option (Grid 12) := box27719_14_gram49_run0Rows.map Grid.ofRows
private theorem box27719_14_gram49_run0_eq : (box27719_14_gram48_left.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481526121b0b490ba65b165a653b261b0612160)) = box27719_14_gram49_run0 := by decide +kernel

private theorem box27719_14_gram49_run : box27719_14_gram48_left.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481526121b0b490ba65b165a653b261b0612160) = box27719_14_gram49_run0 :=
  box27719_14_gram49_run0_eq

def box27719_14_gram49 : Tree 12 := .close 17 0x42a7a486a2b586b184b164b142b16481526121b0b490ba65b165a653b261b0612160
private theorem box27719_14_gram49_checked : box27719_14_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram49_run (by decide +kernel)

private def box27719_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram48_right.bind (run row27719Orientation.signs 32 0x90b490a4a953a472406264b142b140b1b061a051b42121b0b490531042a7a486a386a186a2b5ba65b1658163a65386b164b142b16481b2615261b061506121606310))).map Grid.toRows)
private def box27719_14_gram50_run0 : Option (Grid 12) := box27719_14_gram50_run0Rows.map Grid.ofRows
private theorem box27719_14_gram50_run0_eq : (box27719_14_gram48_right.bind (run row27719Orientation.signs 32 0x90b490a4a953a472406264b142b140b1b061a051b42121b0b490531042a7a486a386a186a2b5ba65b1658163a65386b164b142b16481b2615261b061506121606310)) = box27719_14_gram50_run0 := by decide +kernel

private def box27719_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram50_run0.bind (run row27719Orientation.signs 1 0x90b4))).map Grid.toRows)
private def box27719_14_gram50_run32 : Option (Grid 12) := box27719_14_gram50_run32Rows.map Grid.ofRows
private theorem box27719_14_gram50_run32_eq : (box27719_14_gram50_run0.bind (run row27719Orientation.signs 1 0x90b4)) = box27719_14_gram50_run32 := by decide +kernel

private theorem box27719_14_gram50_run : box27719_14_gram48_right.bind (run row27719Orientation.signs 33 0x90b490a4a953a472406264b142b140b1b061a051b42121b0b490531042a7a486a386a186a2b5ba65b1658163a65386b164b142b16481b2615261b061506121606310) = box27719_14_gram50_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0x90b490a4a953a472406264b142b140b1b061a051b42121b0b490531042a7a486a386a186a2b5ba65b1658163a65386b164b142b16481b2615261b061506121606310 box27719_14_gram50_run0_eq (box27719_14_gram50_run32_eq)

def box27719_14_gram50 : Tree 12 := .close 33 0x90b490a4a953a472406264b142b140b1b061a051b42121b0b490531042a7a486a386a186a2b5ba65b1658163a65386b164b142b16481b2615261b061506121606310
private theorem box27719_14_gram50_checked : box27719_14_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram50_run (by decide +kernel)

def box27719_14_gram48 : Tree 12 := .split 6 0x84b1816386b1b490b0616310 1 6 (88273779629582) box27719_14_gram49 box27719_14_gram50
private theorem box27719_14_gram48_checked : box27719_14_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram48_run box27719_14_gram48_left_eq box27719_14_gram48_right_eq box27719_14_gram49_checked box27719_14_gram50_checked

private def box27719_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram47_right.bind (run row27719Orientation.signs 9 0x86b184b1a983816386b1b490a386b0616310))).map Grid.toRows)
private def box27719_14_gram51_run0 : Option (Grid 12) := box27719_14_gram51_run0Rows.map Grid.ofRows
private theorem box27719_14_gram51_run0_eq : (box27719_14_gram47_right.bind (run row27719Orientation.signs 9 0x86b184b1a983816386b1b490a386b0616310)) = box27719_14_gram51_run0 := by decide +kernel

private theorem box27719_14_gram51_run : box27719_14_gram47_right.bind (run row27719Orientation.signs 9 0x86b184b1a983816386b1b490a386b0616310) = box27719_14_gram51_run0 :=
  box27719_14_gram51_run0_eq

private def box27719_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram51_run0 0 0 1 6 (88273779629582) false).map Grid.toRows)
private def box27719_14_gram51_left : Option (Grid 12) := box27719_14_gram51_leftRows.map Grid.ofRows
private theorem box27719_14_gram51_left_eq : splitChild? row27719Orientation.signs box27719_14_gram51_run0 0 0 1 6 (88273779629582) false = box27719_14_gram51_left := by decide +kernel

private def box27719_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram51_run0 0 0 1 6 (88273779629582) true).map Grid.toRows)
private def box27719_14_gram51_right : Option (Grid 12) := box27719_14_gram51_rightRows.map Grid.ofRows
private theorem box27719_14_gram51_right_eq : splitChild? row27719Orientation.signs box27719_14_gram51_run0 0 0 1 6 (88273779629582) true = box27719_14_gram51_right := by decide +kernel

private def box27719_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram51_left.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b1648121b0b490ba65b1658163a653b2615261b06121606310))).map Grid.toRows)
private def box27719_14_gram52_run0 : Option (Grid 12) := box27719_14_gram52_run0Rows.map Grid.ofRows
private theorem box27719_14_gram52_run0_eq : (box27719_14_gram51_left.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b1648121b0b490ba65b1658163a653b2615261b06121606310)) = box27719_14_gram52_run0 := by decide +kernel

private theorem box27719_14_gram52_run : box27719_14_gram51_left.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b1648121b0b490ba65b1658163a653b2615261b06121606310) = box27719_14_gram52_run0 :=
  box27719_14_gram52_run0_eq

def box27719_14_gram52 : Tree 12 := .close 19 0x42a7a486a2b586b184b164b142b1648121b0b490ba65b1658163a653b2615261b06121606310
private theorem box27719_14_gram52_checked : box27719_14_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram52_run (by decide +kernel)

private def box27719_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram51_right.bind (run row27719Orientation.signs 32 0xa094a953a472406242b140b1b061a051b241b421642142b021b0b490531042a7a486a386a186a2b5ba65b1658163a65386b16481b2615261b061506121606310))).map Grid.toRows)
private def box27719_14_gram53_run0 : Option (Grid 12) := box27719_14_gram53_run0Rows.map Grid.ofRows
private theorem box27719_14_gram53_run0_eq : (box27719_14_gram51_right.bind (run row27719Orientation.signs 32 0xa094a953a472406242b140b1b061a051b241b421642142b021b0b490531042a7a486a386a186a2b5ba65b1658163a65386b16481b2615261b061506121606310)) = box27719_14_gram53_run0 := by decide +kernel

private theorem box27719_14_gram53_run : box27719_14_gram51_right.bind (run row27719Orientation.signs 32 0xa094a953a472406242b140b1b061a051b241b421642142b021b0b490531042a7a486a386a186a2b5ba65b1658163a65386b16481b2615261b061506121606310) = box27719_14_gram53_run0 :=
  box27719_14_gram53_run0_eq

def box27719_14_gram53 : Tree 12 := .close 32 0xa094a953a472406242b140b1b061a051b241b421642142b021b0b490531042a7a486a386a186a2b5ba65b1658163a65386b16481b2615261b061506121606310
private theorem box27719_14_gram53_checked : box27719_14_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram53_run (by decide +kernel)

def box27719_14_gram51 : Tree 12 := .split 9 0x86b184b1a983816386b1b490a386b0616310 1 6 (88273779629582) box27719_14_gram52 box27719_14_gram53
private theorem box27719_14_gram51_checked : box27719_14_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram51_run box27719_14_gram51_left_eq box27719_14_gram51_right_eq box27719_14_gram52_checked box27719_14_gram53_checked

def box27719_14_gram47 : Tree 12 := .split 7 0x84b9ba61b490b410a186b165b061 0 6 (175476098089294) box27719_14_gram48 box27719_14_gram51
private theorem box27719_14_gram47_checked : box27719_14_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram47_run box27719_14_gram47_left_eq box27719_14_gram47_right_eq box27719_14_gram48_checked box27719_14_gram51_checked

private def box27719_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram46_right.bind (run row27719Orientation.signs 9 0xa98384b9a38686b1b490b1656481b0616310))).map Grid.toRows)
private def box27719_14_gram54_run0 : Option (Grid 12) := box27719_14_gram54_run0Rows.map Grid.ofRows
private theorem box27719_14_gram54_run0_eq : (box27719_14_gram46_right.bind (run row27719Orientation.signs 9 0xa98384b9a38686b1b490b1656481b0616310)) = box27719_14_gram54_run0 := by decide +kernel

private theorem box27719_14_gram54_run : box27719_14_gram46_right.bind (run row27719Orientation.signs 9 0xa98384b9a38686b1b490b1656481b0616310) = box27719_14_gram54_run0 :=
  box27719_14_gram54_run0_eq

private def box27719_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram54_run0 0 0 0 6 (175476098089294) false).map Grid.toRows)
private def box27719_14_gram54_left : Option (Grid 12) := box27719_14_gram54_leftRows.map Grid.ofRows
private theorem box27719_14_gram54_left_eq : splitChild? row27719Orientation.signs box27719_14_gram54_run0 0 0 0 6 (175476098089294) false = box27719_14_gram54_left := by decide +kernel

private def box27719_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram54_run0 0 0 0 6 (175476098089294) true).map Grid.toRows)
private def box27719_14_gram54_right : Option (Grid 12) := box27719_14_gram54_rightRows.map Grid.ofRows
private theorem box27719_14_gram54_right_eq : splitChild? row27719Orientation.signs box27719_14_gram54_run0 0 0 0 6 (175476098089294) true = box27719_14_gram54_right := by decide +kernel

private def box27719_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram54_left.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49084a643a6a274a472406242b1b49042a7a486a274a263a472406284b164b142b1b490325042a7a486a2745263a063a953a653a053a472406284b164b142b1b49043b942a7a486a2b5ba65b764a263764284b164b142b140b1a051b4903250b3105310a3865263a163ba53a65340b1b3615361b26152613261b061506121606310))).map Grid.toRows)
private def box27719_14_gram55_run0 : Option (Grid 12) := box27719_14_gram55_run0Rows.map Grid.ofRows
private theorem box27719_14_gram55_run0_eq : (box27719_14_gram54_left.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49084a643a6a274a472406242b1b49042a7a486a274a263a472406284b164b142b1b490325042a7a486a2745263a063a953a653a053a472406284b164b142b1b49043b942a7a486a2b5ba65b764a263764284b164b142b140b1a051b4903250b3105310a3865263a163ba53a65340b1b3615361b26152613261b061506121606310)) = box27719_14_gram55_run0 := by decide +kernel

private def box27719_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram55_run0.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49084a643a6a274a472406242b1b49042a7a486a274a263a472406284b164b142b1b490325042a7a486a2745263a063a953a653a053a472406284b164b142b1b490))).map Grid.toRows)
private def box27719_14_gram55_run32 : Option (Grid 12) := box27719_14_gram55_run32Rows.map Grid.ofRows
private theorem box27719_14_gram55_run32_eq : (box27719_14_gram55_run0.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49084a643a6a274a472406242b1b49042a7a486a274a263a472406284b164b142b1b490325042a7a486a2745263a063a953a653a053a472406284b164b142b1b490)) = box27719_14_gram55_run32 := by decide +kernel

private def box27719_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram55_run32.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b490))).map Grid.toRows)
private def box27719_14_gram55_run64 : Option (Grid 12) := box27719_14_gram55_run64Rows.map Grid.ofRows
private theorem box27719_14_gram55_run64_eq : (box27719_14_gram55_run32.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b490)) = box27719_14_gram55_run64 := by decide +kernel

private def box27719_14_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram55_run64.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764))).map Grid.toRows)
private def box27719_14_gram55_run96 : Option (Grid 12) := box27719_14_gram55_run96Rows.map Grid.ofRows
private theorem box27719_14_gram55_run96_eq : (box27719_14_gram55_run64.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764)) = box27719_14_gram55_run96 := by decide +kernel

private def box27719_14_gram55_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram55_run96.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486))).map Grid.toRows)
private def box27719_14_gram55_run128 : Option (Grid 12) := box27719_14_gram55_run128Rows.map Grid.ofRows
private theorem box27719_14_gram55_run128_eq : (box27719_14_gram55_run96.bind (run row27719Orientation.signs 32 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486)) = box27719_14_gram55_run128 := by decide +kernel

private def box27719_14_gram55_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram55_run128.bind (run row27719Orientation.signs 7 0x90a740a7a486a6b5a095a07495a3))).map Grid.toRows)
private def box27719_14_gram55_run160 : Option (Grid 12) := box27719_14_gram55_run160Rows.map Grid.ofRows
private theorem box27719_14_gram55_run160_eq : (box27719_14_gram55_run128.bind (run row27719Orientation.signs 7 0x90a740a7a486a6b5a095a07495a3)) = box27719_14_gram55_run160 := by decide +kernel

private theorem box27719_14_gram55_run : box27719_14_gram54_left.bind (run row27719Orientation.signs 167 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49084a643a6a274a472406242b1b49042a7a486a274a263a472406284b164b142b1b490325042a7a486a2745263a063a953a653a053a472406284b164b142b1b49043b942a7a486a2b5ba65b764a263764284b164b142b140b1a051b4903250b3105310a3865263a163ba53a65340b1b3615361b26152613261b061506121606310) = box27719_14_gram55_run160 :=
  run_from_eq row27719Orientation.signs 32 135 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49084a643a6a274a472406242b1b49042a7a486a274a263a472406284b164b142b1b490325042a7a486a2745263a063a953a653a053a472406284b164b142b1b49043b942a7a486a2b5ba65b764a263764284b164b142b140b1a051b4903250b3105310a3865263a163ba53a65340b1b3615361b26152613261b061506121606310 box27719_14_gram55_run0_eq (run_from_eq row27719Orientation.signs 32 103 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49084a643a6a274a472406242b1b49042a7a486a274a263a472406284b164b142b1b490325042a7a486a2745263a063a953a653a053a472406284b164b142b1b490 box27719_14_gram55_run32_eq (run_from_eq row27719Orientation.signs 32 71 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b490 box27719_14_gram55_run64_eq (run_from_eq row27719Orientation.signs 32 39 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764 box27719_14_gram55_run96_eq (run_from_eq row27719Orientation.signs 32 7 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486 box27719_14_gram55_run128_eq (box27719_14_gram55_run160_eq)))))

private def box27719_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram55_run160 0 0 1 6 (110106906734254) false).map Grid.toRows)
private def box27719_14_gram55_left : Option (Grid 12) := box27719_14_gram55_leftRows.map Grid.ofRows
private theorem box27719_14_gram55_left_eq : splitChild? row27719Orientation.signs box27719_14_gram55_run160 0 0 1 6 (110106906734254) false = box27719_14_gram55_left := by decide +kernel

private def box27719_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram55_run160 0 0 1 6 (110106906734254) true).map Grid.toRows)
private def box27719_14_gram55_right : Option (Grid 12) := box27719_14_gram55_rightRows.map Grid.ofRows
private theorem box27719_14_gram55_right_eq : splitChild? row27719Orientation.signs box27719_14_gram55_run160 0 0 1 6 (110106906734254) true = box27719_14_gram55_right := by decide +kernel

private def box27719_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram55_left.bind (run row27719Orientation.signs 2 0x94304310))).map Grid.toRows)
private def box27719_14_gram56_run0 : Option (Grid 12) := box27719_14_gram56_run0Rows.map Grid.ofRows
private theorem box27719_14_gram56_run0_eq : (box27719_14_gram55_left.bind (run row27719Orientation.signs 2 0x94304310)) = box27719_14_gram56_run0 := by decide +kernel

private theorem box27719_14_gram56_run : box27719_14_gram55_left.bind (run row27719Orientation.signs 2 0x94304310) = box27719_14_gram56_run0 :=
  box27719_14_gram56_run0_eq

def box27719_14_gram56 : Tree 12 := .close 2 0x94304310
private theorem box27719_14_gram56_checked : box27719_14_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram56_run (by decide +kernel)

private def box27719_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram55_right.bind (run row27719Orientation.signs 2 0x94304310))).map Grid.toRows)
private def box27719_14_gram57_run0 : Option (Grid 12) := box27719_14_gram57_run0Rows.map Grid.ofRows
private theorem box27719_14_gram57_run0_eq : (box27719_14_gram55_right.bind (run row27719Orientation.signs 2 0x94304310)) = box27719_14_gram57_run0 := by decide +kernel

private theorem box27719_14_gram57_run : box27719_14_gram55_right.bind (run row27719Orientation.signs 2 0x94304310) = box27719_14_gram57_run0 :=
  box27719_14_gram57_run0_eq

def box27719_14_gram57 : Tree 12 := .close 2 0x94304310
private theorem box27719_14_gram57_checked : box27719_14_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram57_run (by decide +kernel)

def box27719_14_gram55 : Tree 12 := .split 167 0x90a740a7a486a6b5a095a07495a390a3ba93a07364727062764284b164b142b173a0b490a9706470974042a784a6a48697b4736476a3a47270624062b742764284b164b142b1b49042a784a6a486a274736476a3a4724062764284b164b142b1b490431042a784a6a486a2747364a4724062764284b164b142b14031b490431073a842a784a643a6a486a2748764a4724062764284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49042a784a643a6a486a274a472406284b164b142b14031b49084a643a6a274a472406242b1b49042a7a486a274a263a472406284b164b142b1b490325042a7a486a2745263a063a953a653a053a472406284b164b142b1b49043b942a7a486a2b5ba65b764a263764284b164b142b140b1a051b4903250b3105310a3865263a163ba53a65340b1b3615361b26152613261b061506121606310 1 6 (110106906734254) box27719_14_gram56 box27719_14_gram57
private theorem box27719_14_gram55_checked : box27719_14_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram55_run box27719_14_gram55_left_eq box27719_14_gram55_right_eq box27719_14_gram56_checked box27719_14_gram57_checked

private def box27719_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram54_right.bind (run row27719Orientation.signs 32 0x84a6a47242a7a486a274a47242a784a6a486a47284b184a6a274a472a274a163a47242a7a274a26342a7a486a386a2638163a65386b184b164b142b1b49032108163b261b06121606310))).map Grid.toRows)
private def box27719_14_gram58_run0 : Option (Grid 12) := box27719_14_gram58_run0Rows.map Grid.ofRows
private theorem box27719_14_gram58_run0_eq : (box27719_14_gram54_right.bind (run row27719Orientation.signs 32 0x84a6a47242a7a486a274a47242a784a6a486a47284b184a6a274a472a274a163a47242a7a274a26342a7a486a386a2638163a65386b184b164b142b1b49032108163b261b06121606310)) = box27719_14_gram58_run0 := by decide +kernel

private def box27719_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram58_run0.bind (run row27719Orientation.signs 5 0x84a6a47242a7a486a274))).map Grid.toRows)
private def box27719_14_gram58_run32 : Option (Grid 12) := box27719_14_gram58_run32Rows.map Grid.ofRows
private theorem box27719_14_gram58_run32_eq : (box27719_14_gram58_run0.bind (run row27719Orientation.signs 5 0x84a6a47242a7a486a274)) = box27719_14_gram58_run32 := by decide +kernel

private theorem box27719_14_gram58_run : box27719_14_gram54_right.bind (run row27719Orientation.signs 37 0x84a6a47242a7a486a274a47242a784a6a486a47284b184a6a274a472a274a163a47242a7a274a26342a7a486a386a2638163a65386b184b164b142b1b49032108163b261b06121606310) = box27719_14_gram58_run32 :=
  run_from_eq row27719Orientation.signs 32 5 0x84a6a47242a7a486a274a47242a784a6a486a47284b184a6a274a472a274a163a47242a7a274a26342a7a486a386a2638163a65386b184b164b142b1b49032108163b261b06121606310 box27719_14_gram58_run0_eq (box27719_14_gram58_run32_eq)

private def box27719_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram58_run32 0 0 1 6 (110106906734254) false).map Grid.toRows)
private def box27719_14_gram58_left : Option (Grid 12) := box27719_14_gram58_leftRows.map Grid.ofRows
private theorem box27719_14_gram58_left_eq : splitChild? row27719Orientation.signs box27719_14_gram58_run32 0 0 1 6 (110106906734254) false = box27719_14_gram58_left := by decide +kernel

private def box27719_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram58_run32 0 0 1 6 (110106906734254) true).map Grid.toRows)
private def box27719_14_gram58_right : Option (Grid 12) := box27719_14_gram58_rightRows.map Grid.ofRows
private theorem box27719_14_gram58_right_eq : splitChild? row27719Orientation.signs box27719_14_gram58_run32 0 0 1 6 (110106906734254) true = box27719_14_gram58_right := by decide +kernel

private def box27719_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram58_left.bind (run row27719Orientation.signs 17 0xb42042a7a486a2b5a65340b286b164b142b140b1ba615361b2615261b06121606310))).map Grid.toRows)
private def box27719_14_gram59_run0 : Option (Grid 12) := box27719_14_gram59_run0Rows.map Grid.ofRows
private theorem box27719_14_gram59_run0_eq : (box27719_14_gram58_left.bind (run row27719Orientation.signs 17 0xb42042a7a486a2b5a65340b286b164b142b140b1ba615361b2615261b06121606310)) = box27719_14_gram59_run0 := by decide +kernel

private theorem box27719_14_gram59_run : box27719_14_gram58_left.bind (run row27719Orientation.signs 17 0xb42042a7a486a2b5a65340b286b164b142b140b1ba615361b2615261b06121606310) = box27719_14_gram59_run0 :=
  box27719_14_gram59_run0_eq

def box27719_14_gram59 : Tree 12 := .close 17 0xb42042a7a486a2b5a65340b286b164b142b140b1ba615361b2615261b06121606310
private theorem box27719_14_gram59_checked : box27719_14_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram59_run (by decide +kernel)

private def box27719_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram58_right.bind (run row27719Orientation.signs 11 0xb42042a7a486a25364b1536152613261b06121606310))).map Grid.toRows)
private def box27719_14_gram60_run0 : Option (Grid 12) := box27719_14_gram60_run0Rows.map Grid.ofRows
private theorem box27719_14_gram60_run0_eq : (box27719_14_gram58_right.bind (run row27719Orientation.signs 11 0xb42042a7a486a25364b1536152613261b06121606310)) = box27719_14_gram60_run0 := by decide +kernel

private theorem box27719_14_gram60_run : box27719_14_gram58_right.bind (run row27719Orientation.signs 11 0xb42042a7a486a25364b1536152613261b06121606310) = box27719_14_gram60_run0 :=
  box27719_14_gram60_run0_eq

def box27719_14_gram60 : Tree 12 := .close 11 0xb42042a7a486a25364b1536152613261b06121606310
private theorem box27719_14_gram60_checked : box27719_14_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram60_run (by decide +kernel)

def box27719_14_gram58 : Tree 12 := .split 37 0x84a6a47242a7a486a274a47242a784a6a486a47284b184a6a274a472a274a163a47242a7a274a26342a7a486a386a2638163a65386b184b164b142b1b49032108163b261b06121606310 1 6 (110106906734254) box27719_14_gram59 box27719_14_gram60
private theorem box27719_14_gram58_checked : box27719_14_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram58_run box27719_14_gram58_left_eq box27719_14_gram58_right_eq box27719_14_gram59_checked box27719_14_gram60_checked

def box27719_14_gram54 : Tree 12 := .split 9 0xa98384b9a38686b1b490b1656481b0616310 0 6 (175476098089294) box27719_14_gram55 box27719_14_gram58
private theorem box27719_14_gram54_checked : box27719_14_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram54_run box27719_14_gram54_left_eq box27719_14_gram54_right_eq box27719_14_gram55_checked box27719_14_gram58_checked

def box27719_14_gram46 : Tree 12 := .split 9 0x64b9965396a38493a98343b1a386b3656310 1 6 (99190343181918) box27719_14_gram47 box27719_14_gram54
private theorem box27719_14_gram46_checked : box27719_14_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram46_run box27719_14_gram46_left_eq box27719_14_gram46_right_eq box27719_14_gram47_checked box27719_14_gram54_checked

private theorem box27719_14_gram61_run : box27719_14_gram45_right.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram45_right :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram45_right

private def box27719_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram45_right 0 0 1 6 (99190343181918) false).map Grid.toRows)
private def box27719_14_gram61_left : Option (Grid 12) := box27719_14_gram61_leftRows.map Grid.ofRows
private theorem box27719_14_gram61_left_eq : splitChild? row27719Orientation.signs box27719_14_gram45_right 0 0 1 6 (99190343181918) false = box27719_14_gram61_left := by decide +kernel

private def box27719_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram45_right 0 0 1 6 (99190343181918) true).map Grid.toRows)
private def box27719_14_gram61_right : Option (Grid 12) := box27719_14_gram61_rightRows.map Grid.ofRows
private theorem box27719_14_gram61_right_eq : splitChild? row27719Orientation.signs box27719_14_gram45_right 0 0 1 6 (99190343181918) true = box27719_14_gram61_right := by decide +kernel

private def box27719_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram61_left.bind (run row27719Orientation.signs 7 0x3210b26121b0b061b165b2612160))).map Grid.toRows)
private def box27719_14_gram62_run0 : Option (Grid 12) := box27719_14_gram62_run0Rows.map Grid.ofRows
private theorem box27719_14_gram62_run0_eq : (box27719_14_gram61_left.bind (run row27719Orientation.signs 7 0x3210b26121b0b061b165b2612160)) = box27719_14_gram62_run0 := by decide +kernel

private theorem box27719_14_gram62_run : box27719_14_gram61_left.bind (run row27719Orientation.signs 7 0x3210b26121b0b061b165b2612160) = box27719_14_gram62_run0 :=
  box27719_14_gram62_run0_eq

private def box27719_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram62_run0 0 0 0 6 (198044980524768) false).map Grid.toRows)
private def box27719_14_gram62_left : Option (Grid 12) := box27719_14_gram62_leftRows.map Grid.ofRows
private theorem box27719_14_gram62_left_eq : splitChild? row27719Orientation.signs box27719_14_gram62_run0 0 0 0 6 (198044980524768) false = box27719_14_gram62_left := by decide +kernel

private def box27719_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram62_run0 0 0 0 6 (198044980524768) true).map Grid.toRows)
private def box27719_14_gram62_right : Option (Grid 12) := box27719_14_gram62_rightRows.map Grid.ofRows
private theorem box27719_14_gram62_right_eq : splitChild? row27719Orientation.signs box27719_14_gram62_run0 0 0 0 6 (198044980524768) true = box27719_14_gram62_right := by decide +kernel

private def box27719_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram62_left.bind (run row27719Orientation.signs 7 0x84b184b98163b490b410b0616310))).map Grid.toRows)
private def box27719_14_gram63_run0 : Option (Grid 12) := box27719_14_gram63_run0Rows.map Grid.ofRows
private theorem box27719_14_gram63_run0_eq : (box27719_14_gram62_left.bind (run row27719Orientation.signs 7 0x84b184b98163b490b410b0616310)) = box27719_14_gram63_run0 := by decide +kernel

private theorem box27719_14_gram63_run : box27719_14_gram62_left.bind (run row27719Orientation.signs 7 0x84b184b98163b490b410b0616310) = box27719_14_gram63_run0 :=
  box27719_14_gram63_run0_eq

private def box27719_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram63_run0 0 0 1 6 (88273779629582) false).map Grid.toRows)
private def box27719_14_gram63_left : Option (Grid 12) := box27719_14_gram63_leftRows.map Grid.ofRows
private theorem box27719_14_gram63_left_eq : splitChild? row27719Orientation.signs box27719_14_gram63_run0 0 0 1 6 (88273779629582) false = box27719_14_gram63_left := by decide +kernel

private def box27719_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram63_run0 0 0 1 6 (88273779629582) true).map Grid.toRows)
private def box27719_14_gram63_right : Option (Grid 12) := box27719_14_gram63_rightRows.map Grid.ofRows
private theorem box27719_14_gram63_right_eq : splitChild? row27719Orientation.signs box27719_14_gram63_run0 0 0 1 6 (88273779629582) true = box27719_14_gram63_right := by decide +kernel

private def box27719_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram63_left.bind (run row27719Orientation.signs 25 0xb42121b0b49042a7a486a2b586b184b164b142b140b16481ba61b2615261b06121b0b490a186b165816386b1b261b0616310))).map Grid.toRows)
private def box27719_14_gram64_run0 : Option (Grid 12) := box27719_14_gram64_run0Rows.map Grid.ofRows
private theorem box27719_14_gram64_run0_eq : (box27719_14_gram63_left.bind (run row27719Orientation.signs 25 0xb42121b0b49042a7a486a2b586b184b164b142b140b16481ba61b2615261b06121b0b490a186b165816386b1b261b0616310)) = box27719_14_gram64_run0 := by decide +kernel

private theorem box27719_14_gram64_run : box27719_14_gram63_left.bind (run row27719Orientation.signs 25 0xb42121b0b49042a7a486a2b586b184b164b142b140b16481ba61b2615261b06121b0b490a186b165816386b1b261b0616310) = box27719_14_gram64_run0 :=
  box27719_14_gram64_run0_eq

def box27719_14_gram64 : Tree 12 := .close 25 0xb42121b0b49042a7a486a2b586b184b164b142b140b16481ba61b2615261b06121b0b490a186b165816386b1b261b0616310
private theorem box27719_14_gram64_checked : box27719_14_gram64.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram64_run (by decide +kernel)

private def box27719_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram63_right.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481ba61b261526121b0b490a186b16586b1b061))).map Grid.toRows)
private def box27719_14_gram65_run0 : Option (Grid 12) := box27719_14_gram65_run0Rows.map Grid.ofRows
private theorem box27719_14_gram65_run0_eq : (box27719_14_gram63_right.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481ba61b261526121b0b490a186b16586b1b061)) = box27719_14_gram65_run0 := by decide +kernel

private theorem box27719_14_gram65_run : box27719_14_gram63_right.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481ba61b261526121b0b490a186b16586b1b061) = box27719_14_gram65_run0 :=
  box27719_14_gram65_run0_eq

def box27719_14_gram65 : Tree 12 := .close 17 0x42a7a486a2b586b184b164b142b16481ba61b261526121b0b490a186b16586b1b061
private theorem box27719_14_gram65_checked : box27719_14_gram65.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram65_run (by decide +kernel)

def box27719_14_gram63 : Tree 12 := .split 7 0x84b184b98163b490b410b0616310 1 6 (88273779629582) box27719_14_gram64 box27719_14_gram65
private theorem box27719_14_gram63_checked : box27719_14_gram63.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram63_run box27719_14_gram63_left_eq box27719_14_gram63_right_eq box27719_14_gram64_checked box27719_14_gram65_checked

private def box27719_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram62_right.bind (run row27719Orientation.signs 32 0xb394b493b421432121b043b942a7a486a26386b184b16481b3216321b4903210a386816386b184b143b142b140b1b261b321632121b0b490321084b981633261b06121b0b4906310b165b49386b143b1b361b261b061b321216061206310))).map Grid.toRows)
private def box27719_14_gram66_run0 : Option (Grid 12) := box27719_14_gram66_run0Rows.map Grid.ofRows
private theorem box27719_14_gram66_run0_eq : (box27719_14_gram62_right.bind (run row27719Orientation.signs 32 0xb394b493b421432121b043b942a7a486a26386b184b16481b3216321b4903210a386816386b184b143b142b140b1b261b321632121b0b490321084b981633261b06121b0b4906310b165b49386b143b1b361b261b061b321216061206310)) = box27719_14_gram66_run0 := by decide +kernel

private def box27719_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram66_run0.bind (run row27719Orientation.signs 15 0xb394b493b421432121b043b942a7a486a26386b184b16481b3216321b490))).map Grid.toRows)
private def box27719_14_gram66_run32 : Option (Grid 12) := box27719_14_gram66_run32Rows.map Grid.ofRows
private theorem box27719_14_gram66_run32_eq : (box27719_14_gram66_run0.bind (run row27719Orientation.signs 15 0xb394b493b421432121b043b942a7a486a26386b184b16481b3216321b490)) = box27719_14_gram66_run32 := by decide +kernel

private theorem box27719_14_gram66_run : box27719_14_gram62_right.bind (run row27719Orientation.signs 47 0xb394b493b421432121b043b942a7a486a26386b184b16481b3216321b4903210a386816386b184b143b142b140b1b261b321632121b0b490321084b981633261b06121b0b4906310b165b49386b143b1b361b261b061b321216061206310) = box27719_14_gram66_run32 :=
  run_from_eq row27719Orientation.signs 32 15 0xb394b493b421432121b043b942a7a486a26386b184b16481b3216321b4903210a386816386b184b143b142b140b1b261b321632121b0b490321084b981633261b06121b0b4906310b165b49386b143b1b361b261b061b321216061206310 box27719_14_gram66_run0_eq (box27719_14_gram66_run32_eq)

def box27719_14_gram66 : Tree 12 := .close 47 0xb394b493b421432121b043b942a7a486a26386b184b16481b3216321b4903210a386816386b184b143b142b140b1b261b321632121b0b490321084b981633261b06121b0b4906310b165b49386b143b1b361b261b061b321216061206310
private theorem box27719_14_gram66_checked : box27719_14_gram66.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram66_run (by decide +kernel)

def box27719_14_gram62 : Tree 12 := .split 7 0x3210b26121b0b061b165b2612160 0 6 (198044980524768) box27719_14_gram63 box27719_14_gram66
private theorem box27719_14_gram62_checked : box27719_14_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram62_run box27719_14_gram62_left_eq box27719_14_gram62_right_eq box27719_14_gram63_checked box27719_14_gram66_checked

private def box27719_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram61_right.bind (run row27719Orientation.signs 11 0x84b96481b490b410849386b143b1b061b365b1656310))).map Grid.toRows)
private def box27719_14_gram67_run0 : Option (Grid 12) := box27719_14_gram67_run0Rows.map Grid.ofRows
private theorem box27719_14_gram67_run0_eq : (box27719_14_gram61_right.bind (run row27719Orientation.signs 11 0x84b96481b490b410849386b143b1b061b365b1656310)) = box27719_14_gram67_run0 := by decide +kernel

private theorem box27719_14_gram67_run : box27719_14_gram61_right.bind (run row27719Orientation.signs 11 0x84b96481b490b410849386b143b1b061b365b1656310) = box27719_14_gram67_run0 :=
  box27719_14_gram67_run0_eq

private def box27719_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram67_run0 0 0 0 6 (198044980524768) false).map Grid.toRows)
private def box27719_14_gram67_left : Option (Grid 12) := box27719_14_gram67_leftRows.map Grid.ofRows
private theorem box27719_14_gram67_left_eq : splitChild? row27719Orientation.signs box27719_14_gram67_run0 0 0 0 6 (198044980524768) false = box27719_14_gram67_left := by decide +kernel

private def box27719_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram67_run0 0 0 0 6 (198044980524768) true).map Grid.toRows)
private def box27719_14_gram67_right : Option (Grid 12) := box27719_14_gram67_rightRows.map Grid.ofRows
private theorem box27719_14_gram67_right_eq : splitChild? row27719Orientation.signs box27719_14_gram67_run0 0 0 0 6 (198044980524768) true = box27719_14_gram67_right := by decide +kernel

private def box27719_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram67_left.bind (run row27719Orientation.signs 32 0x84a6a47242a7a274a472a486a274a47242a7a274a263a163a47284b1648142a7a486a386a186a263816386b184b16481816386b184b164b142b1b4903210a3868163b261b06121606310))).map Grid.toRows)
private def box27719_14_gram68_run0 : Option (Grid 12) := box27719_14_gram68_run0Rows.map Grid.ofRows
private theorem box27719_14_gram68_run0_eq : (box27719_14_gram67_left.bind (run row27719Orientation.signs 32 0x84a6a47242a7a274a472a486a274a47242a7a274a263a163a47284b1648142a7a486a386a186a263816386b184b16481816386b184b164b142b1b4903210a3868163b261b06121606310)) = box27719_14_gram68_run0 := by decide +kernel

private def box27719_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram68_run0.bind (run row27719Orientation.signs 5 0x84a6a47242a7a274a472))).map Grid.toRows)
private def box27719_14_gram68_run32 : Option (Grid 12) := box27719_14_gram68_run32Rows.map Grid.ofRows
private theorem box27719_14_gram68_run32_eq : (box27719_14_gram68_run0.bind (run row27719Orientation.signs 5 0x84a6a47242a7a274a472)) = box27719_14_gram68_run32 := by decide +kernel

private theorem box27719_14_gram68_run : box27719_14_gram67_left.bind (run row27719Orientation.signs 37 0x84a6a47242a7a274a472a486a274a47242a7a274a263a163a47284b1648142a7a486a386a186a263816386b184b16481816386b184b164b142b1b4903210a3868163b261b06121606310) = box27719_14_gram68_run32 :=
  run_from_eq row27719Orientation.signs 32 5 0x84a6a47242a7a274a472a486a274a47242a7a274a263a163a47284b1648142a7a486a386a186a263816386b184b16481816386b184b164b142b1b4903210a3868163b261b06121606310 box27719_14_gram68_run0_eq (box27719_14_gram68_run32_eq)

private def box27719_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram68_run32 0 0 1 6 (110106906734254) false).map Grid.toRows)
private def box27719_14_gram68_left : Option (Grid 12) := box27719_14_gram68_leftRows.map Grid.ofRows
private theorem box27719_14_gram68_left_eq : splitChild? row27719Orientation.signs box27719_14_gram68_run32 0 0 1 6 (110106906734254) false = box27719_14_gram68_left := by decide +kernel

private def box27719_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram68_run32 0 0 1 6 (110106906734254) true).map Grid.toRows)
private def box27719_14_gram68_right : Option (Grid 12) := box27719_14_gram68_rightRows.map Grid.ofRows
private theorem box27719_14_gram68_right_eq : splitChild? row27719Orientation.signs box27719_14_gram68_run32 0 0 1 6 (110106906734254) true = box27719_14_gram68_right := by decide +kernel

private def box27719_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram68_left.bind (run row27719Orientation.signs 20 0xb42142b021b0b490b240b42042a7a486a2b5b16540b286b164b140b16481ba61b2615261b0612160))).map Grid.toRows)
private def box27719_14_gram69_run0 : Option (Grid 12) := box27719_14_gram69_run0Rows.map Grid.ofRows
private theorem box27719_14_gram69_run0_eq : (box27719_14_gram68_left.bind (run row27719Orientation.signs 20 0xb42142b021b0b490b240b42042a7a486a2b5b16540b286b164b140b16481ba61b2615261b0612160)) = box27719_14_gram69_run0 := by decide +kernel

private theorem box27719_14_gram69_run : box27719_14_gram68_left.bind (run row27719Orientation.signs 20 0xb42142b021b0b490b240b42042a7a486a2b5b16540b286b164b140b16481ba61b2615261b0612160) = box27719_14_gram69_run0 :=
  box27719_14_gram69_run0_eq

def box27719_14_gram69 : Tree 12 := .close 20 0xb42142b021b0b490b240b42042a7a486a2b5b16540b286b164b140b16481ba61b2615261b0612160
private theorem box27719_14_gram69_checked : box27719_14_gram69.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram69_run (by decide +kernel)

private def box27719_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram68_right.bind (run row27719Orientation.signs 17 0xb42121b0b490b240b42042a7a486a263a65386b140b164815361b2613261b0616310))).map Grid.toRows)
private def box27719_14_gram70_run0 : Option (Grid 12) := box27719_14_gram70_run0Rows.map Grid.ofRows
private theorem box27719_14_gram70_run0_eq : (box27719_14_gram68_right.bind (run row27719Orientation.signs 17 0xb42121b0b490b240b42042a7a486a263a65386b140b164815361b2613261b0616310)) = box27719_14_gram70_run0 := by decide +kernel

private theorem box27719_14_gram70_run : box27719_14_gram68_right.bind (run row27719Orientation.signs 17 0xb42121b0b490b240b42042a7a486a263a65386b140b164815361b2613261b0616310) = box27719_14_gram70_run0 :=
  box27719_14_gram70_run0_eq

def box27719_14_gram70 : Tree 12 := .close 17 0xb42121b0b490b240b42042a7a486a263a65386b140b164815361b2613261b0616310
private theorem box27719_14_gram70_checked : box27719_14_gram70.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram70_run (by decide +kernel)

def box27719_14_gram68 : Tree 12 := .split 37 0x84a6a47242a7a274a472a486a274a47242a7a274a263a163a47284b1648142a7a486a386a186a263816386b184b16481816386b184b164b142b1b4903210a3868163b261b06121606310 1 6 (110106906734254) box27719_14_gram69 box27719_14_gram70
private theorem box27719_14_gram68_checked : box27719_14_gram68.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram68_run box27719_14_gram68_left_eq box27719_14_gram68_right_eq box27719_14_gram69_checked box27719_14_gram70_checked

private theorem box27719_14_gram71_run : box27719_14_gram67_right.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram67_right :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram67_right

private def box27719_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram67_right 0 0 1 6 (110106906734254) false).map Grid.toRows)
private def box27719_14_gram71_left : Option (Grid 12) := box27719_14_gram71_leftRows.map Grid.ofRows
private theorem box27719_14_gram71_left_eq : splitChild? row27719Orientation.signs box27719_14_gram67_right 0 0 1 6 (110106906734254) false = box27719_14_gram71_left := by decide +kernel

private def box27719_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram67_right 0 0 1 6 (110106906734254) true).map Grid.toRows)
private def box27719_14_gram71_right : Option (Grid 12) := box27719_14_gram71_rightRows.map Grid.ofRows
private theorem box27719_14_gram71_right_eq : splitChild? row27719Orientation.signs box27719_14_gram67_right 0 0 1 6 (110106906734254) true = box27719_14_gram71_right := by decide +kernel

private def box27719_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram71_left.bind (run row27719Orientation.signs 17 0x42a7a486a2b584b164b142b1ba61526121b0b490a186b1658163b261b06121606310))).map Grid.toRows)
private def box27719_14_gram72_run0 : Option (Grid 12) := box27719_14_gram72_run0Rows.map Grid.ofRows
private theorem box27719_14_gram72_run0_eq : (box27719_14_gram71_left.bind (run row27719Orientation.signs 17 0x42a7a486a2b584b164b142b1ba61526121b0b490a186b1658163b261b06121606310)) = box27719_14_gram72_run0 := by decide +kernel

private theorem box27719_14_gram72_run : box27719_14_gram71_left.bind (run row27719Orientation.signs 17 0x42a7a486a2b584b164b142b1ba61526121b0b490a186b1658163b261b06121606310) = box27719_14_gram72_run0 :=
  box27719_14_gram72_run0_eq

def box27719_14_gram72 : Tree 12 := .close 17 0x42a7a486a2b584b164b142b1ba61526121b0b490a186b1658163b261b06121606310
private theorem box27719_14_gram72_checked : box27719_14_gram72.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram72_run (by decide +kernel)

private def box27719_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram71_right.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b261b49053103210a386b1658163b061506121606310))).map Grid.toRows)
private def box27719_14_gram73_run0 : Option (Grid 12) := box27719_14_gram73_run0Rows.map Grid.ofRows
private theorem box27719_14_gram73_run0_eq : (box27719_14_gram71_right.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b261b49053103210a386b1658163b061506121606310)) = box27719_14_gram73_run0 := by decide +kernel

private theorem box27719_14_gram73_run : box27719_14_gram71_right.bind (run row27719Orientation.signs 19 0x42a7a486a263a65386b184b164b142b1b261b49053103210a386b1658163b061506121606310) = box27719_14_gram73_run0 :=
  box27719_14_gram73_run0_eq

def box27719_14_gram73 : Tree 12 := .close 19 0x42a7a486a263a65386b184b164b142b1b261b49053103210a386b1658163b061506121606310
private theorem box27719_14_gram73_checked : box27719_14_gram73.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram73_run (by decide +kernel)

def box27719_14_gram71 : Tree 12 := .split 0 0x0 1 6 (110106906734254) box27719_14_gram72 box27719_14_gram73
private theorem box27719_14_gram71_checked : box27719_14_gram71.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram71_run box27719_14_gram71_left_eq box27719_14_gram71_right_eq box27719_14_gram72_checked box27719_14_gram73_checked

def box27719_14_gram67 : Tree 12 := .split 11 0x84b96481b490b410849386b143b1b061b365b1656310 0 6 (198044980524768) box27719_14_gram68 box27719_14_gram71
private theorem box27719_14_gram67_checked : box27719_14_gram67.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram67_run box27719_14_gram67_left_eq box27719_14_gram67_right_eq box27719_14_gram68_checked box27719_14_gram71_checked

def box27719_14_gram61 : Tree 12 := .split 0 0x0 1 6 (99190343181918) box27719_14_gram62 box27719_14_gram67
private theorem box27719_14_gram61_checked : box27719_14_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram61_run box27719_14_gram61_left_eq box27719_14_gram61_right_eq box27719_14_gram62_checked box27719_14_gram67_checked

def box27719_14_gram45 : Tree 12 := .split 6 0x645184b154b1b165b0655061 0 6 (186760539307031) box27719_14_gram46 box27719_14_gram61
theorem box27719_14_gram45_checked : box27719_14_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram45_run box27719_14_gram45_left_eq box27719_14_gram45_right_eq box27719_14_gram46_checked box27719_14_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
