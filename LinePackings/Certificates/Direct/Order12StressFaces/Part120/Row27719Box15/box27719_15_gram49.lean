module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

/-! # Gram checks for row 27719 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram35_right.bind (run row27719Orientation.signs 5 0x84b154b1b165b0655061))).map Grid.toRows)
private def box27719_15_gram49_run0 : Option (Grid 12) := box27719_15_gram49_run0Rows.map Grid.ofRows
private theorem box27719_15_gram49_run0_eq : (box27719_15_gram35_right.bind (run row27719Orientation.signs 5 0x84b154b1b165b0655061)) = box27719_15_gram49_run0 := by decide +kernel

private theorem box27719_15_gram49_run : box27719_15_gram35_right.bind (run row27719Orientation.signs 5 0x84b154b1b165b0655061) = box27719_15_gram49_run0 :=
  box27719_15_gram49_run0_eq

private def box27719_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram49_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27719_15_gram49_left : Option (Grid 12) := box27719_15_gram49_leftRows.map Grid.ofRows
private theorem box27719_15_gram49_left_eq : splitChild? row27719Orientation.signs box27719_15_gram49_run0 0 0 0 6 (187221046937459) false = box27719_15_gram49_left := by decide +kernel

private def box27719_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram49_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27719_15_gram49_right : Option (Grid 12) := box27719_15_gram49_rightRows.map Grid.ofRows
private theorem box27719_15_gram49_right_eq : splitChild? row27719Orientation.signs box27719_15_gram49_run0 0 0 0 6 (187221046937459) true = box27719_15_gram49_right := by decide +kernel

private def box27719_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram49_left.bind (run row27719Orientation.signs 4 0x849343b1b3656310))).map Grid.toRows)
private def box27719_15_gram50_run0 : Option (Grid 12) := box27719_15_gram50_run0Rows.map Grid.ofRows
private theorem box27719_15_gram50_run0_eq : (box27719_15_gram49_left.bind (run row27719Orientation.signs 4 0x849343b1b3656310)) = box27719_15_gram50_run0 := by decide +kernel

private theorem box27719_15_gram50_run : box27719_15_gram49_left.bind (run row27719Orientation.signs 4 0x849343b1b3656310) = box27719_15_gram50_run0 :=
  box27719_15_gram50_run0_eq

private def box27719_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram50_run0 0 0 1 6 (99937397913166) false).map Grid.toRows)
private def box27719_15_gram50_left : Option (Grid 12) := box27719_15_gram50_leftRows.map Grid.ofRows
private theorem box27719_15_gram50_left_eq : splitChild? row27719Orientation.signs box27719_15_gram50_run0 0 0 1 6 (99937397913166) false = box27719_15_gram50_left := by decide +kernel

private def box27719_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram50_run0 0 0 1 6 (99937397913166) true).map Grid.toRows)
private def box27719_15_gram50_right : Option (Grid 12) := box27719_15_gram50_rightRows.map Grid.ofRows
private theorem box27719_15_gram50_right_eq : splitChild? row27719Orientation.signs box27719_15_gram50_run0 0 0 1 6 (99937397913166) true = box27719_15_gram50_right := by decide +kernel

private def box27719_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram50_left.bind (run row27719Orientation.signs 7 0x84b9ba61b490b410a186b165b061))).map Grid.toRows)
private def box27719_15_gram51_run0 : Option (Grid 12) := box27719_15_gram51_run0Rows.map Grid.ofRows
private theorem box27719_15_gram51_run0_eq : (box27719_15_gram50_left.bind (run row27719Orientation.signs 7 0x84b9ba61b490b410a186b165b061)) = box27719_15_gram51_run0 := by decide +kernel

private theorem box27719_15_gram51_run : box27719_15_gram50_left.bind (run row27719Orientation.signs 7 0x84b9ba61b490b410a186b165b061) = box27719_15_gram51_run0 :=
  box27719_15_gram51_run0_eq

private def box27719_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram51_run0 0 0 0 6 (175982141581469) false).map Grid.toRows)
private def box27719_15_gram51_left : Option (Grid 12) := box27719_15_gram51_leftRows.map Grid.ofRows
private theorem box27719_15_gram51_left_eq : splitChild? row27719Orientation.signs box27719_15_gram51_run0 0 0 0 6 (175982141581469) false = box27719_15_gram51_left := by decide +kernel

private def box27719_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram51_run0 0 0 0 6 (175982141581469) true).map Grid.toRows)
private def box27719_15_gram51_right : Option (Grid 12) := box27719_15_gram51_rightRows.map Grid.ofRows
private theorem box27719_15_gram51_right_eq : splitChild? row27719Orientation.signs box27719_15_gram51_run0 0 0 0 6 (175982141581469) true = box27719_15_gram51_right := by decide +kernel

private def box27719_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram51_left.bind (run row27719Orientation.signs 1 0x64b1))).map Grid.toRows)
private def box27719_15_gram52_run0 : Option (Grid 12) := box27719_15_gram52_run0Rows.map Grid.ofRows
private theorem box27719_15_gram52_run0_eq : (box27719_15_gram51_left.bind (run row27719Orientation.signs 1 0x64b1)) = box27719_15_gram52_run0 := by decide +kernel

private theorem box27719_15_gram52_run : box27719_15_gram51_left.bind (run row27719Orientation.signs 1 0x64b1) = box27719_15_gram52_run0 :=
  box27719_15_gram52_run0_eq

private def box27719_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram52_run0 0 0 1 6 (89042911563167) false).map Grid.toRows)
private def box27719_15_gram52_left : Option (Grid 12) := box27719_15_gram52_leftRows.map Grid.ofRows
private theorem box27719_15_gram52_left_eq : splitChild? row27719Orientation.signs box27719_15_gram52_run0 0 0 1 6 (89042911563167) false = box27719_15_gram52_left := by decide +kernel

private def box27719_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram52_run0 0 0 1 6 (89042911563167) true).map Grid.toRows)
private def box27719_15_gram52_right : Option (Grid 12) := box27719_15_gram52_rightRows.map Grid.ofRows
private theorem box27719_15_gram52_right_eq : splitChild? row27719Orientation.signs box27719_15_gram52_run0 0 0 1 6 (89042911563167) true = box27719_15_gram52_right := by decide +kernel

private def box27719_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram52_left.bind (run row27719Orientation.signs 22 0xb42042a7a486a2b586b184b164b142b140b16481b2615261b061b490ba65b1658163a65386b1b06121606310))).map Grid.toRows)
private def box27719_15_gram53_run0 : Option (Grid 12) := box27719_15_gram53_run0Rows.map Grid.ofRows
private theorem box27719_15_gram53_run0_eq : (box27719_15_gram52_left.bind (run row27719Orientation.signs 22 0xb42042a7a486a2b586b184b164b142b140b16481b2615261b061b490ba65b1658163a65386b1b06121606310)) = box27719_15_gram53_run0 := by decide +kernel

private theorem box27719_15_gram53_run : box27719_15_gram52_left.bind (run row27719Orientation.signs 22 0xb42042a7a486a2b586b184b164b142b140b16481b2615261b061b490ba65b1658163a65386b1b06121606310) = box27719_15_gram53_run0 :=
  box27719_15_gram53_run0_eq

def box27719_15_gram53 : Tree 12 := .close 22 0xb42042a7a486a2b586b184b164b142b140b16481b2615261b061b490ba65b1658163a65386b1b06121606310
private theorem box27719_15_gram53_checked : box27719_15_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram53_run (by decide +kernel)

private def box27719_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram52_right.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b16481b490ba65b1658163a65386b1b2615261b06121606310))).map Grid.toRows)
private def box27719_15_gram54_run0 : Option (Grid 12) := box27719_15_gram54_run0Rows.map Grid.ofRows
private theorem box27719_15_gram54_run0_eq : (box27719_15_gram52_right.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b16481b490ba65b1658163a65386b1b2615261b06121606310)) = box27719_15_gram54_run0 := by decide +kernel

private theorem box27719_15_gram54_run : box27719_15_gram52_right.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b16481b490ba65b1658163a65386b1b2615261b06121606310) = box27719_15_gram54_run0 :=
  box27719_15_gram54_run0_eq

def box27719_15_gram54 : Tree 12 := .close 19 0x42a7a486a2b586b184b164b142b16481b490ba65b1658163a65386b1b2615261b06121606310
private theorem box27719_15_gram54_checked : box27719_15_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram54_run (by decide +kernel)

def box27719_15_gram52 : Tree 12 := .split 1 0x64b1 1 6 (89042911563167) box27719_15_gram53 box27719_15_gram54
private theorem box27719_15_gram52_checked : box27719_15_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram52_run box27719_15_gram52_left_eq box27719_15_gram52_right_eq box27719_15_gram53_checked box27719_15_gram54_checked

private def box27719_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram51_right.bind (run row27719Orientation.signs 10 0x84b1816386b1816386b164b1b4908163b0616310))).map Grid.toRows)
private def box27719_15_gram55_run0 : Option (Grid 12) := box27719_15_gram55_run0Rows.map Grid.ofRows
private theorem box27719_15_gram55_run0_eq : (box27719_15_gram51_right.bind (run row27719Orientation.signs 10 0x84b1816386b1816386b164b1b4908163b0616310)) = box27719_15_gram55_run0 := by decide +kernel

private theorem box27719_15_gram55_run : box27719_15_gram51_right.bind (run row27719Orientation.signs 10 0x84b1816386b1816386b164b1b4908163b0616310) = box27719_15_gram55_run0 :=
  box27719_15_gram55_run0_eq

private def box27719_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram55_run0 0 0 1 6 (89042911563167) false).map Grid.toRows)
private def box27719_15_gram55_left : Option (Grid 12) := box27719_15_gram55_leftRows.map Grid.ofRows
private theorem box27719_15_gram55_left_eq : splitChild? row27719Orientation.signs box27719_15_gram55_run0 0 0 1 6 (89042911563167) false = box27719_15_gram55_left := by decide +kernel

private def box27719_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram55_run0 0 0 1 6 (89042911563167) true).map Grid.toRows)
private def box27719_15_gram55_right : Option (Grid 12) := box27719_15_gram55_rightRows.map Grid.ofRows
private theorem box27719_15_gram55_right_eq : splitChild? row27719Orientation.signs box27719_15_gram55_run0 0 0 1 6 (89042911563167) true = box27719_15_gram55_right := by decide +kernel

private def box27719_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram55_left.bind (run row27719Orientation.signs 29 0xb24042a7a486a2b5ba65a65386b184b164b140b164815261b061532121b0b4905310a386b165816386b140b1b26152613261b061506121606310))).map Grid.toRows)
private def box27719_15_gram56_run0 : Option (Grid 12) := box27719_15_gram56_run0Rows.map Grid.ofRows
private theorem box27719_15_gram56_run0_eq : (box27719_15_gram55_left.bind (run row27719Orientation.signs 29 0xb24042a7a486a2b5ba65a65386b184b164b140b164815261b061532121b0b4905310a386b165816386b140b1b26152613261b061506121606310)) = box27719_15_gram56_run0 := by decide +kernel

private theorem box27719_15_gram56_run : box27719_15_gram55_left.bind (run row27719Orientation.signs 29 0xb24042a7a486a2b5ba65a65386b184b164b140b164815261b061532121b0b4905310a386b165816386b140b1b26152613261b061506121606310) = box27719_15_gram56_run0 :=
  box27719_15_gram56_run0_eq

def box27719_15_gram56 : Tree 12 := .close 29 0xb24042a7a486a2b5ba65a65386b184b164b140b164815261b061532121b0b4905310a386b165816386b140b1b26152613261b061506121606310
private theorem box27719_15_gram56_checked : box27719_15_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram56_run (by decide +kernel)

private def box27719_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram55_right.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481526121b0b490b1658163b261b06121606310))).map Grid.toRows)
private def box27719_15_gram57_run0 : Option (Grid 12) := box27719_15_gram57_run0Rows.map Grid.ofRows
private theorem box27719_15_gram57_run0_eq : (box27719_15_gram55_right.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481526121b0b490b1658163b261b06121606310)) = box27719_15_gram57_run0 := by decide +kernel

private theorem box27719_15_gram57_run : box27719_15_gram55_right.bind (run row27719Orientation.signs 17 0x42a7a486a2b586b184b164b142b16481526121b0b490b1658163b261b06121606310) = box27719_15_gram57_run0 :=
  box27719_15_gram57_run0_eq

def box27719_15_gram57 : Tree 12 := .close 17 0x42a7a486a2b586b184b164b142b16481526121b0b490b1658163b261b06121606310
private theorem box27719_15_gram57_checked : box27719_15_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram57_run (by decide +kernel)

def box27719_15_gram55 : Tree 12 := .split 10 0x84b1816386b1816386b164b1b4908163b0616310 1 6 (89042911563167) box27719_15_gram56 box27719_15_gram57
private theorem box27719_15_gram55_checked : box27719_15_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram55_run box27719_15_gram55_left_eq box27719_15_gram55_right_eq box27719_15_gram56_checked box27719_15_gram57_checked

def box27719_15_gram51 : Tree 12 := .split 7 0x84b9ba61b490b410a186b165b061 0 6 (175982141581469) box27719_15_gram52 box27719_15_gram55
private theorem box27719_15_gram51_checked : box27719_15_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram51_run box27719_15_gram51_left_eq box27719_15_gram51_right_eq box27719_15_gram52_checked box27719_15_gram55_checked

private def box27719_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram50_right.bind (run row27719Orientation.signs 8 0x84b986b16481b490b16586b1b0616451))).map Grid.toRows)
private def box27719_15_gram58_run0 : Option (Grid 12) := box27719_15_gram58_run0Rows.map Grid.ofRows
private theorem box27719_15_gram58_run0_eq : (box27719_15_gram50_right.bind (run row27719Orientation.signs 8 0x84b986b16481b490b16586b1b0616451)) = box27719_15_gram58_run0 := by decide +kernel

private theorem box27719_15_gram58_run : box27719_15_gram50_right.bind (run row27719Orientation.signs 8 0x84b986b16481b490b16586b1b0616451) = box27719_15_gram58_run0 :=
  box27719_15_gram58_run0_eq

private def box27719_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram58_run0 0 0 0 6 (175982141581469) false).map Grid.toRows)
private def box27719_15_gram58_left : Option (Grid 12) := box27719_15_gram58_leftRows.map Grid.ofRows
private theorem box27719_15_gram58_left_eq : splitChild? row27719Orientation.signs box27719_15_gram58_run0 0 0 0 6 (175982141581469) false = box27719_15_gram58_left := by decide +kernel

private def box27719_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram58_run0 0 0 0 6 (175982141581469) true).map Grid.toRows)
private def box27719_15_gram58_right : Option (Grid 12) := box27719_15_gram58_rightRows.map Grid.ofRows
private theorem box27719_15_gram58_right_eq : splitChild? row27719Orientation.signs box27719_15_gram58_run0 0 0 0 6 (175982141581469) true = box27719_15_gram58_right := by decide +kernel

private def box27719_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram58_left.bind (run row27719Orientation.signs 7 0x84b1b490a386ba53b361b0616310))).map Grid.toRows)
private def box27719_15_gram59_run0 : Option (Grid 12) := box27719_15_gram59_run0Rows.map Grid.ofRows
private theorem box27719_15_gram59_run0_eq : (box27719_15_gram58_left.bind (run row27719Orientation.signs 7 0x84b1b490a386ba53b361b0616310)) = box27719_15_gram59_run0 := by decide +kernel

private theorem box27719_15_gram59_run : box27719_15_gram58_left.bind (run row27719Orientation.signs 7 0x84b1b490a386ba53b361b0616310) = box27719_15_gram59_run0 :=
  box27719_15_gram59_run0_eq

private def box27719_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram59_run0 0 0 1 6 (110831884263165) false).map Grid.toRows)
private def box27719_15_gram59_left : Option (Grid 12) := box27719_15_gram59_leftRows.map Grid.ofRows
private theorem box27719_15_gram59_left_eq : splitChild? row27719Orientation.signs box27719_15_gram59_run0 0 0 1 6 (110831884263165) false = box27719_15_gram59_left := by decide +kernel

private def box27719_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram59_run0 0 0 1 6 (110831884263165) true).map Grid.toRows)
private def box27719_15_gram59_right : Option (Grid 12) := box27719_15_gram59_rightRows.map Grid.ofRows
private theorem box27719_15_gram59_right_eq : splitChild? row27719Orientation.signs box27719_15_gram59_run0 0 0 1 6 (110831884263165) true = box27719_15_gram59_right := by decide +kernel

private def box27719_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram59_left.bind (run row27719Orientation.signs 19 0xb094406264b1b42142a7a486a2b5ba65b1655263a65386b164b142b1b2615261b06121606310))).map Grid.toRows)
private def box27719_15_gram60_run0 : Option (Grid 12) := box27719_15_gram60_run0Rows.map Grid.ofRows
private theorem box27719_15_gram60_run0_eq : (box27719_15_gram59_left.bind (run row27719Orientation.signs 19 0xb094406264b1b42142a7a486a2b5ba65b1655263a65386b164b142b1b2615261b06121606310)) = box27719_15_gram60_run0 := by decide +kernel

private theorem box27719_15_gram60_run : box27719_15_gram59_left.bind (run row27719Orientation.signs 19 0xb094406264b1b42142a7a486a2b5ba65b1655263a65386b164b142b1b2615261b06121606310) = box27719_15_gram60_run0 :=
  box27719_15_gram60_run0_eq

def box27719_15_gram60 : Tree 12 := .close 19 0xb094406264b1b42142a7a486a2b5ba65b1655263a65386b164b142b1b2615261b06121606310
private theorem box27719_15_gram60_checked : box27719_15_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram60_run (by decide +kernel)

private def box27719_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram59_right.bind (run row27719Orientation.signs 18 0xb241b49042a7a486b165a263a653905386b164b140b15361b2613261b061506121606310))).map Grid.toRows)
private def box27719_15_gram61_run0 : Option (Grid 12) := box27719_15_gram61_run0Rows.map Grid.ofRows
private theorem box27719_15_gram61_run0_eq : (box27719_15_gram59_right.bind (run row27719Orientation.signs 18 0xb241b49042a7a486b165a263a653905386b164b140b15361b2613261b061506121606310)) = box27719_15_gram61_run0 := by decide +kernel

private theorem box27719_15_gram61_run : box27719_15_gram59_right.bind (run row27719Orientation.signs 18 0xb241b49042a7a486b165a263a653905386b164b140b15361b2613261b061506121606310) = box27719_15_gram61_run0 :=
  box27719_15_gram61_run0_eq

def box27719_15_gram61 : Tree 12 := .close 18 0xb241b49042a7a486b165a263a653905386b164b140b15361b2613261b061506121606310
private theorem box27719_15_gram61_checked : box27719_15_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram61_run (by decide +kernel)

def box27719_15_gram59 : Tree 12 := .split 7 0x84b1b490a386ba53b361b0616310 1 6 (110831884263165) box27719_15_gram60 box27719_15_gram61
private theorem box27719_15_gram59_checked : box27719_15_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram59_run box27719_15_gram59_left_eq box27719_15_gram59_right_eq box27719_15_gram60_checked box27719_15_gram61_checked

private def box27719_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram58_right.bind (run row27719Orientation.signs 11 0x84b1a3868163a65386b1b490a386a1638163b0616310))).map Grid.toRows)
private def box27719_15_gram62_run0 : Option (Grid 12) := box27719_15_gram62_run0Rows.map Grid.ofRows
private theorem box27719_15_gram62_run0_eq : (box27719_15_gram58_right.bind (run row27719Orientation.signs 11 0x84b1a3868163a65386b1b490a386a1638163b0616310)) = box27719_15_gram62_run0 := by decide +kernel

private theorem box27719_15_gram62_run : box27719_15_gram58_right.bind (run row27719Orientation.signs 11 0x84b1a3868163a65386b1b490a386a1638163b0616310) = box27719_15_gram62_run0 :=
  box27719_15_gram62_run0_eq

private def box27719_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram62_run0 0 0 1 6 (110831884263165) false).map Grid.toRows)
private def box27719_15_gram62_left : Option (Grid 12) := box27719_15_gram62_leftRows.map Grid.ofRows
private theorem box27719_15_gram62_left_eq : splitChild? row27719Orientation.signs box27719_15_gram62_run0 0 0 1 6 (110831884263165) false = box27719_15_gram62_left := by decide +kernel

private def box27719_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram62_run0 0 0 1 6 (110831884263165) true).map Grid.toRows)
private def box27719_15_gram62_right : Option (Grid 12) := box27719_15_gram62_rightRows.map Grid.ofRows
private theorem box27719_15_gram62_right_eq : splitChild? row27719Orientation.signs box27719_15_gram62_run0 0 0 1 6 (110831884263165) true = box27719_15_gram62_right := by decide +kernel

private def box27719_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram62_left.bind (run row27719Orientation.signs 32 0x308787a673a673868764764286b184b164b142b1b261b42121b0b49042a7a486a2b5ba65b1658163a65386b164b142b1ba6173615361b2615261b06121606310))).map Grid.toRows)
private def box27719_15_gram63_run0 : Option (Grid 12) := box27719_15_gram63_run0Rows.map Grid.ofRows
private theorem box27719_15_gram63_run0_eq : (box27719_15_gram62_left.bind (run row27719Orientation.signs 32 0x308787a673a673868764764286b184b164b142b1b261b42121b0b49042a7a486a2b5ba65b1658163a65386b164b142b1ba6173615361b2615261b06121606310)) = box27719_15_gram63_run0 := by decide +kernel

private theorem box27719_15_gram63_run : box27719_15_gram62_left.bind (run row27719Orientation.signs 32 0x308787a673a673868764764286b184b164b142b1b261b42121b0b49042a7a486a2b5ba65b1658163a65386b164b142b1ba6173615361b2615261b06121606310) = box27719_15_gram63_run0 :=
  box27719_15_gram63_run0_eq

def box27719_15_gram63 : Tree 12 := .close 32 0x308787a673a673868764764286b184b164b142b1b261b42121b0b49042a7a486a2b5ba65b1658163a65386b164b142b1ba6173615361b2615261b06121606310
private theorem box27719_15_gram63_checked : box27719_15_gram63.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram63_run (by decide +kernel)

private def box27719_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram62_right.bind (run row27719Orientation.signs 22 0xb04242b140b1b261b061b241b421b49042a7a486b165a263a65386b164b142b140b1b2613261b06121606310))).map Grid.toRows)
private def box27719_15_gram64_run0 : Option (Grid 12) := box27719_15_gram64_run0Rows.map Grid.ofRows
private theorem box27719_15_gram64_run0_eq : (box27719_15_gram62_right.bind (run row27719Orientation.signs 22 0xb04242b140b1b261b061b241b421b49042a7a486b165a263a65386b164b142b140b1b2613261b06121606310)) = box27719_15_gram64_run0 := by decide +kernel

private theorem box27719_15_gram64_run : box27719_15_gram62_right.bind (run row27719Orientation.signs 22 0xb04242b140b1b261b061b241b421b49042a7a486b165a263a65386b164b142b140b1b2613261b06121606310) = box27719_15_gram64_run0 :=
  box27719_15_gram64_run0_eq

def box27719_15_gram64 : Tree 12 := .close 22 0xb04242b140b1b261b061b241b421b49042a7a486b165a263a65386b164b142b140b1b2613261b06121606310
private theorem box27719_15_gram64_checked : box27719_15_gram64.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram64_run (by decide +kernel)

def box27719_15_gram62 : Tree 12 := .split 11 0x84b1a3868163a65386b1b490a386a1638163b0616310 1 6 (110831884263165) box27719_15_gram63 box27719_15_gram64
private theorem box27719_15_gram62_checked : box27719_15_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram62_run box27719_15_gram62_left_eq box27719_15_gram62_right_eq box27719_15_gram63_checked box27719_15_gram64_checked

def box27719_15_gram58 : Tree 12 := .split 8 0x84b986b16481b490b16586b1b0616451 0 6 (175982141581469) box27719_15_gram59 box27719_15_gram62
private theorem box27719_15_gram58_checked : box27719_15_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram58_run box27719_15_gram58_left_eq box27719_15_gram58_right_eq box27719_15_gram59_checked box27719_15_gram62_checked

def box27719_15_gram50 : Tree 12 := .split 4 0x849343b1b3656310 1 6 (99937397913166) box27719_15_gram51 box27719_15_gram58
private theorem box27719_15_gram50_checked : box27719_15_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram50_run box27719_15_gram50_left_eq box27719_15_gram50_right_eq box27719_15_gram51_checked box27719_15_gram58_checked

private theorem box27719_15_gram65_run : box27719_15_gram49_right.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram49_right :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram49_right

private def box27719_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram49_right 0 0 1 6 (99937397913166) false).map Grid.toRows)
private def box27719_15_gram65_left : Option (Grid 12) := box27719_15_gram65_leftRows.map Grid.ofRows
private theorem box27719_15_gram65_left_eq : splitChild? row27719Orientation.signs box27719_15_gram49_right 0 0 1 6 (99937397913166) false = box27719_15_gram65_left := by decide +kernel

private def box27719_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram49_right 0 0 1 6 (99937397913166) true).map Grid.toRows)
private def box27719_15_gram65_right : Option (Grid 12) := box27719_15_gram65_rightRows.map Grid.ofRows
private theorem box27719_15_gram65_right_eq : splitChild? row27719Orientation.signs box27719_15_gram49_right 0 0 1 6 (99937397913166) true = box27719_15_gram65_right := by decide +kernel

private def box27719_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram65_left.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_15_gram66_run0 : Option (Grid 12) := box27719_15_gram66_run0Rows.map Grid.ofRows
private theorem box27719_15_gram66_run0_eq : (box27719_15_gram65_left.bind (run row27719Orientation.signs 1 0xb165)) = box27719_15_gram66_run0 := by decide +kernel

private theorem box27719_15_gram66_run : box27719_15_gram65_left.bind (run row27719Orientation.signs 1 0xb165) = box27719_15_gram66_run0 :=
  box27719_15_gram66_run0_eq

private def box27719_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram66_run0 0 0 0 6 (198459952293449) false).map Grid.toRows)
private def box27719_15_gram66_left : Option (Grid 12) := box27719_15_gram66_leftRows.map Grid.ofRows
private theorem box27719_15_gram66_left_eq : splitChild? row27719Orientation.signs box27719_15_gram66_run0 0 0 0 6 (198459952293449) false = box27719_15_gram66_left := by decide +kernel

private def box27719_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram66_run0 0 0 0 6 (198459952293449) true).map Grid.toRows)
private def box27719_15_gram66_right : Option (Grid 12) := box27719_15_gram66_rightRows.map Grid.ofRows
private theorem box27719_15_gram66_right_eq : splitChild? row27719Orientation.signs box27719_15_gram66_run0 0 0 0 6 (198459952293449) true = box27719_15_gram66_right := by decide +kernel

private def box27719_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram66_left.bind (run row27719Orientation.signs 15 0x816386b184b121b0321084b9816386b164b1b261b490b410b06121606310))).map Grid.toRows)
private def box27719_15_gram67_run0 : Option (Grid 12) := box27719_15_gram67_run0Rows.map Grid.ofRows
private theorem box27719_15_gram67_run0_eq : (box27719_15_gram66_left.bind (run row27719Orientation.signs 15 0x816386b184b121b0321084b9816386b164b1b261b490b410b06121606310)) = box27719_15_gram67_run0 := by decide +kernel

private theorem box27719_15_gram67_run : box27719_15_gram66_left.bind (run row27719Orientation.signs 15 0x816386b184b121b0321084b9816386b164b1b261b490b410b06121606310) = box27719_15_gram67_run0 :=
  box27719_15_gram67_run0_eq

private def box27719_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram67_run0 0 0 1 6 (89042911563167) false).map Grid.toRows)
private def box27719_15_gram67_left : Option (Grid 12) := box27719_15_gram67_leftRows.map Grid.ofRows
private theorem box27719_15_gram67_left_eq : splitChild? row27719Orientation.signs box27719_15_gram67_run0 0 0 1 6 (89042911563167) false = box27719_15_gram67_left := by decide +kernel

private def box27719_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram67_run0 0 0 1 6 (89042911563167) true).map Grid.toRows)
private def box27719_15_gram67_right : Option (Grid 12) := box27719_15_gram67_rightRows.map Grid.ofRows
private theorem box27719_15_gram67_right_eq : splitChild? row27719Orientation.signs box27719_15_gram67_run0 0 0 1 6 (89042911563167) true = box27719_15_gram67_right := by decide +kernel

private def box27719_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram67_left.bind (run row27719Orientation.signs 30 0xb394b421b3214321b490321043b942a7a486a2b586b184b164b143b142b140b16481ba615261b32121b0b490a186b165816386b1b2613261b0616310))).map Grid.toRows)
private def box27719_15_gram68_run0 : Option (Grid 12) := box27719_15_gram68_run0Rows.map Grid.ofRows
private theorem box27719_15_gram68_run0_eq : (box27719_15_gram67_left.bind (run row27719Orientation.signs 30 0xb394b421b3214321b490321043b942a7a486a2b586b184b164b143b142b140b16481ba615261b32121b0b490a186b165816386b1b2613261b0616310)) = box27719_15_gram68_run0 := by decide +kernel

private theorem box27719_15_gram68_run : box27719_15_gram67_left.bind (run row27719Orientation.signs 30 0xb394b421b3214321b490321043b942a7a486a2b586b184b164b143b142b140b16481ba615261b32121b0b490a186b165816386b1b2613261b0616310) = box27719_15_gram68_run0 :=
  box27719_15_gram68_run0_eq

def box27719_15_gram68 : Tree 12 := .close 30 0xb394b421b3214321b490321043b942a7a486a2b586b184b164b143b142b140b16481ba615261b32121b0b490a186b165816386b1b2613261b0616310
private theorem box27719_15_gram68_checked : box27719_15_gram68.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram68_run (by decide +kernel)

private def box27719_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram67_right.bind (run row27719Orientation.signs 20 0x42a7a486a2b586b184b164b142b16481ba61b261526121b0b490a186b165816386b1b261b0616310))).map Grid.toRows)
private def box27719_15_gram69_run0 : Option (Grid 12) := box27719_15_gram69_run0Rows.map Grid.ofRows
private theorem box27719_15_gram69_run0_eq : (box27719_15_gram67_right.bind (run row27719Orientation.signs 20 0x42a7a486a2b586b184b164b142b16481ba61b261526121b0b490a186b165816386b1b261b0616310)) = box27719_15_gram69_run0 := by decide +kernel

private theorem box27719_15_gram69_run : box27719_15_gram67_right.bind (run row27719Orientation.signs 20 0x42a7a486a2b586b184b164b142b16481ba61b261526121b0b490a186b165816386b1b261b0616310) = box27719_15_gram69_run0 :=
  box27719_15_gram69_run0_eq

def box27719_15_gram69 : Tree 12 := .close 20 0x42a7a486a2b586b184b164b142b16481ba61b261526121b0b490a186b165816386b1b261b0616310
private theorem box27719_15_gram69_checked : box27719_15_gram69.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram69_run (by decide +kernel)

def box27719_15_gram67 : Tree 12 := .split 15 0x816386b184b121b0321084b9816386b164b1b261b490b410b06121606310 1 6 (89042911563167) box27719_15_gram68 box27719_15_gram69
private theorem box27719_15_gram67_checked : box27719_15_gram67.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram67_run box27719_15_gram67_left_eq box27719_15_gram67_right_eq box27719_15_gram68_checked box27719_15_gram69_checked

private def box27719_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram66_right.bind (run row27719Orientation.signs 32 0x42a7a4866481a05186b184b1a186a263816386b16321321084b943b9a386a983816386b164b1b321632121b0b4903210a386b493816386b143b1b2613261b061b32121b063103210b165b261b061506121606120))).map Grid.toRows)
private def box27719_15_gram70_run0 : Option (Grid 12) := box27719_15_gram70_run0Rows.map Grid.ofRows
private theorem box27719_15_gram70_run0_eq : (box27719_15_gram66_right.bind (run row27719Orientation.signs 32 0x42a7a4866481a05186b184b1a186a263816386b16321321084b943b9a386a983816386b164b1b321632121b0b4903210a386b493816386b143b1b2613261b061b32121b063103210b165b261b061506121606120)) = box27719_15_gram70_run0 := by decide +kernel

private def box27719_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram70_run0.bind (run row27719Orientation.signs 10 0x42a7a4866481a05186b184b1a186a263816386b1))).map Grid.toRows)
private def box27719_15_gram70_run32 : Option (Grid 12) := box27719_15_gram70_run32Rows.map Grid.ofRows
private theorem box27719_15_gram70_run32_eq : (box27719_15_gram70_run0.bind (run row27719Orientation.signs 10 0x42a7a4866481a05186b184b1a186a263816386b1)) = box27719_15_gram70_run32 := by decide +kernel

private theorem box27719_15_gram70_run : box27719_15_gram66_right.bind (run row27719Orientation.signs 42 0x42a7a4866481a05186b184b1a186a263816386b16321321084b943b9a386a983816386b164b1b321632121b0b4903210a386b493816386b143b1b2613261b061b32121b063103210b165b261b061506121606120) = box27719_15_gram70_run32 :=
  run_from_eq row27719Orientation.signs 32 10 0x42a7a4866481a05186b184b1a186a263816386b16321321084b943b9a386a983816386b164b1b321632121b0b4903210a386b493816386b143b1b2613261b061b32121b063103210b165b261b061506121606120 box27719_15_gram70_run0_eq (box27719_15_gram70_run32_eq)

private def box27719_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram70_run32 0 0 1 6 (92438743117556) false).map Grid.toRows)
private def box27719_15_gram70_left : Option (Grid 12) := box27719_15_gram70_leftRows.map Grid.ofRows
private theorem box27719_15_gram70_left_eq : splitChild? row27719Orientation.signs box27719_15_gram70_run32 0 0 1 6 (92438743117556) false = box27719_15_gram70_left := by decide +kernel

private def box27719_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram70_run32 0 0 1 6 (92438743117556) true).map Grid.toRows)
private def box27719_15_gram70_right : Option (Grid 12) := box27719_15_gram70_rightRows.map Grid.ofRows
private theorem box27719_15_gram70_right_eq : splitChild? row27719Orientation.signs box27719_15_gram70_run32 0 0 1 6 (92438743117556) true = box27719_15_gram70_right := by decide +kernel

private def box27719_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram70_left.bind (run row27719Orientation.signs 19 0xb394b421b321432121b0b49042a7a486b165a26386b142b16481b2613261b061632160216310))).map Grid.toRows)
private def box27719_15_gram71_run0 : Option (Grid 12) := box27719_15_gram71_run0Rows.map Grid.ofRows
private theorem box27719_15_gram71_run0_eq : (box27719_15_gram70_left.bind (run row27719Orientation.signs 19 0xb394b421b321432121b0b49042a7a486b165a26386b142b16481b2613261b061632160216310)) = box27719_15_gram71_run0 := by decide +kernel

private theorem box27719_15_gram71_run : box27719_15_gram70_left.bind (run row27719Orientation.signs 19 0xb394b421b321432121b0b49042a7a486b165a26386b142b16481b2613261b061632160216310) = box27719_15_gram71_run0 :=
  box27719_15_gram71_run0_eq

def box27719_15_gram71 : Tree 12 := .close 19 0xb394b421b321432121b0b49042a7a486b165a26386b142b16481b2613261b061632160216310
private theorem box27719_15_gram71_checked : box27719_15_gram71.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram71_run (by decide +kernel)

private def box27719_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram70_right.bind (run row27719Orientation.signs 29 0xa274a493a953a943a47242b1b261b241b4215321432121b0b490a94042a7a486a386a2b5b165a47286b142b140b16481ba61b2615261b0616310))).map Grid.toRows)
private def box27719_15_gram72_run0 : Option (Grid 12) := box27719_15_gram72_run0Rows.map Grid.ofRows
private theorem box27719_15_gram72_run0_eq : (box27719_15_gram70_right.bind (run row27719Orientation.signs 29 0xa274a493a953a943a47242b1b261b241b4215321432121b0b490a94042a7a486a386a2b5b165a47286b142b140b16481ba61b2615261b0616310)) = box27719_15_gram72_run0 := by decide +kernel

private theorem box27719_15_gram72_run : box27719_15_gram70_right.bind (run row27719Orientation.signs 29 0xa274a493a953a943a47242b1b261b241b4215321432121b0b490a94042a7a486a386a2b5b165a47286b142b140b16481ba61b2615261b0616310) = box27719_15_gram72_run0 :=
  box27719_15_gram72_run0_eq

def box27719_15_gram72 : Tree 12 := .close 29 0xa274a493a953a943a47242b1b261b241b4215321432121b0b490a94042a7a486a386a2b5b165a47286b142b140b16481ba61b2615261b0616310
private theorem box27719_15_gram72_checked : box27719_15_gram72.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram72_run (by decide +kernel)

def box27719_15_gram70 : Tree 12 := .split 42 0x42a7a4866481a05186b184b1a186a263816386b16321321084b943b9a386a983816386b164b1b321632121b0b4903210a386b493816386b143b1b2613261b061b32121b063103210b165b261b061506121606120 1 6 (92438743117556) box27719_15_gram71 box27719_15_gram72
private theorem box27719_15_gram70_checked : box27719_15_gram70.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram70_run box27719_15_gram70_left_eq box27719_15_gram70_right_eq box27719_15_gram71_checked box27719_15_gram72_checked

def box27719_15_gram66 : Tree 12 := .split 1 0xb165 0 6 (198459952293449) box27719_15_gram67 box27719_15_gram70
private theorem box27719_15_gram66_checked : box27719_15_gram66.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram66_run box27719_15_gram66_left_eq box27719_15_gram66_right_eq box27719_15_gram67_checked box27719_15_gram70_checked

private def box27719_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram65_right.bind (run row27719Orientation.signs 5 0x84b9b490b410b061b165))).map Grid.toRows)
private def box27719_15_gram73_run0 : Option (Grid 12) := box27719_15_gram73_run0Rows.map Grid.ofRows
private theorem box27719_15_gram73_run0_eq : (box27719_15_gram65_right.bind (run row27719Orientation.signs 5 0x84b9b490b410b061b165)) = box27719_15_gram73_run0 := by decide +kernel

private theorem box27719_15_gram73_run : box27719_15_gram65_right.bind (run row27719Orientation.signs 5 0x84b9b490b410b061b165) = box27719_15_gram73_run0 :=
  box27719_15_gram73_run0_eq

private def box27719_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram73_run0 0 0 0 6 (198459952293449) false).map Grid.toRows)
private def box27719_15_gram73_left : Option (Grid 12) := box27719_15_gram73_leftRows.map Grid.ofRows
private theorem box27719_15_gram73_left_eq : splitChild? row27719Orientation.signs box27719_15_gram73_run0 0 0 0 6 (198459952293449) false = box27719_15_gram73_left := by decide +kernel

private def box27719_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram73_run0 0 0 0 6 (198459952293449) true).map Grid.toRows)
private def box27719_15_gram73_right : Option (Grid 12) := box27719_15_gram73_rightRows.map Grid.ofRows
private theorem box27719_15_gram73_right_eq : splitChild? row27719Orientation.signs box27719_15_gram73_run0 0 0 0 6 (198459952293449) true = box27719_15_gram73_right := by decide +kernel

private def box27719_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram73_left.bind (run row27719Orientation.signs 4 0x84b164b1b490b061))).map Grid.toRows)
private def box27719_15_gram74_run0 : Option (Grid 12) := box27719_15_gram74_run0Rows.map Grid.ofRows
private theorem box27719_15_gram74_run0_eq : (box27719_15_gram73_left.bind (run row27719Orientation.signs 4 0x84b164b1b490b061)) = box27719_15_gram74_run0 := by decide +kernel

private theorem box27719_15_gram74_run : box27719_15_gram73_left.bind (run row27719Orientation.signs 4 0x84b164b1b490b061) = box27719_15_gram74_run0 :=
  box27719_15_gram74_run0_eq

private def box27719_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram74_run0 0 0 1 6 (110831884263165) false).map Grid.toRows)
private def box27719_15_gram74_left : Option (Grid 12) := box27719_15_gram74_leftRows.map Grid.ofRows
private theorem box27719_15_gram74_left_eq : splitChild? row27719Orientation.signs box27719_15_gram74_run0 0 0 1 6 (110831884263165) false = box27719_15_gram74_left := by decide +kernel

private def box27719_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram74_run0 0 0 1 6 (110831884263165) true).map Grid.toRows)
private def box27719_15_gram74_right : Option (Grid 12) := box27719_15_gram74_rightRows.map Grid.ofRows
private theorem box27719_15_gram74_right_eq : splitChild? row27719Orientation.signs box27719_15_gram74_run0 0 0 1 6 (110831884263165) true = box27719_15_gram74_right := by decide +kernel

private def box27719_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram74_left.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b16481ba61b2615261b490a186b165816386b1b06121606310))).map Grid.toRows)
private def box27719_15_gram75_run0 : Option (Grid 12) := box27719_15_gram75_run0Rows.map Grid.ofRows
private theorem box27719_15_gram75_run0_eq : (box27719_15_gram74_left.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b16481ba61b2615261b490a186b165816386b1b06121606310)) = box27719_15_gram75_run0 := by decide +kernel

private theorem box27719_15_gram75_run : box27719_15_gram74_left.bind (run row27719Orientation.signs 19 0x42a7a486a2b586b184b164b142b16481ba61b2615261b490a186b165816386b1b06121606310) = box27719_15_gram75_run0 :=
  box27719_15_gram75_run0_eq

def box27719_15_gram75 : Tree 12 := .close 19 0x42a7a486a2b586b184b164b142b16481ba61b2615261b490a186b165816386b1b06121606310
private theorem box27719_15_gram75_checked : box27719_15_gram75.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram75_run (by decide +kernel)

private def box27719_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram74_right.bind (run row27719Orientation.signs 18 0x42a7a486a26386b184b164b142b16481b261b4903210a386b165816386b1b06121606310))).map Grid.toRows)
private def box27719_15_gram76_run0 : Option (Grid 12) := box27719_15_gram76_run0Rows.map Grid.ofRows
private theorem box27719_15_gram76_run0_eq : (box27719_15_gram74_right.bind (run row27719Orientation.signs 18 0x42a7a486a26386b184b164b142b16481b261b4903210a386b165816386b1b06121606310)) = box27719_15_gram76_run0 := by decide +kernel

private theorem box27719_15_gram76_run : box27719_15_gram74_right.bind (run row27719Orientation.signs 18 0x42a7a486a26386b184b164b142b16481b261b4903210a386b165816386b1b06121606310) = box27719_15_gram76_run0 :=
  box27719_15_gram76_run0_eq

def box27719_15_gram76 : Tree 12 := .close 18 0x42a7a486a26386b184b164b142b16481b261b4903210a386b165816386b1b06121606310
private theorem box27719_15_gram76_checked : box27719_15_gram76.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram76_run (by decide +kernel)

def box27719_15_gram74 : Tree 12 := .split 4 0x84b164b1b490b061 1 6 (110831884263165) box27719_15_gram75 box27719_15_gram76
private theorem box27719_15_gram74_checked : box27719_15_gram74.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram74_run box27719_15_gram74_left_eq box27719_15_gram74_right_eq box27719_15_gram75_checked box27719_15_gram76_checked

private def box27719_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram73_right.bind (run row27719Orientation.signs 3 0x816364b16310))).map Grid.toRows)
private def box27719_15_gram77_run0 : Option (Grid 12) := box27719_15_gram77_run0Rows.map Grid.ofRows
private theorem box27719_15_gram77_run0_eq : (box27719_15_gram73_right.bind (run row27719Orientation.signs 3 0x816364b16310)) = box27719_15_gram77_run0 := by decide +kernel

private theorem box27719_15_gram77_run : box27719_15_gram73_right.bind (run row27719Orientation.signs 3 0x816364b16310) = box27719_15_gram77_run0 :=
  box27719_15_gram77_run0_eq

private def box27719_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram77_run0 0 0 1 6 (110831884263165) false).map Grid.toRows)
private def box27719_15_gram77_left : Option (Grid 12) := box27719_15_gram77_leftRows.map Grid.ofRows
private theorem box27719_15_gram77_left_eq : splitChild? row27719Orientation.signs box27719_15_gram77_run0 0 0 1 6 (110831884263165) false = box27719_15_gram77_left := by decide +kernel

private def box27719_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram77_run0 0 0 1 6 (110831884263165) true).map Grid.toRows)
private def box27719_15_gram77_right : Option (Grid 12) := box27719_15_gram77_rightRows.map Grid.ofRows
private theorem box27719_15_gram77_right_eq : splitChild? row27719Orientation.signs box27719_15_gram77_run0 0 0 1 6 (110831884263165) true = box27719_15_gram77_right := by decide +kernel

private def box27719_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram77_left.bind (run row27719Orientation.signs 27 0xb42121b0b490b24042a7a486a2b586b184b164b142b140b16481ba61b261526121b0b490a186b165816386b164b1b261b06121606310))).map Grid.toRows)
private def box27719_15_gram78_run0 : Option (Grid 12) := box27719_15_gram78_run0Rows.map Grid.ofRows
private theorem box27719_15_gram78_run0_eq : (box27719_15_gram77_left.bind (run row27719Orientation.signs 27 0xb42121b0b490b24042a7a486a2b586b184b164b142b140b16481ba61b261526121b0b490a186b165816386b164b1b261b06121606310)) = box27719_15_gram78_run0 := by decide +kernel

private theorem box27719_15_gram78_run : box27719_15_gram77_left.bind (run row27719Orientation.signs 27 0xb42121b0b490b24042a7a486a2b586b184b164b142b140b16481ba61b261526121b0b490a186b165816386b164b1b261b06121606310) = box27719_15_gram78_run0 :=
  box27719_15_gram78_run0_eq

def box27719_15_gram78 : Tree 12 := .close 27 0xb42121b0b490b24042a7a486a2b586b184b164b142b140b16481ba61b261526121b0b490a186b165816386b164b1b261b06121606310
private theorem box27719_15_gram78_checked : box27719_15_gram78.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram78_run (by decide +kernel)

private def box27719_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram77_right.bind (run row27719Orientation.signs 24 0xb42042a7a486a263a65386b184b164b140b16481b261b061b49053103210a386b165816386b13261b061506121606310))).map Grid.toRows)
private def box27719_15_gram79_run0 : Option (Grid 12) := box27719_15_gram79_run0Rows.map Grid.ofRows
private theorem box27719_15_gram79_run0_eq : (box27719_15_gram77_right.bind (run row27719Orientation.signs 24 0xb42042a7a486a263a65386b184b164b140b16481b261b061b49053103210a386b165816386b13261b061506121606310)) = box27719_15_gram79_run0 := by decide +kernel

private theorem box27719_15_gram79_run : box27719_15_gram77_right.bind (run row27719Orientation.signs 24 0xb42042a7a486a263a65386b184b164b140b16481b261b061b49053103210a386b165816386b13261b061506121606310) = box27719_15_gram79_run0 :=
  box27719_15_gram79_run0_eq

def box27719_15_gram79 : Tree 12 := .close 24 0xb42042a7a486a263a65386b184b164b140b16481b261b061b49053103210a386b165816386b13261b061506121606310
private theorem box27719_15_gram79_checked : box27719_15_gram79.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram79_run (by decide +kernel)

def box27719_15_gram77 : Tree 12 := .split 3 0x816364b16310 1 6 (110831884263165) box27719_15_gram78 box27719_15_gram79
private theorem box27719_15_gram77_checked : box27719_15_gram77.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram77_run box27719_15_gram77_left_eq box27719_15_gram77_right_eq box27719_15_gram78_checked box27719_15_gram79_checked

def box27719_15_gram73 : Tree 12 := .split 5 0x84b9b490b410b061b165 0 6 (198459952293449) box27719_15_gram74 box27719_15_gram77
private theorem box27719_15_gram73_checked : box27719_15_gram73.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram73_run box27719_15_gram73_left_eq box27719_15_gram73_right_eq box27719_15_gram74_checked box27719_15_gram77_checked

def box27719_15_gram65 : Tree 12 := .split 0 0x0 1 6 (99937397913166) box27719_15_gram66 box27719_15_gram73
private theorem box27719_15_gram65_checked : box27719_15_gram65.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram65_run box27719_15_gram65_left_eq box27719_15_gram65_right_eq box27719_15_gram66_checked box27719_15_gram73_checked

def box27719_15_gram49 : Tree 12 := .split 5 0x84b154b1b165b0655061 0 6 (187221046937459) box27719_15_gram50 box27719_15_gram65
theorem box27719_15_gram49_checked : box27719_15_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram49_run box27719_15_gram49_left_eq box27719_15_gram49_right_eq box27719_15_gram50_checked box27719_15_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
