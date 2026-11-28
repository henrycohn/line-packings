module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram49_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_12_gram50_run0 : Option (Grid 12) := box30328_12_gram50_run0Rows.map Grid.ofRows
private theorem box30328_12_gram50_run0_eq : (box30328_12_gram49_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_12_gram50_run0 := by decide +kernel

private theorem box30328_12_gram50_run : box30328_12_gram49_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_12_gram50_run0 :=
  box30328_12_gram50_run0_eq

private def box30328_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram50_run0 0 0 0 5 (66595385197877) false).map Grid.toRows)
private def box30328_12_gram50_left : Option (Grid 12) := box30328_12_gram50_leftRows.map Grid.ofRows
private theorem box30328_12_gram50_left_eq : splitChild? row30328Orientation.signs box30328_12_gram50_run0 0 0 0 5 (66595385197877) false = box30328_12_gram50_left := by decide +kernel

private def box30328_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram50_run0 0 0 0 5 (66595385197877) true).map Grid.toRows)
private def box30328_12_gram50_right : Option (Grid 12) := box30328_12_gram50_rightRows.map Grid.ofRows
private theorem box30328_12_gram50_right_eq : splitChild? row30328Orientation.signs box30328_12_gram50_run0 0 0 0 5 (66595385197877) true = box30328_12_gram50_right := by decide +kernel

private def box30328_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram50_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_12_gram51_run0 : Option (Grid 12) := box30328_12_gram51_run0Rows.map Grid.ofRows
private theorem box30328_12_gram51_run0_eq : (box30328_12_gram50_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_12_gram51_run0 := by decide +kernel

private theorem box30328_12_gram51_run : box30328_12_gram50_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_12_gram51_run0 :=
  box30328_12_gram51_run0_eq

private def box30328_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram51_run0 0 0 0 7 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram51_left : Option (Grid 12) := box30328_12_gram51_leftRows.map Grid.ofRows
private theorem box30328_12_gram51_left_eq : splitChild? row30328Orientation.signs box30328_12_gram51_run0 0 0 0 7 (159657939421676) false = box30328_12_gram51_left := by decide +kernel

private def box30328_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram51_run0 0 0 0 7 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram51_right : Option (Grid 12) := box30328_12_gram51_rightRows.map Grid.ofRows
private theorem box30328_12_gram51_right_eq : splitChild? row30328Orientation.signs box30328_12_gram51_run0 0 0 0 7 (159657939421676) true = box30328_12_gram51_right := by decide +kernel

private def box30328_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram51_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150a05250212150))).map Grid.toRows)
private def box30328_12_gram52_run0 : Option (Grid 12) := box30328_12_gram52_run0Rows.map Grid.ofRows
private theorem box30328_12_gram52_run0_eq : (box30328_12_gram51_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150a05250212150)) = box30328_12_gram52_run0 := by decide +kernel

private theorem box30328_12_gram52_run : box30328_12_gram51_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150a05250212150) = box30328_12_gram52_run0 :=
  box30328_12_gram52_run0_eq

private def box30328_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram52_run0 0 0 5 7 (-162099482761146) false).map Grid.toRows)
private def box30328_12_gram52_left : Option (Grid 12) := box30328_12_gram52_leftRows.map Grid.ofRows
private theorem box30328_12_gram52_left_eq : splitChild? row30328Orientation.signs box30328_12_gram52_run0 0 0 5 7 (-162099482761146) false = box30328_12_gram52_left := by decide +kernel

private def box30328_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram52_run0 0 0 5 7 (-162099482761146) true).map Grid.toRows)
private def box30328_12_gram52_right : Option (Grid 12) := box30328_12_gram52_rightRows.map Grid.ofRows
private theorem box30328_12_gram52_right_eq : splitChild? row30328Orientation.signs box30328_12_gram52_run0 0 0 5 7 (-162099482761146) true = box30328_12_gram52_right := by decide +kernel

private def box30328_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram52_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_12_gram53_run0 : Option (Grid 12) := box30328_12_gram53_run0Rows.map Grid.ofRows
private theorem box30328_12_gram53_run0_eq : (box30328_12_gram52_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_12_gram53_run0 := by decide +kernel

private theorem box30328_12_gram53_run : box30328_12_gram52_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_12_gram53_run0 :=
  box30328_12_gram53_run0_eq

private def box30328_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram53_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram53_left : Option (Grid 12) := box30328_12_gram53_leftRows.map Grid.ofRows
private theorem box30328_12_gram53_left_eq : splitChild? row30328Orientation.signs box30328_12_gram53_run0 0 0 0 7 (136392300865726) false = box30328_12_gram53_left := by decide +kernel

private def box30328_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram53_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram53_right : Option (Grid 12) := box30328_12_gram53_rightRows.map Grid.ofRows
private theorem box30328_12_gram53_right_eq : splitChild? row30328Orientation.signs box30328_12_gram53_run0 0 0 0 7 (136392300865726) true = box30328_12_gram53_right := by decide +kernel

private def box30328_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram53_left.bind (run row30328Orientation.signs 20 0x315053203120321053b731b771a5a132b3a0b073a37272a032a071203120b3a7a372a07232707250))).map Grid.toRows)
private def box30328_12_gram54_run0 : Option (Grid 12) := box30328_12_gram54_run0Rows.map Grid.ofRows
private theorem box30328_12_gram54_run0_eq : (box30328_12_gram53_left.bind (run row30328Orientation.signs 20 0x315053203120321053b731b771a5a132b3a0b073a37272a032a071203120b3a7a372a07232707250)) = box30328_12_gram54_run0 := by decide +kernel

private theorem box30328_12_gram54_run : box30328_12_gram53_left.bind (run row30328Orientation.signs 20 0x315053203120321053b731b771a5a132b3a0b073a37272a032a071203120b3a7a372a07232707250) = box30328_12_gram54_run0 :=
  box30328_12_gram54_run0_eq

def box30328_12_gram54 : Tree 12 := .close 20 0x315053203120321053b731b771a5a132b3a0b073a37272a032a071203120b3a7a372a07232707250
private theorem box30328_12_gram54_checked : box30328_12_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram54_run (by decide +kernel)

private def box30328_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram53_right.bind (run row30328Orientation.signs 18 0x315053203120321053b731b771a5b3a0a12071203120b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_12_gram55_run0 : Option (Grid 12) := box30328_12_gram55_run0Rows.map Grid.ofRows
private theorem box30328_12_gram55_run0_eq : (box30328_12_gram53_right.bind (run row30328Orientation.signs 18 0x315053203120321053b731b771a5b3a0a12071203120b073b3a2a372a072327072507230)) = box30328_12_gram55_run0 := by decide +kernel

private theorem box30328_12_gram55_run : box30328_12_gram53_right.bind (run row30328Orientation.signs 18 0x315053203120321053b731b771a5b3a0a12071203120b073b3a2a372a072327072507230) = box30328_12_gram55_run0 :=
  box30328_12_gram55_run0_eq

def box30328_12_gram55 : Tree 12 := .close 18 0x315053203120321053b731b771a5b3a0a12071203120b073b3a2a372a072327072507230
private theorem box30328_12_gram55_checked : box30328_12_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram55_run (by decide +kernel)

def box30328_12_gram53 : Tree 12 := .split 1 0xba75 0 7 (136392300865726) box30328_12_gram54 box30328_12_gram55
private theorem box30328_12_gram53_checked : box30328_12_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram53_run box30328_12_gram53_left_eq box30328_12_gram53_right_eq box30328_12_gram54_checked box30328_12_gram55_checked

private theorem box30328_12_gram56_run : box30328_12_gram52_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram52_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram52_right

private def box30328_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram52_right 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram56_left : Option (Grid 12) := box30328_12_gram56_leftRows.map Grid.ofRows
private theorem box30328_12_gram56_left_eq : splitChild? row30328Orientation.signs box30328_12_gram52_right 0 0 0 7 (136392300865726) false = box30328_12_gram56_left := by decide +kernel

private def box30328_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram52_right 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram56_right : Option (Grid 12) := box30328_12_gram56_rightRows.map Grid.ofRows
private theorem box30328_12_gram56_right_eq : splitChild? row30328Orientation.signs box30328_12_gram52_right 0 0 0 7 (136392300865726) true = box30328_12_gram56_right := by decide +kernel

private def box30328_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram56_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_12_gram57_run0 : Option (Grid 12) := box30328_12_gram57_run0Rows.map Grid.ofRows
private theorem box30328_12_gram57_run0_eq : (box30328_12_gram56_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_12_gram57_run0 := by decide +kernel

private theorem box30328_12_gram57_run : box30328_12_gram56_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_12_gram57_run0 :=
  box30328_12_gram57_run0_eq

def box30328_12_gram57 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_12_gram57_checked : box30328_12_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram57_run (by decide +kernel)

private def box30328_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram56_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_12_gram58_run0 : Option (Grid 12) := box30328_12_gram58_run0Rows.map Grid.ofRows
private theorem box30328_12_gram58_run0_eq : (box30328_12_gram56_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230)) = box30328_12_gram58_run0 := by decide +kernel

private theorem box30328_12_gram58_run : box30328_12_gram56_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230) = box30328_12_gram58_run0 :=
  box30328_12_gram58_run0_eq

def box30328_12_gram58 : Tree 12 := .close 9 0x73507530532053a732a7a372327072507230
private theorem box30328_12_gram58_checked : box30328_12_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram58_run (by decide +kernel)

def box30328_12_gram56 : Tree 12 := .split 0 0x0 0 7 (136392300865726) box30328_12_gram57 box30328_12_gram58
private theorem box30328_12_gram56_checked : box30328_12_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram56_run box30328_12_gram56_left_eq box30328_12_gram56_right_eq box30328_12_gram57_checked box30328_12_gram58_checked

def box30328_12_gram52 : Tree 12 := .split 9 0x502121505021215050212150a05250212150 5 7 (-162099482761146) box30328_12_gram53 box30328_12_gram56
private theorem box30328_12_gram52_checked : box30328_12_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram52_run box30328_12_gram52_left_eq box30328_12_gram52_right_eq box30328_12_gram53_checked box30328_12_gram56_checked

private def box30328_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram51_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230))).map Grid.toRows)
private def box30328_12_gram59_run0 : Option (Grid 12) := box30328_12_gram59_run0Rows.map Grid.ofRows
private theorem box30328_12_gram59_run0_eq : (box30328_12_gram51_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230)) = box30328_12_gram59_run0 := by decide +kernel

private theorem box30328_12_gram59_run : box30328_12_gram51_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230) = box30328_12_gram59_run0 :=
  box30328_12_gram59_run0_eq

def box30328_12_gram59 : Tree 12 := .close 9 0xa2733270723032a7a372327072a6a6727230
private theorem box30328_12_gram59_checked : box30328_12_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram59_run (by decide +kernel)

def box30328_12_gram51 : Tree 12 := .split 1 0xb051 0 7 (159657939421676) box30328_12_gram52 box30328_12_gram59
private theorem box30328_12_gram51_checked : box30328_12_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram51_run box30328_12_gram51_left_eq box30328_12_gram51_right_eq box30328_12_gram52_checked box30328_12_gram59_checked

private theorem box30328_12_gram60_run : box30328_12_gram50_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram50_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram50_right

private def box30328_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram50_right 0 0 0 7 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram60_left : Option (Grid 12) := box30328_12_gram60_leftRows.map Grid.ofRows
private theorem box30328_12_gram60_left_eq : splitChild? row30328Orientation.signs box30328_12_gram50_right 0 0 0 7 (159657939421676) false = box30328_12_gram60_left := by decide +kernel

private def box30328_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram50_right 0 0 0 7 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram60_right : Option (Grid 12) := box30328_12_gram60_rightRows.map Grid.ofRows
private theorem box30328_12_gram60_right_eq : splitChild? row30328Orientation.signs box30328_12_gram50_right 0 0 0 7 (159657939421676) true = box30328_12_gram60_right := by decide +kernel

private def box30328_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram60_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_12_gram61_run0 : Option (Grid 12) := box30328_12_gram61_run0Rows.map Grid.ofRows
private theorem box30328_12_gram61_run0_eq : (box30328_12_gram60_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_12_gram61_run0 := by decide +kernel

private theorem box30328_12_gram61_run : box30328_12_gram60_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_12_gram61_run0 :=
  box30328_12_gram61_run0_eq

private def box30328_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram61_run0 0 0 5 7 (-162099482761146) false).map Grid.toRows)
private def box30328_12_gram61_left : Option (Grid 12) := box30328_12_gram61_leftRows.map Grid.ofRows
private theorem box30328_12_gram61_left_eq : splitChild? row30328Orientation.signs box30328_12_gram61_run0 0 0 5 7 (-162099482761146) false = box30328_12_gram61_left := by decide +kernel

private def box30328_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram61_run0 0 0 5 7 (-162099482761146) true).map Grid.toRows)
private def box30328_12_gram61_right : Option (Grid 12) := box30328_12_gram61_rightRows.map Grid.ofRows
private theorem box30328_12_gram61_right_eq : splitChild? row30328Orientation.signs box30328_12_gram61_run0 0 0 5 7 (-162099482761146) true = box30328_12_gram61_right := by decide +kernel

private def box30328_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram61_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_12_gram62_run0 : Option (Grid 12) := box30328_12_gram62_run0Rows.map Grid.ofRows
private theorem box30328_12_gram62_run0_eq : (box30328_12_gram61_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_12_gram62_run0 := by decide +kernel

private theorem box30328_12_gram62_run : box30328_12_gram61_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_12_gram62_run0 :=
  box30328_12_gram62_run0_eq

private def box30328_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram62_run0 0 0 0 5 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram62_left : Option (Grid 12) := box30328_12_gram62_leftRows.map Grid.ofRows
private theorem box30328_12_gram62_left_eq : splitChild? row30328Orientation.signs box30328_12_gram62_run0 0 0 0 5 (89861023753827) false = box30328_12_gram62_left := by decide +kernel

private def box30328_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram62_run0 0 0 0 5 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram62_right : Option (Grid 12) := box30328_12_gram62_rightRows.map Grid.ofRows
private theorem box30328_12_gram62_right_eq : splitChild? row30328Orientation.signs box30328_12_gram62_run0 0 0 0 5 (89861023753827) true = box30328_12_gram62_right := by decide +kernel

private def box30328_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram62_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_12_gram63_run0 : Option (Grid 12) := box30328_12_gram63_run0Rows.map Grid.ofRows
private theorem box30328_12_gram63_run0_eq : (box30328_12_gram62_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_12_gram63_run0 := by decide +kernel

private theorem box30328_12_gram63_run : box30328_12_gram62_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_12_gram63_run0 :=
  box30328_12_gram63_run0_eq

private def box30328_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram63_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram63_left : Option (Grid 12) := box30328_12_gram63_leftRows.map Grid.ofRows
private theorem box30328_12_gram63_left_eq : splitChild? row30328Orientation.signs box30328_12_gram63_run0 0 0 0 7 (136392300865726) false = box30328_12_gram63_left := by decide +kernel

private def box30328_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram63_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram63_right : Option (Grid 12) := box30328_12_gram63_rightRows.map Grid.ofRows
private theorem box30328_12_gram63_right_eq : splitChild? row30328Orientation.signs box30328_12_gram63_run0 0 0 0 7 (136392300865726) true = box30328_12_gram63_right := by decide +kernel

private theorem box30328_12_gram64_run : box30328_12_gram63_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram63_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram63_left

private def box30328_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram63_left 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram64_left : Option (Grid 12) := box30328_12_gram64_leftRows.map Grid.ofRows
private theorem box30328_12_gram64_left_eq : splitChild? row30328Orientation.signs box30328_12_gram63_left 0 0 5 7 (-184144349647361) false = box30328_12_gram64_left := by decide +kernel

private def box30328_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram63_left 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram64_right : Option (Grid 12) := box30328_12_gram64_rightRows.map Grid.ofRows
private theorem box30328_12_gram64_right_eq : splitChild? row30328Orientation.signs box30328_12_gram63_left 0 0 5 7 (-184144349647361) true = box30328_12_gram64_right := by decide +kernel

private def box30328_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram64_left.bind (run row30328Orientation.signs 32 0x503153203120327672b5638565838653637265b031505320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b05232707120312072b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram65_run0 : Option (Grid 12) := box30328_12_gram65_run0Rows.map Grid.ofRows
private theorem box30328_12_gram65_run0_eq : (box30328_12_gram64_left.bind (run row30328Orientation.signs 32 0x503153203120327672b5638565838653637265b031505320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b05232707120312072b5b2a5ba75)) = box30328_12_gram65_run0 := by decide +kernel

private def box30328_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram65_run0.bind (run row30328Orientation.signs 6 0x503153203120327672b56385))).map Grid.toRows)
private def box30328_12_gram65_run32 : Option (Grid 12) := box30328_12_gram65_run32Rows.map Grid.ofRows
private theorem box30328_12_gram65_run32_eq : (box30328_12_gram65_run0.bind (run row30328Orientation.signs 6 0x503153203120327672b56385)) = box30328_12_gram65_run32 := by decide +kernel

private theorem box30328_12_gram65_run : box30328_12_gram64_left.bind (run row30328Orientation.signs 38 0x503153203120327672b5638565838653637265b031505320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b05232707120312072b5b2a5ba75) = box30328_12_gram65_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x503153203120327672b5638565838653637265b031505320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b05232707120312072b5b2a5ba75 box30328_12_gram65_run0_eq (box30328_12_gram65_run32_eq)

def box30328_12_gram65 : Tree 12 := .close 38 0x503153203120327672b5638565838653637265b031505320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b05232707120312072b5b2a5ba75
private theorem box30328_12_gram65_checked : box30328_12_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram65_run (by decide +kernel)

private def box30328_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram64_right.bind (run row30328Orientation.signs 13 0xb073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram66_run0 : Option (Grid 12) := box30328_12_gram66_run0Rows.map Grid.ofRows
private theorem box30328_12_gram66_run0_eq : (box30328_12_gram64_right.bind (run row30328Orientation.signs 13 0xb073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75)) = box30328_12_gram66_run0 := by decide +kernel

private theorem box30328_12_gram66_run : box30328_12_gram64_right.bind (run row30328Orientation.signs 13 0xb073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75) = box30328_12_gram66_run0 :=
  box30328_12_gram66_run0_eq

private def box30328_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram66_run0 0 0 0 5 (78228204475852) false).map Grid.toRows)
private def box30328_12_gram66_left : Option (Grid 12) := box30328_12_gram66_leftRows.map Grid.ofRows
private theorem box30328_12_gram66_left_eq : splitChild? row30328Orientation.signs box30328_12_gram66_run0 0 0 0 5 (78228204475852) false = box30328_12_gram66_left := by decide +kernel

private def box30328_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram66_run0 0 0 0 5 (78228204475852) true).map Grid.toRows)
private def box30328_12_gram66_right : Option (Grid 12) := box30328_12_gram66_rightRows.map Grid.ofRows
private theorem box30328_12_gram66_right_eq : splitChild? row30328Orientation.signs box30328_12_gram66_run0 0 0 0 5 (78228204475852) true = box30328_12_gram66_right := by decide +kernel

private def box30328_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram66_left.bind (run row30328Orientation.signs 32 0x5320321053b731b7b3a571a5a372a13272a0325053203120321053b731b7a0b5b073b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150))).map Grid.toRows)
private def box30328_12_gram67_run0 : Option (Grid 12) := box30328_12_gram67_run0Rows.map Grid.ofRows
private theorem box30328_12_gram67_run0_eq : (box30328_12_gram66_left.bind (run row30328Orientation.signs 32 0x5320321053b731b7b3a571a5a372a13272a0325053203120321053b731b7a0b5b073b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150)) = box30328_12_gram67_run0 := by decide +kernel

private def box30328_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram67_run0.bind (run row30328Orientation.signs 1 0x5320))).map Grid.toRows)
private def box30328_12_gram67_run32 : Option (Grid 12) := box30328_12_gram67_run32Rows.map Grid.ofRows
private theorem box30328_12_gram67_run32_eq : (box30328_12_gram67_run0.bind (run row30328Orientation.signs 1 0x5320)) = box30328_12_gram67_run32 := by decide +kernel

private theorem box30328_12_gram67_run : box30328_12_gram66_left.bind (run row30328Orientation.signs 33 0x5320321053b731b7b3a571a5a372a13272a0325053203120321053b731b7a0b5b073b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150) = box30328_12_gram67_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x5320321053b731b7b3a571a5a372a13272a0325053203120321053b731b7a0b5b073b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150 box30328_12_gram67_run0_eq (box30328_12_gram67_run32_eq)

def box30328_12_gram67 : Tree 12 := .close 33 0x5320321053b731b7b3a571a5a372a13272a0325053203120321053b731b7a0b5b073b3a2a3723250b21053b7b073b3a0532071203120a372a072b052327072502150
private theorem box30328_12_gram67_checked : box30328_12_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram67_run (by decide +kernel)

private def box30328_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram66_right.bind (run row30328Orientation.signs 30 0x503131503120321053b7b352315232505320321053b731b7b3a0b073a372a072b052b3a032707120b21072b5b073b052b3a03120b210b052a0512150))).map Grid.toRows)
private def box30328_12_gram68_run0 : Option (Grid 12) := box30328_12_gram68_run0Rows.map Grid.ofRows
private theorem box30328_12_gram68_run0_eq : (box30328_12_gram66_right.bind (run row30328Orientation.signs 30 0x503131503120321053b7b352315232505320321053b731b7b3a0b073a372a072b052b3a032707120b21072b5b073b052b3a03120b210b052a0512150)) = box30328_12_gram68_run0 := by decide +kernel

private theorem box30328_12_gram68_run : box30328_12_gram66_right.bind (run row30328Orientation.signs 30 0x503131503120321053b7b352315232505320321053b731b7b3a0b073a372a072b052b3a032707120b21072b5b073b052b3a03120b210b052a0512150) = box30328_12_gram68_run0 :=
  box30328_12_gram68_run0_eq

def box30328_12_gram68 : Tree 12 := .close 30 0x503131503120321053b7b352315232505320321053b731b7b3a0b073a372a072b052b3a032707120b21072b5b073b052b3a03120b210b052a0512150
private theorem box30328_12_gram68_checked : box30328_12_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram68_run (by decide +kernel)

def box30328_12_gram66 : Tree 12 := .split 13 0xb073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75 0 5 (78228204475852) box30328_12_gram67 box30328_12_gram68
private theorem box30328_12_gram66_checked : box30328_12_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram66_run box30328_12_gram66_left_eq box30328_12_gram66_right_eq box30328_12_gram67_checked box30328_12_gram68_checked

def box30328_12_gram64 : Tree 12 := .split 0 0x0 5 7 (-184144349647361) box30328_12_gram65 box30328_12_gram66
private theorem box30328_12_gram64_checked : box30328_12_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram64_run box30328_12_gram64_left_eq box30328_12_gram64_right_eq box30328_12_gram65_checked box30328_12_gram66_checked

private def box30328_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram63_right.bind (run row30328Orientation.signs 32 0x7063637260727260763063b886536372607265b0b3a0327053b772b5b0736073b052b3a05320b21063b8b073a372a072b052b3a072a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230))).map Grid.toRows)
private def box30328_12_gram69_run0 : Option (Grid 12) := box30328_12_gram69_run0Rows.map Grid.ofRows
private theorem box30328_12_gram69_run0_eq : (box30328_12_gram63_right.bind (run row30328Orientation.signs 32 0x7063637260727260763063b886536372607265b0b3a0327053b772b5b0736073b052b3a05320b21063b8b073a372a072b052b3a072a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230)) = box30328_12_gram69_run0 := by decide +kernel

private def box30328_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram69_run0.bind (run row30328Orientation.signs 15 0x7063637260727260763063b886536372607265b0b3a0327053b772b5b073))).map Grid.toRows)
private def box30328_12_gram69_run32 : Option (Grid 12) := box30328_12_gram69_run32Rows.map Grid.ofRows
private theorem box30328_12_gram69_run32_eq : (box30328_12_gram69_run0.bind (run row30328Orientation.signs 15 0x7063637260727260763063b886536372607265b0b3a0327053b772b5b073)) = box30328_12_gram69_run32 := by decide +kernel

private theorem box30328_12_gram69_run : box30328_12_gram63_right.bind (run row30328Orientation.signs 47 0x7063637260727260763063b886536372607265b0b3a0327053b772b5b0736073b052b3a05320b21063b8b073a372a072b052b3a072a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230) = box30328_12_gram69_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x7063637260727260763063b886536372607265b0b3a0327053b772b5b0736073b052b3a05320b21063b8b073a372a072b052b3a072a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230 box30328_12_gram69_run0_eq (box30328_12_gram69_run32_eq)

def box30328_12_gram69 : Tree 12 := .close 47 0x7063637260727260763063b886536372607265b0b3a0327053b772b5b0736073b052b3a05320b21063b8b073a372a072b052b3a072a08650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230
private theorem box30328_12_gram69_checked : box30328_12_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram69_run (by decide +kernel)

def box30328_12_gram63 : Tree 12 := .split 2 0xb0522150 0 7 (136392300865726) box30328_12_gram64 box30328_12_gram69
private theorem box30328_12_gram63_checked : box30328_12_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram63_run box30328_12_gram63_left_eq box30328_12_gram63_right_eq box30328_12_gram64_checked box30328_12_gram69_checked

private def box30328_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram62_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_12_gram70_run0 : Option (Grid 12) := box30328_12_gram70_run0Rows.map Grid.ofRows
private theorem box30328_12_gram70_run0_eq : (box30328_12_gram62_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_12_gram70_run0 := by decide +kernel

private theorem box30328_12_gram70_run : box30328_12_gram62_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_12_gram70_run0 :=
  box30328_12_gram70_run0_eq

private def box30328_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram70_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram70_left : Option (Grid 12) := box30328_12_gram70_leftRows.map Grid.ofRows
private theorem box30328_12_gram70_left_eq : splitChild? row30328Orientation.signs box30328_12_gram70_run0 0 0 0 7 (136392300865726) false = box30328_12_gram70_left := by decide +kernel

private def box30328_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram70_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram70_right : Option (Grid 12) := box30328_12_gram70_rightRows.map Grid.ofRows
private theorem box30328_12_gram70_right_eq : splitChild? row30328Orientation.signs box30328_12_gram70_run0 0 0 0 7 (136392300865726) true = box30328_12_gram70_right := by decide +kernel

private def box30328_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram70_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_12_gram71_run0 : Option (Grid 12) := box30328_12_gram71_run0Rows.map Grid.ofRows
private theorem box30328_12_gram71_run0_eq : (box30328_12_gram70_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_12_gram71_run0 := by decide +kernel

private theorem box30328_12_gram71_run : box30328_12_gram70_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_12_gram71_run0 :=
  box30328_12_gram71_run0_eq

private def box30328_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram71_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram71_left : Option (Grid 12) := box30328_12_gram71_leftRows.map Grid.ofRows
private theorem box30328_12_gram71_left_eq : splitChild? row30328Orientation.signs box30328_12_gram71_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram71_left := by decide +kernel

private def box30328_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram71_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram71_right : Option (Grid 12) := box30328_12_gram71_rightRows.map Grid.ofRows
private theorem box30328_12_gram71_right_eq : splitChild? row30328Orientation.signs box30328_12_gram71_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram71_right := by decide +kernel

private def box30328_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram71_left.bind (run row30328Orientation.signs 32 0x76306320327660737632321063b872b531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram72_run0 : Option (Grid 12) := box30328_12_gram72_run0Rows.map Grid.ofRows
private theorem box30328_12_gram72_run0_eq : (box30328_12_gram71_left.bind (run row30328Orientation.signs 32 0x76306320327660737632321063b872b531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052327072b5b2a5ba75)) = box30328_12_gram72_run0 := by decide +kernel

private def box30328_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram72_run0.bind (run row30328Orientation.signs 7 0x76306320327660737632321063b8))).map Grid.toRows)
private def box30328_12_gram72_run32 : Option (Grid 12) := box30328_12_gram72_run32Rows.map Grid.ofRows
private theorem box30328_12_gram72_run32_eq : (box30328_12_gram72_run0.bind (run row30328Orientation.signs 7 0x76306320327660737632321063b8)) = box30328_12_gram72_run32 := by decide +kernel

private theorem box30328_12_gram72_run : box30328_12_gram71_left.bind (run row30328Orientation.signs 39 0x76306320327660737632321063b872b531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052327072b5b2a5ba75) = box30328_12_gram72_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x76306320327660737632321063b872b531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052327072b5b2a5ba75 box30328_12_gram72_run0_eq (box30328_12_gram72_run32_eq)

def box30328_12_gram72 : Tree 12 := .close 39 0x76306320327660737632321063b872b531a58653a372637265b0a1b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052327072b5b2a5ba75
private theorem box30328_12_gram72_checked : box30328_12_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram72_run (by decide +kernel)

private def box30328_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram71_right.bind (run row30328Orientation.signs 32 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b210321053b731b772b571a5b0736572a372a0726072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram73_run0 : Option (Grid 12) := box30328_12_gram73_run0Rows.map Grid.ofRows
private theorem box30328_12_gram73_run0_eq : (box30328_12_gram71_right.bind (run row30328Orientation.signs 32 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b210321053b731b772b571a5b0736572a372a0726072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_12_gram73_run0 := by decide +kernel

private def box30328_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram73_run0.bind (run row30328Orientation.signs 32 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b210321053b731b772b571a5b0736572a372a0726072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270))).map Grid.toRows)
private def box30328_12_gram73_run32 : Option (Grid 12) := box30328_12_gram73_run32Rows.map Grid.ofRows
private theorem box30328_12_gram73_run32_eq : (box30328_12_gram73_run0.bind (run row30328Orientation.signs 32 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b210321053b731b772b571a5b0736572a372a0726072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270)) = box30328_12_gram73_run32 := by decide +kernel

private def box30328_12_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram73_run32.bind (run row30328Orientation.signs 27 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b2103210))).map Grid.toRows)
private def box30328_12_gram73_run64 : Option (Grid 12) := box30328_12_gram73_run64Rows.map Grid.ofRows
private theorem box30328_12_gram73_run64_eq : (box30328_12_gram73_run32.bind (run row30328Orientation.signs 27 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b2103210)) = box30328_12_gram73_run64 := by decide +kernel

private theorem box30328_12_gram73_run : box30328_12_gram71_right.bind (run row30328Orientation.signs 91 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b210321053b731b772b571a5b0736572a372a0726072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75) = box30328_12_gram73_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b210321053b731b772b571a5b0736572a372a0726072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 box30328_12_gram73_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b210321053b731b772b571a5b0736572a372a0726072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270 box30328_12_gram73_run32_eq (box30328_12_gram73_run64_eq))

def box30328_12_gram73 : Tree 12 := .close 91 0x8563635265325320321063b853b765836372865031505320b310321063b853b772b531a58053a3726072a1b0b3a086505320b210321053b731b772b571a5b0736572a372a0726072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75
private theorem box30328_12_gram73_checked : box30328_12_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram73_run (by decide +kernel)

def box30328_12_gram71 : Tree 12 := .split 1 0x7120 5 7 (-184144349647361) box30328_12_gram72 box30328_12_gram73
private theorem box30328_12_gram71_checked : box30328_12_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram71_run box30328_12_gram71_left_eq box30328_12_gram71_right_eq box30328_12_gram72_checked box30328_12_gram73_checked

private def box30328_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram70_right.bind (run row30328Orientation.signs 32 0x63203276638560738672657263725372327072608250873082307620652063b853b782b680b6b07360736052b3a08650b21063b880b6b07360736572a372a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_12_gram74_run0 : Option (Grid 12) := box30328_12_gram74_run0Rows.map Grid.ofRows
private theorem box30328_12_gram74_run0_eq : (box30328_12_gram70_right.bind (run row30328Orientation.signs 32 0x63203276638560738672657263725372327072608250873082307620652063b853b782b680b6b07360736052b3a08650b21063b880b6b07360736572a372a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230)) = box30328_12_gram74_run0 := by decide +kernel

private def box30328_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram74_run0.bind (run row30328Orientation.signs 27 0x63203276638560738672657263725372327072608250873082307620652063b853b782b680b6b07360736052b3a08650b21063b880b6))).map Grid.toRows)
private def box30328_12_gram74_run32 : Option (Grid 12) := box30328_12_gram74_run32Rows.map Grid.ofRows
private theorem box30328_12_gram74_run32_eq : (box30328_12_gram74_run0.bind (run row30328Orientation.signs 27 0x63203276638560738672657263725372327072608250873082307620652063b853b782b680b6b07360736052b3a08650b21063b880b6)) = box30328_12_gram74_run32 := by decide +kernel

private theorem box30328_12_gram74_run : box30328_12_gram70_right.bind (run row30328Orientation.signs 59 0x63203276638560738672657263725372327072608250873082307620652063b853b782b680b6b07360736052b3a08650b21063b880b6b07360736572a372a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230) = box30328_12_gram74_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x63203276638560738672657263725372327072608250873082307620652063b853b782b680b6b07360736052b3a08650b21063b880b6b07360736572a372a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230 box30328_12_gram74_run0_eq (box30328_12_gram74_run32_eq)

def box30328_12_gram74 : Tree 12 := .close 59 0x63203276638560738672657263725372327072608250873082307620652063b853b782b680b6b07360736052b3a08650b21063b880b6b07360736572a372a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230
private theorem box30328_12_gram74_checked : box30328_12_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram74_run (by decide +kernel)

def box30328_12_gram70 : Tree 12 := .split 3 0x3120b0522150 0 7 (136392300865726) box30328_12_gram71 box30328_12_gram74
private theorem box30328_12_gram70_checked : box30328_12_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram70_run box30328_12_gram70_left_eq box30328_12_gram70_right_eq box30328_12_gram71_checked box30328_12_gram74_checked

def box30328_12_gram62 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (89861023753827) box30328_12_gram63 box30328_12_gram70
private theorem box30328_12_gram62_checked : box30328_12_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram62_run box30328_12_gram62_left_eq box30328_12_gram62_right_eq box30328_12_gram63_checked box30328_12_gram70_checked

private def box30328_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram61_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_12_gram75_run0 : Option (Grid 12) := box30328_12_gram75_run0Rows.map Grid.ofRows
private theorem box30328_12_gram75_run0_eq : (box30328_12_gram61_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_12_gram75_run0 := by decide +kernel

private theorem box30328_12_gram75_run : box30328_12_gram61_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_12_gram75_run0 :=
  box30328_12_gram75_run0_eq

private def box30328_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram75_run0 0 0 0 5 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram75_left : Option (Grid 12) := box30328_12_gram75_leftRows.map Grid.ofRows
private theorem box30328_12_gram75_left_eq : splitChild? row30328Orientation.signs box30328_12_gram75_run0 0 0 0 5 (89861023753827) false = box30328_12_gram75_left := by decide +kernel

private def box30328_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram75_run0 0 0 0 5 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram75_right : Option (Grid 12) := box30328_12_gram75_rightRows.map Grid.ofRows
private theorem box30328_12_gram75_right_eq : splitChild? row30328Orientation.signs box30328_12_gram75_run0 0 0 0 5 (89861023753827) true = box30328_12_gram75_right := by decide +kernel

private def box30328_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram75_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_12_gram76_run0 : Option (Grid 12) := box30328_12_gram76_run0Rows.map Grid.ofRows
private theorem box30328_12_gram76_run0_eq : (box30328_12_gram75_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_12_gram76_run0 := by decide +kernel

private theorem box30328_12_gram76_run : box30328_12_gram75_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_12_gram76_run0 :=
  box30328_12_gram76_run0_eq

private def box30328_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram76_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram76_left : Option (Grid 12) := box30328_12_gram76_leftRows.map Grid.ofRows
private theorem box30328_12_gram76_left_eq : splitChild? row30328Orientation.signs box30328_12_gram76_run0 0 0 0 7 (136392300865726) false = box30328_12_gram76_left := by decide +kernel

private def box30328_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram76_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram76_right : Option (Grid 12) := box30328_12_gram76_rightRows.map Grid.ofRows
private theorem box30328_12_gram76_right_eq : splitChild? row30328Orientation.signs box30328_12_gram76_run0 0 0 0 7 (136392300865726) true = box30328_12_gram76_right := by decide +kernel

private def box30328_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram76_left.bind (run row30328Orientation.signs 17 0xa1b753a771a5a37272a03270a07272a0a07272a07120a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_12_gram77_run0 : Option (Grid 12) := box30328_12_gram77_run0Rows.map Grid.ofRows
private theorem box30328_12_gram77_run0_eq : (box30328_12_gram76_left.bind (run row30328Orientation.signs 17 0xa1b753a771a5a37272a03270a07272a0a07272a07120a07272a0a07272a0a07272a0)) = box30328_12_gram77_run0 := by decide +kernel

private theorem box30328_12_gram77_run : box30328_12_gram76_left.bind (run row30328Orientation.signs 17 0xa1b753a771a5a37272a03270a07272a0a07272a07120a07272a0a07272a0a07272a0) = box30328_12_gram77_run0 :=
  box30328_12_gram77_run0_eq

private def box30328_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram77_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram77_left : Option (Grid 12) := box30328_12_gram77_leftRows.map Grid.ofRows
private theorem box30328_12_gram77_left_eq : splitChild? row30328Orientation.signs box30328_12_gram77_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram77_left := by decide +kernel

private def box30328_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram77_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram77_right : Option (Grid 12) := box30328_12_gram77_rightRows.map Grid.ofRows
private theorem box30328_12_gram77_right_eq : splitChild? row30328Orientation.signs box30328_12_gram77_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram77_right := by decide +kernel

private def box30328_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram77_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a0723270721071a5a1b771a5ba757120))).map Grid.toRows)
private def box30328_12_gram78_run0 : Option (Grid 12) := box30328_12_gram78_run0Rows.map Grid.ofRows
private theorem box30328_12_gram78_run0_eq : (box30328_12_gram77_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a0723270721071a5a1b771a5ba757120)) = box30328_12_gram78_run0 := by decide +kernel

private theorem box30328_12_gram78_run : box30328_12_gram77_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a0723270721071a5a1b771a5ba757120) = box30328_12_gram78_run0 :=
  box30328_12_gram78_run0_eq

def box30328_12_gram78 : Tree 12 := .close 13 0xb0a5b075b073b3a2a372a0723270721071a5a1b771a5ba757120
private theorem box30328_12_gram78_checked : box30328_12_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram78_run (by decide +kernel)

private def box30328_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram77_right.bind (run row30328Orientation.signs 3 0x705353705320))).map Grid.toRows)
private def box30328_12_gram79_run0 : Option (Grid 12) := box30328_12_gram79_run0Rows.map Grid.ofRows
private theorem box30328_12_gram79_run0_eq : (box30328_12_gram77_right.bind (run row30328Orientation.signs 3 0x705353705320)) = box30328_12_gram79_run0 := by decide +kernel

private theorem box30328_12_gram79_run : box30328_12_gram77_right.bind (run row30328Orientation.signs 3 0x705353705320) = box30328_12_gram79_run0 :=
  box30328_12_gram79_run0_eq

def box30328_12_gram79 : Tree 12 := .close 3 0x705353705320
private theorem box30328_12_gram79_checked : box30328_12_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram79_run (by decide +kernel)

def box30328_12_gram77 : Tree 12 := .split 17 0xa1b753a771a5a37272a03270a07272a0a07272a07120a07272a0a07272a0a07272a0 5 7 (-140054615874931) box30328_12_gram78 box30328_12_gram79
private theorem box30328_12_gram77_checked : box30328_12_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram77_run box30328_12_gram77_left_eq box30328_12_gram77_right_eq box30328_12_gram78_checked box30328_12_gram79_checked

private def box30328_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram76_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a072a13272a0327053207120312053a7a372a07272a03270a07272a0a07272a0a07272a0a0737230))).map Grid.toRows)
private def box30328_12_gram80_run0 : Option (Grid 12) := box30328_12_gram80_run0Rows.map Grid.ofRows
private theorem box30328_12_gram80_run0_eq : (box30328_12_gram76_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a072a13272a0327053207120312053a7a372a07272a03270a07272a0a07272a0a07272a0a0737230)) = box30328_12_gram80_run0 := by decide +kernel

private def box30328_12_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram80_run0.bind (run row30328Orientation.signs 10 0x5031315053203120321053b731b7b3a571a5a372))).map Grid.toRows)
private def box30328_12_gram80_run32 : Option (Grid 12) := box30328_12_gram80_run32Rows.map Grid.ofRows
private theorem box30328_12_gram80_run32_eq : (box30328_12_gram80_run0.bind (run row30328Orientation.signs 10 0x5031315053203120321053b731b7b3a571a5a372)) = box30328_12_gram80_run32 := by decide +kernel

private theorem box30328_12_gram80_run : box30328_12_gram76_right.bind (run row30328Orientation.signs 42 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a072a13272a0327053207120312053a7a372a07272a03270a07272a0a07272a0a07272a0a0737230) = box30328_12_gram80_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a072a13272a0327053207120312053a7a372a07272a03270a07272a0a07272a0a07272a0a0737230 box30328_12_gram80_run0_eq (box30328_12_gram80_run32_eq)

def box30328_12_gram80 : Tree 12 := .close 42 0x5031315053203120321053b731b7b3a571a5a372a13272a03250532071203120321053b731b7b3a571a5a372a072a13272a0327053207120312053a7a372a07272a03270a07272a0a07272a0a07272a0a0737230
private theorem box30328_12_gram80_checked : box30328_12_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram80_run (by decide +kernel)

def box30328_12_gram76 : Tree 12 := .split 1 0x2150 0 7 (136392300865726) box30328_12_gram77 box30328_12_gram80
private theorem box30328_12_gram76_checked : box30328_12_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram76_run box30328_12_gram76_left_eq box30328_12_gram76_right_eq box30328_12_gram77_checked box30328_12_gram80_checked

private def box30328_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram75_right.bind (run row30328Orientation.signs 3 0x312032102150))).map Grid.toRows)
private def box30328_12_gram81_run0 : Option (Grid 12) := box30328_12_gram81_run0Rows.map Grid.ofRows
private theorem box30328_12_gram81_run0_eq : (box30328_12_gram75_right.bind (run row30328Orientation.signs 3 0x312032102150)) = box30328_12_gram81_run0 := by decide +kernel

private theorem box30328_12_gram81_run : box30328_12_gram75_right.bind (run row30328Orientation.signs 3 0x312032102150) = box30328_12_gram81_run0 :=
  box30328_12_gram81_run0_eq

private def box30328_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram81_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram81_left : Option (Grid 12) := box30328_12_gram81_leftRows.map Grid.ofRows
private theorem box30328_12_gram81_left_eq : splitChild? row30328Orientation.signs box30328_12_gram81_run0 0 0 0 7 (136392300865726) false = box30328_12_gram81_left := by decide +kernel

private def box30328_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram81_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram81_right : Option (Grid 12) := box30328_12_gram81_rightRows.map Grid.ofRows
private theorem box30328_12_gram81_right_eq : splitChild? row30328Orientation.signs box30328_12_gram81_run0 0 0 0 7 (136392300865726) true = box30328_12_gram81_right := by decide +kernel

private def box30328_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram81_left.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a1b771a5a07272a07120a07272a0))).map Grid.toRows)
private def box30328_12_gram82_run0 : Option (Grid 12) := box30328_12_gram82_run0Rows.map Grid.ofRows
private theorem box30328_12_gram82_run0_eq : (box30328_12_gram81_left.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a1b771a5a07272a07120a07272a0)) = box30328_12_gram82_run0 := by decide +kernel

private theorem box30328_12_gram82_run : box30328_12_gram81_left.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a1b771a5a07272a07120a07272a0) = box30328_12_gram82_run0 :=
  box30328_12_gram82_run0_eq

private def box30328_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram82_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram82_left : Option (Grid 12) := box30328_12_gram82_leftRows.map Grid.ofRows
private theorem box30328_12_gram82_left_eq : splitChild? row30328Orientation.signs box30328_12_gram82_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram82_left := by decide +kernel

private def box30328_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram82_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram82_right : Option (Grid 12) := box30328_12_gram82_rightRows.map Grid.ofRows
private theorem box30328_12_gram82_right_eq : splitChild? row30328Orientation.signs box30328_12_gram82_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram82_right := by decide +kernel

private def box30328_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram82_left.bind (run row30328Orientation.signs 32 0x83628652635285326580865082306520321063b860b853b7658782b6b0738073875380537053b352865031505320b210321053b731b7b3a5b0738053a372b0525320b210321053b731b7b3a5b073a37232a05320321053a7b3a26572a3723172a0726072b052b2713270721071a5a051a1b771a5ba75))).map Grid.toRows)
private def box30328_12_gram83_run0 : Option (Grid 12) := box30328_12_gram83_run0Rows.map Grid.ofRows
private theorem box30328_12_gram83_run0_eq : (box30328_12_gram82_left.bind (run row30328Orientation.signs 32 0x83628652635285326580865082306520321063b860b853b7658782b6b0738073875380537053b352865031505320b210321053b731b7b3a5b0738053a372b0525320b210321053b731b7b3a5b073a37232a05320321053a7b3a26572a3723172a0726072b052b2713270721071a5a051a1b771a5ba75)) = box30328_12_gram83_run0 := by decide +kernel

private def box30328_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram83_run0.bind (run row30328Orientation.signs 27 0x83628652635285326580865082306520321063b860b853b7658782b6b0738073875380537053b352865031505320b210321053b731b7))).map Grid.toRows)
private def box30328_12_gram83_run32 : Option (Grid 12) := box30328_12_gram83_run32Rows.map Grid.ofRows
private theorem box30328_12_gram83_run32_eq : (box30328_12_gram83_run0.bind (run row30328Orientation.signs 27 0x83628652635285326580865082306520321063b860b853b7658782b6b0738073875380537053b352865031505320b210321053b731b7)) = box30328_12_gram83_run32 := by decide +kernel

private theorem box30328_12_gram83_run : box30328_12_gram82_left.bind (run row30328Orientation.signs 59 0x83628652635285326580865082306520321063b860b853b7658782b6b0738073875380537053b352865031505320b210321053b731b7b3a5b0738053a372b0525320b210321053b731b7b3a5b073a37232a05320321053a7b3a26572a3723172a0726072b052b2713270721071a5a051a1b771a5ba75) = box30328_12_gram83_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x83628652635285326580865082306520321063b860b853b7658782b6b0738073875380537053b352865031505320b210321053b731b7b3a5b0738053a372b0525320b210321053b731b7b3a5b073a37232a05320321053a7b3a26572a3723172a0726072b052b2713270721071a5a051a1b771a5ba75 box30328_12_gram83_run0_eq (box30328_12_gram83_run32_eq)

def box30328_12_gram83 : Tree 12 := .close 59 0x83628652635285326580865082306520321063b860b853b7658782b6b0738073875380537053b352865031505320b210321053b731b7b3a5b0738053a372b0525320b210321053b731b7b3a5b073a37232a05320321053a7b3a26572a3723172a0726072b052b2713270721071a5a051a1b771a5ba75
private theorem box30328_12_gram83_checked : box30328_12_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram83_run (by decide +kernel)

private def box30328_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram82_right.bind (run row30328Orientation.signs 19 0xb0a5b075b0735071b3a0a370a0b771a5b052a051b210a1b7b3a7b0a771a5b0a5ba75a07272a0))).map Grid.toRows)
private def box30328_12_gram84_run0 : Option (Grid 12) := box30328_12_gram84_run0Rows.map Grid.ofRows
private theorem box30328_12_gram84_run0_eq : (box30328_12_gram82_right.bind (run row30328Orientation.signs 19 0xb0a5b075b0735071b3a0a370a0b771a5b052a051b210a1b7b3a7b0a771a5b0a5ba75a07272a0)) = box30328_12_gram84_run0 := by decide +kernel

private theorem box30328_12_gram84_run : box30328_12_gram82_right.bind (run row30328Orientation.signs 19 0xb0a5b075b0735071b3a0a370a0b771a5b052a051b210a1b7b3a7b0a771a5b0a5ba75a07272a0) = box30328_12_gram84_run0 :=
  box30328_12_gram84_run0_eq

def box30328_12_gram84 : Tree 12 := .close 19 0xb0a5b075b0735071b3a0a370a0b771a5b052a051b210a1b7b3a7b0a771a5b0a5ba75a07272a0
private theorem box30328_12_gram84_checked : box30328_12_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram84_run (by decide +kernel)

def box30328_12_gram82 : Tree 12 := .split 13 0xa07272a0a07272a0a07272a0a1b771a5a07272a07120a07272a0 5 7 (-140054615874931) box30328_12_gram83 box30328_12_gram84
private theorem box30328_12_gram82_checked : box30328_12_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram82_run box30328_12_gram82_left_eq box30328_12_gram82_right_eq box30328_12_gram83_checked box30328_12_gram84_checked

private def box30328_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram81_right.bind (run row30328Orientation.signs 32 0x53a780536572a372a072607272a03270532053a7a07272a0a372a07272a0a07272a03270a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a672327072507230))).map Grid.toRows)
private def box30328_12_gram85_run0 : Option (Grid 12) := box30328_12_gram85_run0Rows.map Grid.ofRows
private theorem box30328_12_gram85_run0_eq : (box30328_12_gram81_right.bind (run row30328Orientation.signs 32 0x53a780536572a372a072607272a03270532053a7a07272a0a372a07272a0a07272a03270a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a672327072507230)) = box30328_12_gram85_run0 := by decide +kernel

private def box30328_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram85_run0.bind (run row30328Orientation.signs 4 0x53a780536572a372))).map Grid.toRows)
private def box30328_12_gram85_run32 : Option (Grid 12) := box30328_12_gram85_run32Rows.map Grid.ofRows
private theorem box30328_12_gram85_run32_eq : (box30328_12_gram85_run0.bind (run row30328Orientation.signs 4 0x53a780536572a372)) = box30328_12_gram85_run32 := by decide +kernel

private theorem box30328_12_gram85_run : box30328_12_gram81_right.bind (run row30328Orientation.signs 36 0x53a780536572a372a072607272a03270532053a7a07272a0a372a07272a0a07272a03270a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a672327072507230) = box30328_12_gram85_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x53a780536572a372a072607272a03270532053a7a07272a0a372a07272a0a07272a03270a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a672327072507230 box30328_12_gram85_run0_eq (box30328_12_gram85_run32_eq)

private def box30328_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram85_run32 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram85_left : Option (Grid 12) := box30328_12_gram85_leftRows.map Grid.ofRows
private theorem box30328_12_gram85_left_eq : splitChild? row30328Orientation.signs box30328_12_gram85_run32 0 0 5 7 (-140054615874931) false = box30328_12_gram85_left := by decide +kernel

private def box30328_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram85_run32 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram85_right : Option (Grid 12) := box30328_12_gram85_rightRows.map Grid.ofRows
private theorem box30328_12_gram85_right_eq : splitChild? row30328Orientation.signs box30328_12_gram85_run32 0 0 5 7 (-140054615874931) true = box30328_12_gram85_right := by decide +kernel

private def box30328_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram85_left.bind (run row30328Orientation.signs 32 0x706360727260763063b8b3a56073a372607286b06370865065205320321063b831b7b3a571a5b07360738053a372b05272a032708650532063b853b7a1b7b2a7b3a5b2a571a5ba7580536572a372a072607272a0327086505320a120))).map Grid.toRows)
private def box30328_12_gram86_run0 : Option (Grid 12) := box30328_12_gram86_run0Rows.map Grid.ofRows
private theorem box30328_12_gram86_run0_eq : (box30328_12_gram85_left.bind (run row30328Orientation.signs 32 0x706360727260763063b8b3a56073a372607286b06370865065205320321063b831b7b3a571a5b07360738053a372b05272a032708650532063b853b7a1b7b2a7b3a5b2a571a5ba7580536572a372a072607272a0327086505320a120)) = box30328_12_gram86_run0 := by decide +kernel

private def box30328_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram86_run0.bind (run row30328Orientation.signs 14 0x706360727260763063b8b3a56073a372607286b06370865065205320))).map Grid.toRows)
private def box30328_12_gram86_run32 : Option (Grid 12) := box30328_12_gram86_run32Rows.map Grid.ofRows
private theorem box30328_12_gram86_run32_eq : (box30328_12_gram86_run0.bind (run row30328Orientation.signs 14 0x706360727260763063b8b3a56073a372607286b06370865065205320)) = box30328_12_gram86_run32 := by decide +kernel

private theorem box30328_12_gram86_run : box30328_12_gram85_left.bind (run row30328Orientation.signs 46 0x706360727260763063b8b3a56073a372607286b06370865065205320321063b831b7b3a571a5b07360738053a372b05272a032708650532063b853b7a1b7b2a7b3a5b2a571a5ba7580536572a372a072607272a0327086505320a120) = box30328_12_gram86_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x706360727260763063b8b3a56073a372607286b06370865065205320321063b831b7b3a571a5b07360738053a372b05272a032708650532063b853b7a1b7b2a7b3a5b2a571a5ba7580536572a372a072607272a0327086505320a120 box30328_12_gram86_run0_eq (box30328_12_gram86_run32_eq)

def box30328_12_gram86 : Tree 12 := .close 46 0x706360727260763063b8b3a56073a372607286b06370865065205320321063b831b7b3a571a5b07360738053a372b05272a032708650532063b853b7a1b7b2a7b3a5b2a571a5ba7580536572a372a072607272a0327086505320a120
private theorem box30328_12_gram86_checked : box30328_12_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram86_run (by decide +kernel)

private def box30328_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram85_right.bind (run row30328Orientation.signs 9 0x5031315053b731b7b3a7b3a571a5ba75a120))).map Grid.toRows)
private def box30328_12_gram87_run0 : Option (Grid 12) := box30328_12_gram87_run0Rows.map Grid.ofRows
private theorem box30328_12_gram87_run0_eq : (box30328_12_gram85_right.bind (run row30328Orientation.signs 9 0x5031315053b731b7b3a7b3a571a5ba75a120)) = box30328_12_gram87_run0 := by decide +kernel

private theorem box30328_12_gram87_run : box30328_12_gram85_right.bind (run row30328Orientation.signs 9 0x5031315053b731b7b3a7b3a571a5ba75a120) = box30328_12_gram87_run0 :=
  box30328_12_gram87_run0_eq

def box30328_12_gram87 : Tree 12 := .close 9 0x5031315053b731b7b3a7b3a571a5ba75a120
private theorem box30328_12_gram87_checked : box30328_12_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram87_run (by decide +kernel)

def box30328_12_gram85 : Tree 12 := .split 36 0x53a780536572a372a072607272a03270532053a7a07272a0a372a07272a0a07272a03270a07272a0a07272a0a07272a0a07272a06372a072712072a6a0738073a672327072507230 5 7 (-140054615874931) box30328_12_gram86 box30328_12_gram87
private theorem box30328_12_gram85_checked : box30328_12_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram85_run box30328_12_gram85_left_eq box30328_12_gram85_right_eq box30328_12_gram86_checked box30328_12_gram87_checked

def box30328_12_gram81 : Tree 12 := .split 3 0x312032102150 0 7 (136392300865726) box30328_12_gram82 box30328_12_gram85
private theorem box30328_12_gram81_checked : box30328_12_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram81_run box30328_12_gram81_left_eq box30328_12_gram81_right_eq box30328_12_gram82_checked box30328_12_gram85_checked

def box30328_12_gram75 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (89861023753827) box30328_12_gram76 box30328_12_gram81
private theorem box30328_12_gram75_checked : box30328_12_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram75_run box30328_12_gram75_left_eq box30328_12_gram75_right_eq box30328_12_gram76_checked box30328_12_gram81_checked

def box30328_12_gram61 : Tree 12 := .split 1 0x8073 5 7 (-162099482761146) box30328_12_gram62 box30328_12_gram75
private theorem box30328_12_gram61_checked : box30328_12_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram61_run box30328_12_gram61_left_eq box30328_12_gram61_right_eq box30328_12_gram62_checked box30328_12_gram75_checked

private def box30328_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram60_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230))).map Grid.toRows)
private def box30328_12_gram88_run0 : Option (Grid 12) := box30328_12_gram88_run0Rows.map Grid.ofRows
private theorem box30328_12_gram88_run0_eq : (box30328_12_gram60_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230)) = box30328_12_gram88_run0 := by decide +kernel

private theorem box30328_12_gram88_run : box30328_12_gram60_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230) = box30328_12_gram88_run0 :=
  box30328_12_gram88_run0_eq

def box30328_12_gram88 : Tree 12 := .close 9 0xa2733270723032a7a372327072a6a6727230
private theorem box30328_12_gram88_checked : box30328_12_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram88_run (by decide +kernel)

def box30328_12_gram60 : Tree 12 := .split 0 0x0 0 7 (159657939421676) box30328_12_gram61 box30328_12_gram88
private theorem box30328_12_gram60_checked : box30328_12_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram60_run box30328_12_gram60_left_eq box30328_12_gram60_right_eq box30328_12_gram61_checked box30328_12_gram88_checked

def box30328_12_gram50 : Tree 12 := .split 1 0x72a5 0 5 (66595385197877) box30328_12_gram51 box30328_12_gram60
theorem box30328_12_gram50_checked : box30328_12_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram50_run box30328_12_gram50_left_eq box30328_12_gram50_right_eq box30328_12_gram51_checked box30328_12_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
