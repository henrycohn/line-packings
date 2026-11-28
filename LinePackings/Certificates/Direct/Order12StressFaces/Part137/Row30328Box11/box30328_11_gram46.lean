module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram45_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_11_gram46_run0 : Option (Grid 12) := box30328_11_gram46_run0Rows.map Grid.ofRows
private theorem box30328_11_gram46_run0_eq : (box30328_11_gram45_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_11_gram46_run0 := by decide +kernel

private theorem box30328_11_gram46_run : box30328_11_gram45_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_11_gram46_run0 :=
  box30328_11_gram46_run0_eq

private def box30328_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram46_run0 0 0 0 5 (66143816184664) false).map Grid.toRows)
private def box30328_11_gram46_left : Option (Grid 12) := box30328_11_gram46_leftRows.map Grid.ofRows
private theorem box30328_11_gram46_left_eq : splitChild? row30328Orientation.signs box30328_11_gram46_run0 0 0 0 5 (66143816184664) false = box30328_11_gram46_left := by decide +kernel

private def box30328_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram46_run0 0 0 0 5 (66143816184664) true).map Grid.toRows)
private def box30328_11_gram46_right : Option (Grid 12) := box30328_11_gram46_rightRows.map Grid.ofRows
private theorem box30328_11_gram46_right_eq : splitChild? row30328Orientation.signs box30328_11_gram46_run0 0 0 0 5 (66143816184664) true = box30328_11_gram46_right := by decide +kernel

private def box30328_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram46_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_11_gram47_run0 : Option (Grid 12) := box30328_11_gram47_run0Rows.map Grid.ofRows
private theorem box30328_11_gram47_run0_eq : (box30328_11_gram46_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_11_gram47_run0 := by decide +kernel

private theorem box30328_11_gram47_run : box30328_11_gram46_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_11_gram47_run0 :=
  box30328_11_gram47_run0_eq

private def box30328_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram47_run0 0 0 0 7 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram47_left : Option (Grid 12) := box30328_11_gram47_leftRows.map Grid.ofRows
private theorem box30328_11_gram47_left_eq : splitChild? row30328Orientation.signs box30328_11_gram47_run0 0 0 0 7 (159384271114961) false = box30328_11_gram47_left := by decide +kernel

private def box30328_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram47_run0 0 0 0 7 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram47_right : Option (Grid 12) := box30328_11_gram47_rightRows.map Grid.ofRows
private theorem box30328_11_gram47_right_eq : splitChild? row30328Orientation.signs box30328_11_gram47_run0 0 0 0 7 (159384271114961) true = box30328_11_gram47_right := by decide +kernel

private def box30328_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram47_left.bind (run row30328Orientation.signs 11 0x5021215050212150502121505021215050212150a052))).map Grid.toRows)
private def box30328_11_gram48_run0 : Option (Grid 12) := box30328_11_gram48_run0Rows.map Grid.ofRows
private theorem box30328_11_gram48_run0_eq : (box30328_11_gram47_left.bind (run row30328Orientation.signs 11 0x5021215050212150502121505021215050212150a052)) = box30328_11_gram48_run0 := by decide +kernel

private theorem box30328_11_gram48_run : box30328_11_gram47_left.bind (run row30328Orientation.signs 11 0x5021215050212150502121505021215050212150a052) = box30328_11_gram48_run0 :=
  box30328_11_gram48_run0_eq

private def box30328_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram48_run0 0 0 5 7 (-161703659423389) false).map Grid.toRows)
private def box30328_11_gram48_left : Option (Grid 12) := box30328_11_gram48_leftRows.map Grid.ofRows
private theorem box30328_11_gram48_left_eq : splitChild? row30328Orientation.signs box30328_11_gram48_run0 0 0 5 7 (-161703659423389) false = box30328_11_gram48_left := by decide +kernel

private def box30328_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram48_run0 0 0 5 7 (-161703659423389) true).map Grid.toRows)
private def box30328_11_gram48_right : Option (Grid 12) := box30328_11_gram48_rightRows.map Grid.ofRows
private theorem box30328_11_gram48_right_eq : splitChild? row30328Orientation.signs box30328_11_gram48_run0 0 0 5 7 (-161703659423389) true = box30328_11_gram48_right := by decide +kernel

private def box30328_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram48_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_11_gram49_run0 : Option (Grid 12) := box30328_11_gram49_run0Rows.map Grid.ofRows
private theorem box30328_11_gram49_run0_eq : (box30328_11_gram48_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_11_gram49_run0 := by decide +kernel

private theorem box30328_11_gram49_run : box30328_11_gram48_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_11_gram49_run0 :=
  box30328_11_gram49_run0_eq

private def box30328_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram49_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram49_left : Option (Grid 12) := box30328_11_gram49_leftRows.map Grid.ofRows
private theorem box30328_11_gram49_left_eq : splitChild? row30328Orientation.signs box30328_11_gram49_run0 0 0 0 7 (136074157382387) false = box30328_11_gram49_left := by decide +kernel

private def box30328_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram49_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram49_right : Option (Grid 12) := box30328_11_gram49_rightRows.map Grid.ofRows
private theorem box30328_11_gram49_right_eq : splitChild? row30328Orientation.signs box30328_11_gram49_run0 0 0 0 7 (136074157382387) true = box30328_11_gram49_right := by decide +kernel

private def box30328_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram49_left.bind (run row30328Orientation.signs 26 0x5320321053b73152b35032503120b3105310321053b731b771a5b073a132b3a032a071203120b3a7b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_11_gram50_run0 : Option (Grid 12) := box30328_11_gram50_run0Rows.map Grid.ofRows
private theorem box30328_11_gram50_run0_eq : (box30328_11_gram49_left.bind (run row30328Orientation.signs 26 0x5320321053b73152b35032503120b3105310321053b731b771a5b073a132b3a032a071203120b3a7b073b3a2a372a07232707250)) = box30328_11_gram50_run0 := by decide +kernel

private theorem box30328_11_gram50_run : box30328_11_gram49_left.bind (run row30328Orientation.signs 26 0x5320321053b73152b35032503120b3105310321053b731b771a5b073a132b3a032a071203120b3a7b073b3a2a372a07232707250) = box30328_11_gram50_run0 :=
  box30328_11_gram50_run0_eq

def box30328_11_gram50 : Tree 12 := .close 26 0x5320321053b73152b35032503120b3105310321053b731b771a5b073a132b3a032a071203120b3a7b073b3a2a372a07232707250
private theorem box30328_11_gram50_checked : box30328_11_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram50_run (by decide +kernel)

private def box30328_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram49_right.bind (run row30328Orientation.signs 17 0x31505320312053b731b771a5b3a0a1207120b073a073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_11_gram51_run0 : Option (Grid 12) := box30328_11_gram51_run0Rows.map Grid.ofRows
private theorem box30328_11_gram51_run0_eq : (box30328_11_gram49_right.bind (run row30328Orientation.signs 17 0x31505320312053b731b771a5b3a0a1207120b073a073b3a2a372a072327072507230)) = box30328_11_gram51_run0 := by decide +kernel

private theorem box30328_11_gram51_run : box30328_11_gram49_right.bind (run row30328Orientation.signs 17 0x31505320312053b731b771a5b3a0a1207120b073a073b3a2a372a072327072507230) = box30328_11_gram51_run0 :=
  box30328_11_gram51_run0_eq

def box30328_11_gram51 : Tree 12 := .close 17 0x31505320312053b731b771a5b3a0a1207120b073a073b3a2a372a072327072507230
private theorem box30328_11_gram51_checked : box30328_11_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram51_run (by decide +kernel)

def box30328_11_gram49 : Tree 12 := .split 2 0xb2a5ba75 0 7 (136074157382387) box30328_11_gram50 box30328_11_gram51
private theorem box30328_11_gram49_checked : box30328_11_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram49_run box30328_11_gram49_left_eq box30328_11_gram49_right_eq box30328_11_gram50_checked box30328_11_gram51_checked

private theorem box30328_11_gram52_run : box30328_11_gram48_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram48_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram48_right

private def box30328_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram48_right 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram52_left : Option (Grid 12) := box30328_11_gram52_leftRows.map Grid.ofRows
private theorem box30328_11_gram52_left_eq : splitChild? row30328Orientation.signs box30328_11_gram48_right 0 0 0 7 (136074157382387) false = box30328_11_gram52_left := by decide +kernel

private def box30328_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram48_right 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram52_right : Option (Grid 12) := box30328_11_gram52_rightRows.map Grid.ofRows
private theorem box30328_11_gram52_right_eq : splitChild? row30328Orientation.signs box30328_11_gram48_right 0 0 0 7 (136074157382387) true = box30328_11_gram52_right := by decide +kernel

private def box30328_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_11_gram53_run0 : Option (Grid 12) := box30328_11_gram53_run0Rows.map Grid.ofRows
private theorem box30328_11_gram53_run0_eq : (box30328_11_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_11_gram53_run0 := by decide +kernel

private theorem box30328_11_gram53_run : box30328_11_gram52_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_11_gram53_run0 :=
  box30328_11_gram53_run0_eq

def box30328_11_gram53 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_11_gram53_checked : box30328_11_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram53_run (by decide +kernel)

private def box30328_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram52_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_11_gram54_run0 : Option (Grid 12) := box30328_11_gram54_run0Rows.map Grid.ofRows
private theorem box30328_11_gram54_run0_eq : (box30328_11_gram52_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230)) = box30328_11_gram54_run0 := by decide +kernel

private theorem box30328_11_gram54_run : box30328_11_gram52_right.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372327072507230) = box30328_11_gram54_run0 :=
  box30328_11_gram54_run0_eq

def box30328_11_gram54 : Tree 12 := .close 9 0x73507530532053a732a7a372327072507230
private theorem box30328_11_gram54_checked : box30328_11_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram54_run (by decide +kernel)

def box30328_11_gram52 : Tree 12 := .split 0 0x0 0 7 (136074157382387) box30328_11_gram53 box30328_11_gram54
private theorem box30328_11_gram52_checked : box30328_11_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram52_run box30328_11_gram52_left_eq box30328_11_gram52_right_eq box30328_11_gram53_checked box30328_11_gram54_checked

def box30328_11_gram48 : Tree 12 := .split 11 0x5021215050212150502121505021215050212150a052 5 7 (-161703659423389) box30328_11_gram49 box30328_11_gram52
private theorem box30328_11_gram48_checked : box30328_11_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram48_run box30328_11_gram48_left_eq box30328_11_gram48_right_eq box30328_11_gram49_checked box30328_11_gram52_checked

private def box30328_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram47_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230))).map Grid.toRows)
private def box30328_11_gram55_run0 : Option (Grid 12) := box30328_11_gram55_run0Rows.map Grid.ofRows
private theorem box30328_11_gram55_run0_eq : (box30328_11_gram47_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230)) = box30328_11_gram55_run0 := by decide +kernel

private theorem box30328_11_gram55_run : box30328_11_gram47_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230) = box30328_11_gram55_run0 :=
  box30328_11_gram55_run0_eq

def box30328_11_gram55 : Tree 12 := .close 9 0xa2733270723032a7a372327072a6a6727230
private theorem box30328_11_gram55_checked : box30328_11_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram55_run (by decide +kernel)

def box30328_11_gram47 : Tree 12 := .split 1 0xb051 0 7 (159384271114961) box30328_11_gram48 box30328_11_gram55
private theorem box30328_11_gram47_checked : box30328_11_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram47_run box30328_11_gram47_left_eq box30328_11_gram47_right_eq box30328_11_gram48_checked box30328_11_gram55_checked

private theorem box30328_11_gram56_run : box30328_11_gram46_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram46_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram46_right

private def box30328_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram46_right 0 0 0 7 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram56_left : Option (Grid 12) := box30328_11_gram56_leftRows.map Grid.ofRows
private theorem box30328_11_gram56_left_eq : splitChild? row30328Orientation.signs box30328_11_gram46_right 0 0 0 7 (159384271114961) false = box30328_11_gram56_left := by decide +kernel

private def box30328_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram46_right 0 0 0 7 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram56_right : Option (Grid 12) := box30328_11_gram56_rightRows.map Grid.ofRows
private theorem box30328_11_gram56_right_eq : splitChild? row30328Orientation.signs box30328_11_gram46_right 0 0 0 7 (159384271114961) true = box30328_11_gram56_right := by decide +kernel

private def box30328_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram56_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_11_gram57_run0 : Option (Grid 12) := box30328_11_gram57_run0Rows.map Grid.ofRows
private theorem box30328_11_gram57_run0_eq : (box30328_11_gram56_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_11_gram57_run0 := by decide +kernel

private theorem box30328_11_gram57_run : box30328_11_gram56_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_11_gram57_run0 :=
  box30328_11_gram57_run0_eq

private def box30328_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram57_run0 0 0 5 7 (-161703659423389) false).map Grid.toRows)
private def box30328_11_gram57_left : Option (Grid 12) := box30328_11_gram57_leftRows.map Grid.ofRows
private theorem box30328_11_gram57_left_eq : splitChild? row30328Orientation.signs box30328_11_gram57_run0 0 0 5 7 (-161703659423389) false = box30328_11_gram57_left := by decide +kernel

private def box30328_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram57_run0 0 0 5 7 (-161703659423389) true).map Grid.toRows)
private def box30328_11_gram57_right : Option (Grid 12) := box30328_11_gram57_rightRows.map Grid.ofRows
private theorem box30328_11_gram57_right_eq : splitChild? row30328Orientation.signs box30328_11_gram57_run0 0 0 5 7 (-161703659423389) true = box30328_11_gram57_right := by decide +kernel

private def box30328_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram57_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_11_gram58_run0 : Option (Grid 12) := box30328_11_gram58_run0Rows.map Grid.ofRows
private theorem box30328_11_gram58_run0_eq : (box30328_11_gram57_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_11_gram58_run0 := by decide +kernel

private theorem box30328_11_gram58_run : box30328_11_gram57_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_11_gram58_run0 :=
  box30328_11_gram58_run0_eq

private def box30328_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram58_run0 0 0 0 5 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram58_left : Option (Grid 12) := box30328_11_gram58_leftRows.map Grid.ofRows
private theorem box30328_11_gram58_left_eq : splitChild? row30328Orientation.signs box30328_11_gram58_run0 0 0 0 5 (89453929917238) false = box30328_11_gram58_left := by decide +kernel

private def box30328_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram58_run0 0 0 0 5 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram58_right : Option (Grid 12) := box30328_11_gram58_rightRows.map Grid.ofRows
private theorem box30328_11_gram58_right_eq : splitChild? row30328Orientation.signs box30328_11_gram58_run0 0 0 0 5 (89453929917238) true = box30328_11_gram58_right := by decide +kernel

private def box30328_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram58_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_11_gram59_run0 : Option (Grid 12) := box30328_11_gram59_run0Rows.map Grid.ofRows
private theorem box30328_11_gram59_run0_eq : (box30328_11_gram58_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_11_gram59_run0 := by decide +kernel

private theorem box30328_11_gram59_run : box30328_11_gram58_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_11_gram59_run0 :=
  box30328_11_gram59_run0_eq

private def box30328_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram59_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram59_left : Option (Grid 12) := box30328_11_gram59_leftRows.map Grid.ofRows
private theorem box30328_11_gram59_left_eq : splitChild? row30328Orientation.signs box30328_11_gram59_run0 0 0 0 7 (136074157382387) false = box30328_11_gram59_left := by decide +kernel

private def box30328_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram59_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram59_right : Option (Grid 12) := box30328_11_gram59_rightRows.map Grid.ofRows
private theorem box30328_11_gram59_right_eq : splitChild? row30328Orientation.signs box30328_11_gram59_run0 0 0 0 7 (136074157382387) true = box30328_11_gram59_right := by decide +kernel

private theorem box30328_11_gram60_run : box30328_11_gram59_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram59_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram59_left

private def box30328_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram59_left 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram60_left : Option (Grid 12) := box30328_11_gram60_leftRows.map Grid.ofRows
private theorem box30328_11_gram60_left_eq : splitChild? row30328Orientation.signs box30328_11_gram59_left 0 0 5 7 (-183854079001750) false = box30328_11_gram60_left := by decide +kernel

private def box30328_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram59_left 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram60_right : Option (Grid 12) := box30328_11_gram60_rightRows.map Grid.ofRows
private theorem box30328_11_gram60_right_eq : splitChild? row30328Orientation.signs box30328_11_gram59_left 0 0 5 7 (-183854079001750) true = box30328_11_gram60_right := by decide +kernel

private def box30328_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram60_left.bind (run row30328Orientation.signs 32 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram61_run0 : Option (Grid 12) := box30328_11_gram61_run0Rows.map Grid.ofRows
private theorem box30328_11_gram61_run0_eq : (box30328_11_gram60_left.bind (run row30328Orientation.signs 32 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75)) = box30328_11_gram61_run0 := by decide +kernel

private def box30328_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram61_run0.bind (run row30328Orientation.signs 5 0x31203210327672b56385))).map Grid.toRows)
private def box30328_11_gram61_run32 : Option (Grid 12) := box30328_11_gram61_run32Rows.map Grid.ofRows
private theorem box30328_11_gram61_run32_eq : (box30328_11_gram61_run0.bind (run row30328Orientation.signs 5 0x31203210327672b56385)) = box30328_11_gram61_run32 := by decide +kernel

private theorem box30328_11_gram61_run : box30328_11_gram60_left.bind (run row30328Orientation.signs 37 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75) = box30328_11_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75 box30328_11_gram61_run0_eq (box30328_11_gram61_run32_eq)

def box30328_11_gram61 : Tree 12 := .close 37 0x31203210327672b5638565838653637265b0b25031505320b210321063b853b731b772b571a5b073a1b0b3a086503120b210b073b3a26572a372a0726072b0523270712072b5b2a5ba75
private theorem box30328_11_gram61_checked : box30328_11_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram61_run (by decide +kernel)

private def box30328_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram60_right.bind (run row30328Orientation.signs 32 0x53b731b7b3a571a5a372a1b0532071203120321053b731b772b5b073a072b052b3a03120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram62_run0 : Option (Grid 12) := box30328_11_gram62_run0Rows.map Grid.ofRows
private theorem box30328_11_gram62_run0_eq : (box30328_11_gram60_right.bind (run row30328Orientation.signs 32 0x53b731b7b3a571a5a372a1b0532071203120321053b731b772b5b073a072b052b3a03120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75)) = box30328_11_gram62_run0 := by decide +kernel

private def box30328_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram62_run0.bind (run row30328Orientation.signs 32 0x53b731b7b3a571a5a372a1b0532071203120321053b731b772b5b073a072b052b3a03120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073a372))).map Grid.toRows)
private def box30328_11_gram62_run32 : Option (Grid 12) := box30328_11_gram62_run32Rows.map Grid.ofRows
private theorem box30328_11_gram62_run32_eq : (box30328_11_gram62_run0.bind (run row30328Orientation.signs 32 0x53b731b7b3a571a5a372a1b0532071203120321053b731b772b5b073a072b052b3a03120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073a372)) = box30328_11_gram62_run32 := by decide +kernel

private def box30328_11_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram62_run32.bind (run row30328Orientation.signs 11 0x53b731b7b3a571a5a372a1b0532071203120321053b7))).map Grid.toRows)
private def box30328_11_gram62_run64 : Option (Grid 12) := box30328_11_gram62_run64Rows.map Grid.ofRows
private theorem box30328_11_gram62_run64_eq : (box30328_11_gram62_run32.bind (run row30328Orientation.signs 11 0x53b731b7b3a571a5a372a1b0532071203120321053b7)) = box30328_11_gram62_run64 := by decide +kernel

private theorem box30328_11_gram62_run : box30328_11_gram60_right.bind (run row30328Orientation.signs 75 0x53b731b7b3a571a5a372a1b0532071203120321053b731b772b5b073a072b052b3a03120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75) = box30328_11_gram62_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x53b731b7b3a571a5a372a1b0532071203120321053b731b772b5b073a072b052b3a03120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75 box30328_11_gram62_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x53b731b7b3a571a5a372a1b0532071203120321053b731b772b5b073a072b052b3a03120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073a372 box30328_11_gram62_run32_eq (box30328_11_gram62_run64_eq))

private def box30328_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram62_run64 0 0 0 5 (77798873050951) false).map Grid.toRows)
private def box30328_11_gram62_left : Option (Grid 12) := box30328_11_gram62_leftRows.map Grid.ofRows
private theorem box30328_11_gram62_left_eq : splitChild? row30328Orientation.signs box30328_11_gram62_run64 0 0 0 5 (77798873050951) false = box30328_11_gram62_left := by decide +kernel

private def box30328_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram62_run64 0 0 0 5 (77798873050951) true).map Grid.toRows)
private def box30328_11_gram62_right : Option (Grid 12) := box30328_11_gram62_rightRows.map Grid.ofRows
private theorem box30328_11_gram62_right_eq : splitChild? row30328Orientation.signs box30328_11_gram62_run64 0 0 0 5 (77798873050951) true = box30328_11_gram62_right := by decide +kernel

private def box30328_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram62_left.bind (run row30328Orientation.signs 4 0x5370753053203210))).map Grid.toRows)
private def box30328_11_gram63_run0 : Option (Grid 12) := box30328_11_gram63_run0Rows.map Grid.ofRows
private theorem box30328_11_gram63_run0_eq : (box30328_11_gram62_left.bind (run row30328Orientation.signs 4 0x5370753053203210)) = box30328_11_gram63_run0 := by decide +kernel

private theorem box30328_11_gram63_run : box30328_11_gram62_left.bind (run row30328Orientation.signs 4 0x5370753053203210) = box30328_11_gram63_run0 :=
  box30328_11_gram63_run0_eq

def box30328_11_gram63 : Tree 12 := .close 4 0x5370753053203210
private theorem box30328_11_gram63_checked : box30328_11_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram63_run (by decide +kernel)

private def box30328_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram62_right.bind (run row30328Orientation.signs 7 0x5320321053b7b352325031505310))).map Grid.toRows)
private def box30328_11_gram64_run0 : Option (Grid 12) := box30328_11_gram64_run0Rows.map Grid.ofRows
private theorem box30328_11_gram64_run0_eq : (box30328_11_gram62_right.bind (run row30328Orientation.signs 7 0x5320321053b7b352325031505310)) = box30328_11_gram64_run0 := by decide +kernel

private theorem box30328_11_gram64_run : box30328_11_gram62_right.bind (run row30328Orientation.signs 7 0x5320321053b7b352325031505310) = box30328_11_gram64_run0 :=
  box30328_11_gram64_run0_eq

def box30328_11_gram64 : Tree 12 := .close 7 0x5320321053b7b352325031505310
private theorem box30328_11_gram64_checked : box30328_11_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram64_run (by decide +kernel)

def box30328_11_gram62 : Tree 12 := .split 75 0x53b731b7b3a571a5a372a1b0532071203120321053b731b772b5b073a072b052b3a03120b21072b5b073a372a072b052b3a032707120b21072b5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a071a5b073b3a2a372a072b052327072b5a1b5b2a5ba75 0 5 (77798873050951) box30328_11_gram63 box30328_11_gram64
private theorem box30328_11_gram62_checked : box30328_11_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram62_run box30328_11_gram62_left_eq box30328_11_gram62_right_eq box30328_11_gram63_checked box30328_11_gram64_checked

def box30328_11_gram60 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram61 box30328_11_gram62
private theorem box30328_11_gram60_checked : box30328_11_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram60_run box30328_11_gram60_left_eq box30328_11_gram60_right_eq box30328_11_gram61_checked box30328_11_gram62_checked

private def box30328_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram59_right.bind (run row30328Orientation.signs 32 0x763063b8b3876073865363726072873265b032707260825087308230762063b853b782b680b672b5b073607380536072b052b3a072a0327086505320b21063b853b7b073a372a0726072b052b3a072a032708650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230))).map Grid.toRows)
private def box30328_11_gram65_run0 : Option (Grid 12) := box30328_11_gram65_run0Rows.map Grid.ofRows
private theorem box30328_11_gram65_run0_eq : (box30328_11_gram59_right.bind (run row30328Orientation.signs 32 0x763063b8b3876073865363726072873265b032707260825087308230762063b853b782b680b672b5b073607380536072b052b3a072a0327086505320b21063b853b7b073a372a0726072b052b3a072a032708650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230)) = box30328_11_gram65_run0 := by decide +kernel

private def box30328_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram65_run0.bind (run row30328Orientation.signs 29 0x763063b8b3876073865363726072873265b032707260825087308230762063b853b782b680b672b5b073607380536072b052b3a072a032708650))).map Grid.toRows)
private def box30328_11_gram65_run32 : Option (Grid 12) := box30328_11_gram65_run32Rows.map Grid.ofRows
private theorem box30328_11_gram65_run32_eq : (box30328_11_gram65_run0.bind (run row30328Orientation.signs 29 0x763063b8b3876073865363726072873265b032707260825087308230762063b853b782b680b672b5b073607380536072b052b3a072a032708650)) = box30328_11_gram65_run32 := by decide +kernel

private theorem box30328_11_gram65_run : box30328_11_gram59_right.bind (run row30328Orientation.signs 61 0x763063b8b3876073865363726072873265b032707260825087308230762063b853b782b680b672b5b073607380536072b052b3a072a0327086505320b21063b853b7b073a372a0726072b052b3a072a032708650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230) = box30328_11_gram65_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x763063b8b3876073865363726072873265b032707260825087308230762063b853b782b680b672b5b073607380536072b052b3a072a0327086505320b21063b853b7b073a372a0726072b052b3a072a032708650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230 box30328_11_gram65_run0_eq (box30328_11_gram65_run32_eq)

def box30328_11_gram65 : Tree 12 := .close 61 0x763063b8b3876073865363726072873265b032707260825087308230762063b853b782b680b672b5b073607380536072b052b3a072a0327086505320b21063b853b7b073a372a0726072b052b3a072a032708650b210b0736572a372a0726072b052b3a072a0b2a7b073a0738073b3a2a3726372a07232707230
private theorem box30328_11_gram65_checked : box30328_11_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram65_run (by decide +kernel)

def box30328_11_gram59 : Tree 12 := .split 2 0xb0522150 0 7 (136074157382387) box30328_11_gram60 box30328_11_gram65
private theorem box30328_11_gram59_checked : box30328_11_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram59_run box30328_11_gram59_left_eq box30328_11_gram59_right_eq box30328_11_gram60_checked box30328_11_gram65_checked

private def box30328_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram58_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_11_gram66_run0 : Option (Grid 12) := box30328_11_gram66_run0Rows.map Grid.ofRows
private theorem box30328_11_gram66_run0_eq : (box30328_11_gram58_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_11_gram66_run0 := by decide +kernel

private theorem box30328_11_gram66_run : box30328_11_gram58_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_11_gram66_run0 :=
  box30328_11_gram66_run0_eq

private def box30328_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram66_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram66_left : Option (Grid 12) := box30328_11_gram66_leftRows.map Grid.ofRows
private theorem box30328_11_gram66_left_eq : splitChild? row30328Orientation.signs box30328_11_gram66_run0 0 0 0 7 (136074157382387) false = box30328_11_gram66_left := by decide +kernel

private def box30328_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram66_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram66_right : Option (Grid 12) := box30328_11_gram66_rightRows.map Grid.ofRows
private theorem box30328_11_gram66_right_eq : splitChild? row30328Orientation.signs box30328_11_gram66_run0 0 0 0 7 (136074157382387) true = box30328_11_gram66_right := by decide +kernel

private def box30328_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram66_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_11_gram67_run0 : Option (Grid 12) := box30328_11_gram67_run0Rows.map Grid.ofRows
private theorem box30328_11_gram67_run0_eq : (box30328_11_gram66_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_11_gram67_run0 := by decide +kernel

private theorem box30328_11_gram67_run : box30328_11_gram66_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_11_gram67_run0 :=
  box30328_11_gram67_run0_eq

private def box30328_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram67_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram67_left : Option (Grid 12) := box30328_11_gram67_leftRows.map Grid.ofRows
private theorem box30328_11_gram67_left_eq : splitChild? row30328Orientation.signs box30328_11_gram67_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram67_left := by decide +kernel

private def box30328_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram67_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram67_right : Option (Grid 12) := box30328_11_gram67_rightRows.map Grid.ofRows
private theorem box30328_11_gram67_right_eq : splitChild? row30328Orientation.signs box30328_11_gram67_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram67_right := by decide +kernel

private def box30328_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram67_left.bind (run row30328Orientation.signs 32 0x63203276607363727632321063b872b531a58653a372637265b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052a05172b5a1b5b2a5ba7532707250))).map Grid.toRows)
private def box30328_11_gram68_run0 : Option (Grid 12) := box30328_11_gram68_run0Rows.map Grid.ofRows
private theorem box30328_11_gram68_run0_eq : (box30328_11_gram67_left.bind (run row30328Orientation.signs 32 0x63203276607363727632321063b872b531a58653a372637265b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052a05172b5a1b5b2a5ba7532707250)) = box30328_11_gram68_run0 := by decide +kernel

private def box30328_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram68_run0.bind (run row30328Orientation.signs 9 0x63203276607363727632321063b872b531a5))).map Grid.toRows)
private def box30328_11_gram68_run32 : Option (Grid 12) := box30328_11_gram68_run32Rows.map Grid.ofRows
private theorem box30328_11_gram68_run32_eq : (box30328_11_gram68_run0.bind (run row30328Orientation.signs 9 0x63203276607363727632321063b872b531a5)) = box30328_11_gram68_run32 := by decide +kernel

private theorem box30328_11_gram68_run : box30328_11_gram67_left.bind (run row30328Orientation.signs 41 0x63203276607363727632321063b872b531a58653a372637265b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052a05172b5a1b5b2a5ba7532707250) = box30328_11_gram68_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x63203276607363727632321063b872b531a58653a372637265b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052a05172b5a1b5b2a5ba7532707250 box30328_11_gram68_run0_eq (box30328_11_gram68_run32_eq)

def box30328_11_gram68 : Tree 12 := .close 41 0x63203276607363727632321063b872b531a58653a372637265b05320b210321063b853b731b772b571a5b073b052b3a08650a120b210b073b3a26572a372a0726072b052a05172b5a1b5b2a5ba7532707250
private theorem box30328_11_gram68_checked : box30328_11_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram68_run (by decide +kernel)

private def box30328_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram67_right.bind (run row30328Orientation.signs 32 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b571a5b07380536572a0726072a1b0b3a05310b21053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram69_run0 : Option (Grid 12) := box30328_11_gram69_run0Rows.map Grid.ofRows
private theorem box30328_11_gram69_run0_eq : (box30328_11_gram67_right.bind (run row30328Orientation.signs 32 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b571a5b07380536572a0726072a1b0b3a05310b21053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75)) = box30328_11_gram69_run0 := by decide +kernel

private def box30328_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram69_run0.bind (run row30328Orientation.signs 32 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b571a5b07380536572a0726072a1b0b3a05310b21053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270))).map Grid.toRows)
private def box30328_11_gram69_run32 : Option (Grid 12) := box30328_11_gram69_run32Rows.map Grid.ofRows
private theorem box30328_11_gram69_run32_eq : (box30328_11_gram69_run0.bind (run row30328Orientation.signs 32 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b571a5b07380536572a0726072a1b0b3a05310b21053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270)) = box30328_11_gram69_run32 := by decide +kernel

private def box30328_11_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram69_run32.bind (run row30328Orientation.signs 26 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b5))).map Grid.toRows)
private def box30328_11_gram69_run64 : Option (Grid 12) := box30328_11_gram69_run64Rows.map Grid.ofRows
private theorem box30328_11_gram69_run64_eq : (box30328_11_gram69_run32.bind (run row30328Orientation.signs 26 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b5)) = box30328_11_gram69_run64 := by decide +kernel

private theorem box30328_11_gram69_run : box30328_11_gram67_right.bind (run row30328Orientation.signs 90 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b571a5b07380536572a0726072a1b0b3a05310b21053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75) = box30328_11_gram69_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b571a5b07380536572a0726072a1b0b3a05310b21053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75 box30328_11_gram69_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b571a5b07380536572a0726072a1b0b3a05310b21053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270 box30328_11_gram69_run32_eq (box30328_11_gram69_run64_eq))

def box30328_11_gram69 : Tree 12 := .close 90 0x826565838563865382536372763265325320321063b853b772b531a5a3726372a1b0865082305320b310b210321053b731b772b571a5b07380536572a0726072a1b0b3a05310b21053b731b772b571a5b073a372a072a051a1b0b3a0b210321031b772b571a5b073a372a072b052a1b0b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a2a372a072b052327072b5b2a5ba75
private theorem box30328_11_gram69_checked : box30328_11_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram69_run (by decide +kernel)

def box30328_11_gram67 : Tree 12 := .split 1 0x7120 5 7 (-183854079001750) box30328_11_gram68 box30328_11_gram69
private theorem box30328_11_gram67_checked : box30328_11_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram67_run box30328_11_gram67_left_eq box30328_11_gram67_right_eq box30328_11_gram68_checked box30328_11_gram69_checked

private def box30328_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram66_right.bind (run row30328Orientation.signs 32 0x60b8b08780b68765b073807360737063657260727562b05287b0b3a072608650b250873076206520b21063b880b6b0736073a372b0526052b3a086506520b21063b880b6b0736073a072b052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_11_gram70_run0 : Option (Grid 12) := box30328_11_gram70_run0Rows.map Grid.ofRows
private theorem box30328_11_gram70_run0_eq : (box30328_11_gram66_right.bind (run row30328Orientation.signs 32 0x60b8b08780b68765b073807360737063657260727562b05287b0b3a072608650b250873076206520b21063b880b6b0736073a372b0526052b3a086506520b21063b880b6b0736073a072b052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230)) = box30328_11_gram70_run0 := by decide +kernel

private def box30328_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram70_run0.bind (run row30328Orientation.signs 31 0x60b8b08780b68765b073807360737063657260727562b05287b0b3a072608650b250873076206520b21063b880b6b0736073a372b0526052b3a086506520))).map Grid.toRows)
private def box30328_11_gram70_run32 : Option (Grid 12) := box30328_11_gram70_run32Rows.map Grid.ofRows
private theorem box30328_11_gram70_run32_eq : (box30328_11_gram70_run0.bind (run row30328Orientation.signs 31 0x60b8b08780b68765b073807360737063657260727562b05287b0b3a072608650b250873076206520b21063b880b6b0736073a372b0526052b3a086506520)) = box30328_11_gram70_run32 := by decide +kernel

private theorem box30328_11_gram70_run : box30328_11_gram66_right.bind (run row30328Orientation.signs 63 0x60b8b08780b68765b073807360737063657260727562b05287b0b3a072608650b250873076206520b21063b880b6b0736073a372b0526052b3a086506520b21063b880b6b0736073a072b052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230) = box30328_11_gram70_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x60b8b08780b68765b073807360737063657260727562b05287b0b3a072608650b250873076206520b21063b880b6b0736073a372b0526052b3a086506520b21063b880b6b0736073a072b052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230 box30328_11_gram70_run0_eq (box30328_11_gram70_run32_eq)

def box30328_11_gram70 : Tree 12 := .close 63 0x60b8b08780b68765b073807360737063657260727562b05287b0b3a072608650b250873076206520b21063b880b6b0736073a372b0526052b3a086506520b21063b880b6b0736073a072b052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a072607232707230
private theorem box30328_11_gram70_checked : box30328_11_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram70_run (by decide +kernel)

def box30328_11_gram66 : Tree 12 := .split 3 0x3120b0522150 0 7 (136074157382387) box30328_11_gram67 box30328_11_gram70
private theorem box30328_11_gram66_checked : box30328_11_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram66_run box30328_11_gram66_left_eq box30328_11_gram66_right_eq box30328_11_gram67_checked box30328_11_gram70_checked

def box30328_11_gram58 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (89453929917238) box30328_11_gram59 box30328_11_gram66
private theorem box30328_11_gram58_checked : box30328_11_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram58_run box30328_11_gram58_left_eq box30328_11_gram58_right_eq box30328_11_gram59_checked box30328_11_gram66_checked

private def box30328_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram57_right.bind (run row30328Orientation.signs 4 0x71a565a7a1b5ba75))).map Grid.toRows)
private def box30328_11_gram71_run0 : Option (Grid 12) := box30328_11_gram71_run0Rows.map Grid.ofRows
private theorem box30328_11_gram71_run0_eq : (box30328_11_gram57_right.bind (run row30328Orientation.signs 4 0x71a565a7a1b5ba75)) = box30328_11_gram71_run0 := by decide +kernel

private theorem box30328_11_gram71_run : box30328_11_gram57_right.bind (run row30328Orientation.signs 4 0x71a565a7a1b5ba75) = box30328_11_gram71_run0 :=
  box30328_11_gram71_run0_eq

private def box30328_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram71_run0 0 0 0 5 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram71_left : Option (Grid 12) := box30328_11_gram71_leftRows.map Grid.ofRows
private theorem box30328_11_gram71_left_eq : splitChild? row30328Orientation.signs box30328_11_gram71_run0 0 0 0 5 (89453929917238) false = box30328_11_gram71_left := by decide +kernel

private def box30328_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram71_run0 0 0 0 5 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram71_right : Option (Grid 12) := box30328_11_gram71_rightRows.map Grid.ofRows
private theorem box30328_11_gram71_right_eq : splitChild? row30328Orientation.signs box30328_11_gram71_run0 0 0 0 5 (89453929917238) true = box30328_11_gram71_right := by decide +kernel

private def box30328_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram71_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_11_gram72_run0 : Option (Grid 12) := box30328_11_gram72_run0Rows.map Grid.ofRows
private theorem box30328_11_gram72_run0_eq : (box30328_11_gram71_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram72_run0 := by decide +kernel

private theorem box30328_11_gram72_run : box30328_11_gram71_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram72_run0 :=
  box30328_11_gram72_run0_eq

private def box30328_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram72_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram72_left : Option (Grid 12) := box30328_11_gram72_leftRows.map Grid.ofRows
private theorem box30328_11_gram72_left_eq : splitChild? row30328Orientation.signs box30328_11_gram72_run0 0 0 0 7 (136074157382387) false = box30328_11_gram72_left := by decide +kernel

private def box30328_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram72_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram72_right : Option (Grid 12) := box30328_11_gram72_rightRows.map Grid.ofRows
private theorem box30328_11_gram72_right_eq : splitChild? row30328Orientation.signs box30328_11_gram72_run0 0 0 0 7 (136074157382387) true = box30328_11_gram72_right := by decide +kernel

private def box30328_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram72_left.bind (run row30328Orientation.signs 21 0xa1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a07272a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_11_gram73_run0 : Option (Grid 12) := box30328_11_gram73_run0Rows.map Grid.ofRows
private theorem box30328_11_gram73_run0_eq : (box30328_11_gram72_left.bind (run row30328Orientation.signs 21 0xa1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a07272a0a07272a0a07272a0a072)) = box30328_11_gram73_run0 := by decide +kernel

private theorem box30328_11_gram73_run : box30328_11_gram72_left.bind (run row30328Orientation.signs 21 0xa1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a07272a0a07272a0a07272a0a072) = box30328_11_gram73_run0 :=
  box30328_11_gram73_run0_eq

private def box30328_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram73_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram73_left : Option (Grid 12) := box30328_11_gram73_leftRows.map Grid.ofRows
private theorem box30328_11_gram73_left_eq : splitChild? row30328Orientation.signs box30328_11_gram73_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram73_left := by decide +kernel

private def box30328_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram73_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram73_right : Option (Grid 12) := box30328_11_gram73_rightRows.map Grid.ofRows
private theorem box30328_11_gram73_right_eq : splitChild? row30328Orientation.signs box30328_11_gram73_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram73_right := by decide +kernel

private def box30328_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram73_left.bind (run row30328Orientation.signs 20 0x5320321053b731b7b3a5b1a571a5a175a372327071203120721053b7a1b7b3a571a5ba7572a05320))).map Grid.toRows)
private def box30328_11_gram74_run0 : Option (Grid 12) := box30328_11_gram74_run0Rows.map Grid.ofRows
private theorem box30328_11_gram74_run0_eq : (box30328_11_gram73_left.bind (run row30328Orientation.signs 20 0x5320321053b731b7b3a5b1a571a5a175a372327071203120721053b7a1b7b3a571a5ba7572a05320)) = box30328_11_gram74_run0 := by decide +kernel

private theorem box30328_11_gram74_run : box30328_11_gram73_left.bind (run row30328Orientation.signs 20 0x5320321053b731b7b3a5b1a571a5a175a372327071203120721053b7a1b7b3a571a5ba7572a05320) = box30328_11_gram74_run0 :=
  box30328_11_gram74_run0_eq

def box30328_11_gram74 : Tree 12 := .close 20 0x5320321053b731b7b3a5b1a571a5a175a372327071203120721053b7a1b7b3a571a5ba7572a05320
private theorem box30328_11_gram74_checked : box30328_11_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram74_run (by decide +kernel)

private def box30328_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram73_right.bind (run row30328Orientation.signs 3 0x705353705320))).map Grid.toRows)
private def box30328_11_gram75_run0 : Option (Grid 12) := box30328_11_gram75_run0Rows.map Grid.ofRows
private theorem box30328_11_gram75_run0_eq : (box30328_11_gram73_right.bind (run row30328Orientation.signs 3 0x705353705320)) = box30328_11_gram75_run0 := by decide +kernel

private theorem box30328_11_gram75_run : box30328_11_gram73_right.bind (run row30328Orientation.signs 3 0x705353705320) = box30328_11_gram75_run0 :=
  box30328_11_gram75_run0_eq

def box30328_11_gram75 : Tree 12 := .close 3 0x705353705320
private theorem box30328_11_gram75_checked : box30328_11_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram75_run (by decide +kernel)

def box30328_11_gram73 : Tree 12 := .split 21 0xa1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a07272a0a07272a0a07272a0a072 5 7 (-139553239845029) box30328_11_gram74 box30328_11_gram75
private theorem box30328_11_gram73_checked : box30328_11_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram73_run box30328_11_gram73_left_eq box30328_11_gram73_right_eq box30328_11_gram74_checked box30328_11_gram75_checked

private def box30328_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram72_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a13272a032505320321053b731b7b3a571a5a372a07272a05320a12071203120a07272a03270a07272a053a7a372a07272a03270a07272a0a073a0727230))).map Grid.toRows)
private def box30328_11_gram76_run0 : Option (Grid 12) := box30328_11_gram76_run0Rows.map Grid.ofRows
private theorem box30328_11_gram76_run0_eq : (box30328_11_gram72_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a372a13272a032505320321053b731b7b3a571a5a372a07272a05320a12071203120a07272a03270a07272a053a7a372a07272a03270a07272a0a073a0727230)) = box30328_11_gram76_run0 := by decide +kernel

private def box30328_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram76_run0.bind (run row30328Orientation.signs 9 0x5031315053203120321053b731b7b3a571a5))).map Grid.toRows)
private def box30328_11_gram76_run32 : Option (Grid 12) := box30328_11_gram76_run32Rows.map Grid.ofRows
private theorem box30328_11_gram76_run32_eq : (box30328_11_gram76_run0.bind (run row30328Orientation.signs 9 0x5031315053203120321053b731b7b3a571a5)) = box30328_11_gram76_run32 := by decide +kernel

private theorem box30328_11_gram76_run : box30328_11_gram72_right.bind (run row30328Orientation.signs 41 0x5031315053203120321053b731b7b3a571a5a372a13272a032505320321053b731b7b3a571a5a372a07272a05320a12071203120a07272a03270a07272a053a7a372a07272a03270a07272a0a073a0727230) = box30328_11_gram76_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x5031315053203120321053b731b7b3a571a5a372a13272a032505320321053b731b7b3a571a5a372a07272a05320a12071203120a07272a03270a07272a053a7a372a07272a03270a07272a0a073a0727230 box30328_11_gram76_run0_eq (box30328_11_gram76_run32_eq)

def box30328_11_gram76 : Tree 12 := .close 41 0x5031315053203120321053b731b7b3a571a5a372a13272a032505320321053b731b7b3a571a5a372a07272a05320a12071203120a07272a03270a07272a053a7a372a07272a03270a07272a0a073a0727230
private theorem box30328_11_gram76_checked : box30328_11_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram76_run (by decide +kernel)

def box30328_11_gram72 : Tree 12 := .split 1 0x2150 0 7 (136074157382387) box30328_11_gram73 box30328_11_gram76
private theorem box30328_11_gram72_checked : box30328_11_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram72_run box30328_11_gram72_left_eq box30328_11_gram72_right_eq box30328_11_gram73_checked box30328_11_gram76_checked

private def box30328_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram71_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_11_gram77_run0 : Option (Grid 12) := box30328_11_gram77_run0Rows.map Grid.ofRows
private theorem box30328_11_gram77_run0_eq : (box30328_11_gram71_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_11_gram77_run0 := by decide +kernel

private theorem box30328_11_gram77_run : box30328_11_gram71_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_11_gram77_run0 :=
  box30328_11_gram77_run0_eq

private def box30328_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram77_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram77_left : Option (Grid 12) := box30328_11_gram77_leftRows.map Grid.ofRows
private theorem box30328_11_gram77_left_eq : splitChild? row30328Orientation.signs box30328_11_gram77_run0 0 0 0 7 (136074157382387) false = box30328_11_gram77_left := by decide +kernel

private def box30328_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram77_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram77_right : Option (Grid 12) := box30328_11_gram77_rightRows.map Grid.ofRows
private theorem box30328_11_gram77_right_eq : splitChild? row30328Orientation.signs box30328_11_gram77_run0 0 0 0 7 (136074157382387) true = box30328_11_gram77_right := by decide +kernel

private def box30328_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram77_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a1b7a07272507120))).map Grid.toRows)
private def box30328_11_gram78_run0 : Option (Grid 12) := box30328_11_gram78_run0Rows.map Grid.ofRows
private theorem box30328_11_gram78_run0_eq : (box30328_11_gram77_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a1b7a07272507120)) = box30328_11_gram78_run0 := by decide +kernel

private theorem box30328_11_gram78_run : box30328_11_gram77_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a1b7a07272507120) = box30328_11_gram78_run0 :=
  box30328_11_gram78_run0_eq

private def box30328_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram78_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram78_left : Option (Grid 12) := box30328_11_gram78_leftRows.map Grid.ofRows
private theorem box30328_11_gram78_left_eq : splitChild? row30328Orientation.signs box30328_11_gram78_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram78_left := by decide +kernel

private def box30328_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram78_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram78_right : Option (Grid 12) := box30328_11_gram78_rightRows.map Grid.ofRows
private theorem box30328_11_gram78_right_eq : splitChild? row30328Orientation.signs box30328_11_gram78_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram78_right := by decide +kernel

private def box30328_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram78_left.bind (run row30328Orientation.signs 29 0x856265328230321063b8658782b68675b3758753805331505320321053b731b7b3a5a3725320321053a7a3723172b2713270721071a5a1b7ba75))).map Grid.toRows)
private def box30328_11_gram79_run0 : Option (Grid 12) := box30328_11_gram79_run0Rows.map Grid.ofRows
private theorem box30328_11_gram79_run0_eq : (box30328_11_gram78_left.bind (run row30328Orientation.signs 29 0x856265328230321063b8658782b68675b3758753805331505320321053b731b7b3a5a3725320321053a7a3723172b2713270721071a5a1b7ba75)) = box30328_11_gram79_run0 := by decide +kernel

private theorem box30328_11_gram79_run : box30328_11_gram78_left.bind (run row30328Orientation.signs 29 0x856265328230321063b8658782b68675b3758753805331505320321053b731b7b3a5a3725320321053a7a3723172b2713270721071a5a1b7ba75) = box30328_11_gram79_run0 :=
  box30328_11_gram79_run0_eq

def box30328_11_gram79 : Tree 12 := .close 29 0x856265328230321063b8658782b68675b3758753805331505320321053b731b7b3a5a3725320321053a7a3723172b2713270721071a5a1b7ba75
private theorem box30328_11_gram79_checked : box30328_11_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram79_run (by decide +kernel)

private def box30328_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram78_right.bind (run row30328Orientation.signs 19 0x50717150713031b7b3a5b1a571a5a175a372327053207210a1b7b3a753a771a5ba75a3723270))).map Grid.toRows)
private def box30328_11_gram80_run0 : Option (Grid 12) := box30328_11_gram80_run0Rows.map Grid.ofRows
private theorem box30328_11_gram80_run0_eq : (box30328_11_gram78_right.bind (run row30328Orientation.signs 19 0x50717150713031b7b3a5b1a571a5a175a372327053207210a1b7b3a753a771a5ba75a3723270)) = box30328_11_gram80_run0 := by decide +kernel

private theorem box30328_11_gram80_run : box30328_11_gram78_right.bind (run row30328Orientation.signs 19 0x50717150713031b7b3a5b1a571a5a175a372327053207210a1b7b3a753a771a5ba75a3723270) = box30328_11_gram80_run0 :=
  box30328_11_gram80_run0_eq

def box30328_11_gram80 : Tree 12 := .close 19 0x50717150713031b7b3a5b1a571a5a175a372327053207210a1b7b3a753a771a5ba75a3723270
private theorem box30328_11_gram80_checked : box30328_11_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram80_run (by decide +kernel)

def box30328_11_gram78 : Tree 12 := .split 16 0x72a0a07272a0a1b771a5a07272a0a1b771a5a07272a07120a1b7a07272507120 5 7 (-139553239845029) box30328_11_gram79 box30328_11_gram80
private theorem box30328_11_gram78_checked : box30328_11_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram78_run box30328_11_gram78_left_eq box30328_11_gram78_right_eq box30328_11_gram79_checked box30328_11_gram80_checked

private def box30328_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram77_right.bind (run row30328Orientation.signs 32 0x607380536572a07263b853a7b3a5a37272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a07272507230))).map Grid.toRows)
private def box30328_11_gram81_run0 : Option (Grid 12) := box30328_11_gram81_run0Rows.map Grid.ofRows
private theorem box30328_11_gram81_run0_eq : (box30328_11_gram77_right.bind (run row30328Orientation.signs 32 0x607380536572a07263b853a7b3a5a37272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a07272507230)) = box30328_11_gram81_run0 := by decide +kernel

private def box30328_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram81_run0.bind (run row30328Orientation.signs 15 0x607380536572a07263b853a7b3a5a37272a0637032708650532080536572))).map Grid.toRows)
private def box30328_11_gram81_run32 : Option (Grid 12) := box30328_11_gram81_run32Rows.map Grid.ofRows
private theorem box30328_11_gram81_run32_eq : (box30328_11_gram81_run0.bind (run row30328Orientation.signs 15 0x607380536572a07263b853a7b3a5a37272a0637032708650532080536572)) = box30328_11_gram81_run32 := by decide +kernel

private theorem box30328_11_gram81_run : box30328_11_gram77_right.bind (run row30328Orientation.signs 47 0x607380536572a07263b853a7b3a5a37272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a07272507230) = box30328_11_gram81_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x607380536572a07263b853a7b3a5a37272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a07272507230 box30328_11_gram81_run0_eq (box30328_11_gram81_run32_eq)

private def box30328_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram81_run32 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram81_left : Option (Grid 12) := box30328_11_gram81_leftRows.map Grid.ofRows
private theorem box30328_11_gram81_left_eq : splitChild? row30328Orientation.signs box30328_11_gram81_run32 0 0 5 7 (-139553239845029) false = box30328_11_gram81_left := by decide +kernel

private def box30328_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram81_run32 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram81_right : Option (Grid 12) := box30328_11_gram81_rightRows.map Grid.ofRows
private theorem box30328_11_gram81_right_eq : splitChild? row30328Orientation.signs box30328_11_gram81_run32 0 0 5 7 (-139553239845029) true = box30328_11_gram81_right := by decide +kernel

private def box30328_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram81_left.bind (run row30328Orientation.signs 32 0x207672b57685b265658360738763856372637063875386536372607272608730762065205320321063b853b731b780b6b3a571a5b07360738653a3726372b05272a065205320b210321063b853b7a1b731b7b3a571a5ba75b073a372a072607272a03270865065205320a120))).map Grid.toRows)
private def box30328_11_gram82_run0 : Option (Grid 12) := box30328_11_gram82_run0Rows.map Grid.ofRows
private theorem box30328_11_gram82_run0_eq : (box30328_11_gram81_left.bind (run row30328Orientation.signs 32 0x207672b57685b265658360738763856372637063875386536372607272608730762065205320321063b853b731b780b6b3a571a5b07360738653a3726372b05272a065205320b210321063b853b7a1b731b7b3a571a5ba75b073a372a072607272a03270865065205320a120)) = box30328_11_gram82_run0 := by decide +kernel

private def box30328_11_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram82_run0.bind (run row30328Orientation.signs 22 0x207672b57685b265658360738763856372637063875386536372607272608730762065205320321063b853b7))).map Grid.toRows)
private def box30328_11_gram82_run32 : Option (Grid 12) := box30328_11_gram82_run32Rows.map Grid.ofRows
private theorem box30328_11_gram82_run32_eq : (box30328_11_gram82_run0.bind (run row30328Orientation.signs 22 0x207672b57685b265658360738763856372637063875386536372607272608730762065205320321063b853b7)) = box30328_11_gram82_run32 := by decide +kernel

private theorem box30328_11_gram82_run : box30328_11_gram81_left.bind (run row30328Orientation.signs 54 0x207672b57685b265658360738763856372637063875386536372607272608730762065205320321063b853b731b780b6b3a571a5b07360738653a3726372b05272a065205320b210321063b853b7a1b731b7b3a571a5ba75b073a372a072607272a03270865065205320a120) = box30328_11_gram82_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x207672b57685b265658360738763856372637063875386536372607272608730762065205320321063b853b731b780b6b3a571a5b07360738653a3726372b05272a065205320b210321063b853b7a1b731b7b3a571a5ba75b073a372a072607272a03270865065205320a120 box30328_11_gram82_run0_eq (box30328_11_gram82_run32_eq)

def box30328_11_gram82 : Tree 12 := .close 54 0x207672b57685b265658360738763856372637063875386536372607272608730762065205320321063b853b731b780b6b3a571a5b07360738653a3726372b05272a065205320b210321063b853b7a1b731b7b3a571a5ba75b073a372a072607272a03270865065205320a120
private theorem box30328_11_gram82_checked : box30328_11_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram82_run (by decide +kernel)

private def box30328_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram81_right.bind (run row30328Orientation.signs 11 0x537075305320321053b731b7b3a7b3a571a5ba75a120))).map Grid.toRows)
private def box30328_11_gram83_run0 : Option (Grid 12) := box30328_11_gram83_run0Rows.map Grid.ofRows
private theorem box30328_11_gram83_run0_eq : (box30328_11_gram81_right.bind (run row30328Orientation.signs 11 0x537075305320321053b731b7b3a7b3a571a5ba75a120)) = box30328_11_gram83_run0 := by decide +kernel

private theorem box30328_11_gram83_run : box30328_11_gram81_right.bind (run row30328Orientation.signs 11 0x537075305320321053b731b7b3a7b3a571a5ba75a120) = box30328_11_gram83_run0 :=
  box30328_11_gram83_run0_eq

def box30328_11_gram83 : Tree 12 := .close 11 0x537075305320321053b731b7b3a7b3a571a5ba75a120
private theorem box30328_11_gram83_checked : box30328_11_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram83_run (by decide +kernel)

def box30328_11_gram81 : Tree 12 := .split 47 0x607380536572a07263b853a7b3a5a37272a0637032708650532080536572a072607272a03270532053a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a032707120a0738073a07272507230 5 7 (-139553239845029) box30328_11_gram82 box30328_11_gram83
private theorem box30328_11_gram81_checked : box30328_11_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram77_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram81_run box30328_11_gram81_left_eq box30328_11_gram81_right_eq box30328_11_gram82_checked box30328_11_gram83_checked

def box30328_11_gram77 : Tree 12 := .split 2 0x31202150 0 7 (136074157382387) box30328_11_gram78 box30328_11_gram81
private theorem box30328_11_gram77_checked : box30328_11_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram77_run box30328_11_gram77_left_eq box30328_11_gram77_right_eq box30328_11_gram78_checked box30328_11_gram81_checked

def box30328_11_gram71 : Tree 12 := .split 4 0x71a565a7a1b5ba75 0 5 (89453929917238) box30328_11_gram72 box30328_11_gram77
private theorem box30328_11_gram71_checked : box30328_11_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram71_run box30328_11_gram71_left_eq box30328_11_gram71_right_eq box30328_11_gram72_checked box30328_11_gram77_checked

def box30328_11_gram57 : Tree 12 := .split 1 0x8073 5 7 (-161703659423389) box30328_11_gram58 box30328_11_gram71
private theorem box30328_11_gram57_checked : box30328_11_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram57_run box30328_11_gram57_left_eq box30328_11_gram57_right_eq box30328_11_gram58_checked box30328_11_gram71_checked

private def box30328_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram56_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230))).map Grid.toRows)
private def box30328_11_gram84_run0 : Option (Grid 12) := box30328_11_gram84_run0Rows.map Grid.ofRows
private theorem box30328_11_gram84_run0_eq : (box30328_11_gram56_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230)) = box30328_11_gram84_run0 := by decide +kernel

private theorem box30328_11_gram84_run : box30328_11_gram56_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a372327072a6a6727230) = box30328_11_gram84_run0 :=
  box30328_11_gram84_run0_eq

def box30328_11_gram84 : Tree 12 := .close 9 0xa2733270723032a7a372327072a6a6727230
private theorem box30328_11_gram84_checked : box30328_11_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram84_run (by decide +kernel)

def box30328_11_gram56 : Tree 12 := .split 0 0x0 0 7 (159384271114961) box30328_11_gram57 box30328_11_gram84
private theorem box30328_11_gram56_checked : box30328_11_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram56_run box30328_11_gram56_left_eq box30328_11_gram56_right_eq box30328_11_gram57_checked box30328_11_gram84_checked

def box30328_11_gram46 : Tree 12 := .split 1 0x72a5 0 5 (66143816184664) box30328_11_gram47 box30328_11_gram56
theorem box30328_11_gram46_checked : box30328_11_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram46_run box30328_11_gram46_left_eq box30328_11_gram46_right_eq box30328_11_gram47_checked box30328_11_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
