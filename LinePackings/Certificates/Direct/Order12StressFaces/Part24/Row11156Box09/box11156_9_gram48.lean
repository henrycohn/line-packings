module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box09.Bounds

/-! # Gram checks for row 11156 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram0_right.bind (run row11156Orientation.signs 1 0x4365))).map Grid.toRows)
private def box11156_9_gram48_run0 : Option (Grid 12) := box11156_9_gram48_run0Rows.map Grid.ofRows
private theorem box11156_9_gram48_run0_eq : (box11156_9_gram0_right.bind (run row11156Orientation.signs 1 0x4365)) = box11156_9_gram48_run0 := by decide +kernel

private theorem box11156_9_gram48_run : box11156_9_gram0_right.bind (run row11156Orientation.signs 1 0x4365) = box11156_9_gram48_run0 :=
  box11156_9_gram48_run0_eq

private def box11156_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram48_run0 0 0 3 4 (61689651147729) false).map Grid.toRows)
private def box11156_9_gram48_left : Option (Grid 12) := box11156_9_gram48_leftRows.map Grid.ofRows
private theorem box11156_9_gram48_left_eq : splitChild? row11156Orientation.signs box11156_9_gram48_run0 0 0 3 4 (61689651147729) false = box11156_9_gram48_left := by decide +kernel

private def box11156_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram48_run0 0 0 3 4 (61689651147729) true).map Grid.toRows)
private def box11156_9_gram48_right : Option (Grid 12) := box11156_9_gram48_rightRows.map Grid.ofRows
private theorem box11156_9_gram48_right_eq : splitChild? row11156Orientation.signs box11156_9_gram48_run0 0 0 3 4 (61689651147729) true = box11156_9_gram48_right := by decide +kernel

private def box11156_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram48_left.bind (run row11156Orientation.signs 7 0x3210213032107261213063943264))).map Grid.toRows)
private def box11156_9_gram49_run0 : Option (Grid 12) := box11156_9_gram49_run0Rows.map Grid.ofRows
private theorem box11156_9_gram49_run0_eq : (box11156_9_gram48_left.bind (run row11156Orientation.signs 7 0x3210213032107261213063943264)) = box11156_9_gram49_run0 := by decide +kernel

private theorem box11156_9_gram49_run : box11156_9_gram48_left.bind (run row11156Orientation.signs 7 0x3210213032107261213063943264) = box11156_9_gram49_run0 :=
  box11156_9_gram49_run0_eq

private def box11156_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram49_run0 0 0 3 6 (139525923523940) false).map Grid.toRows)
private def box11156_9_gram49_left : Option (Grid 12) := box11156_9_gram49_leftRows.map Grid.ofRows
private theorem box11156_9_gram49_left_eq : splitChild? row11156Orientation.signs box11156_9_gram49_run0 0 0 3 6 (139525923523940) false = box11156_9_gram49_left := by decide +kernel

private def box11156_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram49_run0 0 0 3 6 (139525923523940) true).map Grid.toRows)
private def box11156_9_gram49_right : Option (Grid 12) := box11156_9_gram49_rightRows.map Grid.ofRows
private theorem box11156_9_gram49_right_eq : splitChild? row11156Orientation.signs box11156_9_gram49_run0 0 0 3 6 (139525923523940) true = box11156_9_gram49_right := by decide +kernel

private theorem box11156_9_gram50_run : box11156_9_gram49_left.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram49_left :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram49_left

private def box11156_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram49_left 0 0 3 4 (42503529004821) false).map Grid.toRows)
private def box11156_9_gram50_left : Option (Grid 12) := box11156_9_gram50_leftRows.map Grid.ofRows
private theorem box11156_9_gram50_left_eq : splitChild? row11156Orientation.signs box11156_9_gram49_left 0 0 3 4 (42503529004821) false = box11156_9_gram50_left := by decide +kernel

private def box11156_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram49_left 0 0 3 4 (42503529004821) true).map Grid.toRows)
private def box11156_9_gram50_right : Option (Grid 12) := box11156_9_gram50_rightRows.map Grid.ofRows
private theorem box11156_9_gram50_right_eq : splitChild? row11156Orientation.signs box11156_9_gram49_left 0 0 3 4 (42503529004821) true = box11156_9_gram50_right := by decide +kernel

private def box11156_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram50_left.bind (run row11156Orientation.signs 5 0x74323210726321303264))).map Grid.toRows)
private def box11156_9_gram51_run0 : Option (Grid 12) := box11156_9_gram51_run0Rows.map Grid.ofRows
private theorem box11156_9_gram51_run0_eq : (box11156_9_gram50_left.bind (run row11156Orientation.signs 5 0x74323210726321303264)) = box11156_9_gram51_run0 := by decide +kernel

private theorem box11156_9_gram51_run : box11156_9_gram50_left.bind (run row11156Orientation.signs 5 0x74323210726321303264) = box11156_9_gram51_run0 :=
  box11156_9_gram51_run0_eq

private def box11156_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram51_run0 0 0 3 6 (126546475801105) false).map Grid.toRows)
private def box11156_9_gram51_left : Option (Grid 12) := box11156_9_gram51_leftRows.map Grid.ofRows
private theorem box11156_9_gram51_left_eq : splitChild? row11156Orientation.signs box11156_9_gram51_run0 0 0 3 6 (126546475801105) false = box11156_9_gram51_left := by decide +kernel

private def box11156_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram51_run0 0 0 3 6 (126546475801105) true).map Grid.toRows)
private def box11156_9_gram51_right : Option (Grid 12) := box11156_9_gram51_rightRows.map Grid.ofRows
private theorem box11156_9_gram51_right_eq : splitChild? row11156Orientation.signs box11156_9_gram51_run0 0 0 3 6 (126546475801105) true = box11156_9_gram51_right := by decide +kernel

private theorem box11156_9_gram52_run : box11156_9_gram51_left.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram51_left :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram51_left

private def box11156_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram51_left 0 0 3 4 (32910467933367) false).map Grid.toRows)
private def box11156_9_gram52_left : Option (Grid 12) := box11156_9_gram52_leftRows.map Grid.ofRows
private theorem box11156_9_gram52_left_eq : splitChild? row11156Orientation.signs box11156_9_gram51_left 0 0 3 4 (32910467933367) false = box11156_9_gram52_left := by decide +kernel

private def box11156_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram51_left 0 0 3 4 (32910467933367) true).map Grid.toRows)
private def box11156_9_gram52_right : Option (Grid 12) := box11156_9_gram52_rightRows.map Grid.ofRows
private theorem box11156_9_gram52_right_eq : splitChild? row11156Orientation.signs box11156_9_gram51_left 0 0 3 4 (32910467933367) true = box11156_9_gram52_right := by decide +kernel

private def box11156_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram52_left.bind (run row11156Orientation.signs 5 0x84939243936465434031))).map Grid.toRows)
private def box11156_9_gram53_run0 : Option (Grid 12) := box11156_9_gram53_run0Rows.map Grid.ofRows
private theorem box11156_9_gram53_run0_eq : (box11156_9_gram52_left.bind (run row11156Orientation.signs 5 0x84939243936465434031)) = box11156_9_gram53_run0 := by decide +kernel

private theorem box11156_9_gram53_run : box11156_9_gram52_left.bind (run row11156Orientation.signs 5 0x84939243936465434031) = box11156_9_gram53_run0 :=
  box11156_9_gram53_run0_eq

private def box11156_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram53_run0 0 0 3 6 (120056751939688) false).map Grid.toRows)
private def box11156_9_gram53_left : Option (Grid 12) := box11156_9_gram53_leftRows.map Grid.ofRows
private theorem box11156_9_gram53_left_eq : splitChild? row11156Orientation.signs box11156_9_gram53_run0 0 0 3 6 (120056751939688) false = box11156_9_gram53_left := by decide +kernel

private def box11156_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram53_run0 0 0 3 6 (120056751939688) true).map Grid.toRows)
private def box11156_9_gram53_right : Option (Grid 12) := box11156_9_gram53_rightRows.map Grid.ofRows
private theorem box11156_9_gram53_right_eq : splitChild? row11156Orientation.signs box11156_9_gram53_run0 0 0 3 6 (120056751939688) true = box11156_9_gram53_right := by decide +kernel

private def box11156_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram53_left.bind (run row11156Orientation.signs 24 0x74b2b47242b7b476b685b873876372638643b342879032108493904390622170b4a59764936474635463726370636043))).map Grid.toRows)
private def box11156_9_gram54_run0 : Option (Grid 12) := box11156_9_gram54_run0Rows.map Grid.ofRows
private theorem box11156_9_gram54_run0_eq : (box11156_9_gram53_left.bind (run row11156Orientation.signs 24 0x74b2b47242b7b476b685b873876372638643b342879032108493904390622170b4a59764936474635463726370636043)) = box11156_9_gram54_run0 := by decide +kernel

private theorem box11156_9_gram54_run : box11156_9_gram53_left.bind (run row11156Orientation.signs 24 0x74b2b47242b7b476b685b873876372638643b342879032108493904390622170b4a59764936474635463726370636043) = box11156_9_gram54_run0 :=
  box11156_9_gram54_run0_eq

def box11156_9_gram54 : Tree 12 := .close 24 0x74b2b47242b7b476b685b873876372638643b342879032108493904390622170b4a59764936474635463726370636043
private theorem box11156_9_gram54_checked : box11156_9_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram54_run (by decide +kernel)

private def box11156_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram53_right.bind (run row11156Orientation.signs 29 0x32b7b376b685b67372638643b34272613210b8a66194a6848493b6739143b3422170b4a5a6749364326474635463726342637063864365436043))).map Grid.toRows)
private def box11156_9_gram55_run0 : Option (Grid 12) := box11156_9_gram55_run0Rows.map Grid.ofRows
private theorem box11156_9_gram55_run0_eq : (box11156_9_gram53_right.bind (run row11156Orientation.signs 29 0x32b7b376b685b67372638643b34272613210b8a66194a6848493b6739143b3422170b4a5a6749364326474635463726342637063864365436043)) = box11156_9_gram55_run0 := by decide +kernel

private theorem box11156_9_gram55_run : box11156_9_gram53_right.bind (run row11156Orientation.signs 29 0x32b7b376b685b67372638643b34272613210b8a66194a6848493b6739143b3422170b4a5a6749364326474635463726342637063864365436043) = box11156_9_gram55_run0 :=
  box11156_9_gram55_run0_eq

def box11156_9_gram55 : Tree 12 := .close 29 0x32b7b376b685b67372638643b34272613210b8a66194a6848493b6739143b3422170b4a5a6749364326474635463726342637063864365436043
private theorem box11156_9_gram55_checked : box11156_9_gram55.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram55_run (by decide +kernel)

def box11156_9_gram53 : Tree 12 := .split 5 0x84939243936465434031 3 6 (120056751939688) box11156_9_gram54 box11156_9_gram55
private theorem box11156_9_gram53_checked : box11156_9_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram53_run box11156_9_gram53_left_eq box11156_9_gram53_right_eq box11156_9_gram54_checked box11156_9_gram55_checked

private def box11156_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram52_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031))).map Grid.toRows)
private def box11156_9_gram56_run0 : Option (Grid 12) := box11156_9_gram56_run0Rows.map Grid.ofRows
private theorem box11156_9_gram56_run0_eq : (box11156_9_gram52_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031)) = box11156_9_gram56_run0 := by decide +kernel

private theorem box11156_9_gram56_run : box11156_9_gram52_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031) = box11156_9_gram56_run0 :=
  box11156_9_gram56_run0_eq

def box11156_9_gram56 : Tree 12 := .close 7 0xb2737263b3423240b4a554634031
private theorem box11156_9_gram56_checked : box11156_9_gram56.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram56_run (by decide +kernel)

def box11156_9_gram52 : Tree 12 := .split 0 0x0 3 4 (32910467933367) box11156_9_gram53 box11156_9_gram56
private theorem box11156_9_gram52_checked : box11156_9_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram52_run box11156_9_gram52_left_eq box11156_9_gram52_right_eq box11156_9_gram53_checked box11156_9_gram56_checked

private def box11156_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram51_right.bind (run row11156Orientation.signs 20 0xb183b873b372b321b172b142b1322130321032b772634263b342213032102130b4a5326454638163))).map Grid.toRows)
private def box11156_9_gram57_run0 : Option (Grid 12) := box11156_9_gram57_run0Rows.map Grid.ofRows
private theorem box11156_9_gram57_run0_eq : (box11156_9_gram51_right.bind (run row11156Orientation.signs 20 0xb183b873b372b321b172b142b1322130321032b772634263b342213032102130b4a5326454638163)) = box11156_9_gram57_run0 := by decide +kernel

private theorem box11156_9_gram57_run : box11156_9_gram51_right.bind (run row11156Orientation.signs 20 0xb183b873b372b321b172b142b1322130321032b772634263b342213032102130b4a5326454638163) = box11156_9_gram57_run0 :=
  box11156_9_gram57_run0_eq

def box11156_9_gram57 : Tree 12 := .close 20 0xb183b873b372b321b172b142b1322130321032b772634263b342213032102130b4a5326454638163
private theorem box11156_9_gram57_checked : box11156_9_gram57.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram57_run (by decide +kernel)

def box11156_9_gram51 : Tree 12 := .split 5 0x74323210726321303264 3 6 (126546475801105) box11156_9_gram52 box11156_9_gram57
private theorem box11156_9_gram51_checked : box11156_9_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram51_run box11156_9_gram51_left_eq box11156_9_gram51_right_eq box11156_9_gram52_checked box11156_9_gram57_checked

private def box11156_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram50_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_9_gram58_run0 : Option (Grid 12) := box11156_9_gram58_run0Rows.map Grid.ofRows
private theorem box11156_9_gram58_run0_eq : (box11156_9_gram50_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_9_gram58_run0 := by decide +kernel

private theorem box11156_9_gram58_run : box11156_9_gram50_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_9_gram58_run0 :=
  box11156_9_gram58_run0_eq

def box11156_9_gram58 : Tree 12 := .close 3 0x432032644031
private theorem box11156_9_gram58_checked : box11156_9_gram58.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram58_run (by decide +kernel)

def box11156_9_gram50 : Tree 12 := .split 0 0x0 3 4 (42503529004821) box11156_9_gram51 box11156_9_gram58
private theorem box11156_9_gram50_checked : box11156_9_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram50_run box11156_9_gram50_left_eq box11156_9_gram50_right_eq box11156_9_gram51_checked box11156_9_gram58_checked

private def box11156_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram49_right.bind (run row11156Orientation.signs 32 0xb2a5a254b27372634263a243b3424321423021303210a397a7b5639493643264a793403175212130a3865186b4a5a385436593645364326451835463726381636543534232618631))).map Grid.toRows)
private def box11156_9_gram59_run0 : Option (Grid 12) := box11156_9_gram59_run0Rows.map Grid.ofRows
private theorem box11156_9_gram59_run0_eq : (box11156_9_gram49_right.bind (run row11156Orientation.signs 32 0xb2a5a254b27372634263a243b3424321423021303210a397a7b5639493643264a793403175212130a3865186b4a5a385436593645364326451835463726381636543534232618631)) = box11156_9_gram59_run0 := by decide +kernel

private def box11156_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram59_run0.bind (run row11156Orientation.signs 4 0xb2a5a254b2737263))).map Grid.toRows)
private def box11156_9_gram59_run32 : Option (Grid 12) := box11156_9_gram59_run32Rows.map Grid.ofRows
private theorem box11156_9_gram59_run32_eq : (box11156_9_gram59_run0.bind (run row11156Orientation.signs 4 0xb2a5a254b2737263)) = box11156_9_gram59_run32 := by decide +kernel

private theorem box11156_9_gram59_run : box11156_9_gram49_right.bind (run row11156Orientation.signs 36 0xb2a5a254b27372634263a243b3424321423021303210a397a7b5639493643264a793403175212130a3865186b4a5a385436593645364326451835463726381636543534232618631) = box11156_9_gram59_run32 :=
  run_from_eq row11156Orientation.signs 32 4 0xb2a5a254b27372634263a243b3424321423021303210a397a7b5639493643264a793403175212130a3865186b4a5a385436593645364326451835463726381636543534232618631 box11156_9_gram59_run0_eq (box11156_9_gram59_run32_eq)

def box11156_9_gram59 : Tree 12 := .close 36 0xb2a5a254b27372634263a243b3424321423021303210a397a7b5639493643264a793403175212130a3865186b4a5a385436593645364326451835463726381636543534232618631
private theorem box11156_9_gram59_checked : box11156_9_gram59.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram59_run (by decide +kernel)

def box11156_9_gram49 : Tree 12 := .split 7 0x3210213032107261213063943264 3 6 (139525923523940) box11156_9_gram50 box11156_9_gram59
private theorem box11156_9_gram49_checked : box11156_9_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram49_run box11156_9_gram49_left_eq box11156_9_gram49_right_eq box11156_9_gram50_checked box11156_9_gram59_checked

private def box11156_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram48_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_9_gram60_run0 : Option (Grid 12) := box11156_9_gram60_run0Rows.map Grid.ofRows
private theorem box11156_9_gram60_run0_eq : (box11156_9_gram48_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_9_gram60_run0 := by decide +kernel

private theorem box11156_9_gram60_run : box11156_9_gram48_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_9_gram60_run0 :=
  box11156_9_gram60_run0_eq

def box11156_9_gram60 : Tree 12 := .close 3 0x432032644031
private theorem box11156_9_gram60_checked : box11156_9_gram60.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram60_run (by decide +kernel)

def box11156_9_gram48 : Tree 12 := .split 1 0x4365 3 4 (61689651147729) box11156_9_gram49 box11156_9_gram60
theorem box11156_9_gram48_checked : box11156_9_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram48_run box11156_9_gram48_left_eq box11156_9_gram48_right_eq box11156_9_gram49_checked box11156_9_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
