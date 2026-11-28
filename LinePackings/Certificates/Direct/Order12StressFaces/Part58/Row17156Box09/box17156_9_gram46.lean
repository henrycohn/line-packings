module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box09.Bounds

/-! # Gram checks for row 17156 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_9_gram46_run : box17156_9_gram0_right.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram0_right :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram0_right

private def box17156_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram0_right 0 0 1 2 (80480235433919) false).map Grid.toRows)
private def box17156_9_gram46_left : Option (Grid 12) := box17156_9_gram46_leftRows.map Grid.ofRows
private theorem box17156_9_gram46_left_eq : splitChild? row17156Orientation.signs box17156_9_gram0_right 0 0 1 2 (80480235433919) false = box17156_9_gram46_left := by decide +kernel

private def box17156_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram0_right 0 0 1 2 (80480235433919) true).map Grid.toRows)
private def box17156_9_gram46_right : Option (Grid 12) := box17156_9_gram46_rightRows.map Grid.ofRows
private theorem box17156_9_gram46_right_eq : splitChild? row17156Orientation.signs box17156_9_gram0_right 0 0 1 2 (80480235433919) true = box17156_9_gram46_right := by decide +kernel

private def box17156_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram46_left.bind (run row17156Orientation.signs 2 0x43104021))).map Grid.toRows)
private def box17156_9_gram47_run0 : Option (Grid 12) := box17156_9_gram47_run0Rows.map Grid.ofRows
private theorem box17156_9_gram47_run0_eq : (box17156_9_gram46_left.bind (run row17156Orientation.signs 2 0x43104021)) = box17156_9_gram47_run0 := by decide +kernel

private theorem box17156_9_gram47_run : box17156_9_gram46_left.bind (run row17156Orientation.signs 2 0x43104021) = box17156_9_gram47_run0 :=
  box17156_9_gram47_run0_eq

private def box17156_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram47_run0 0 0 1 6 (-72551732516033) false).map Grid.toRows)
private def box17156_9_gram47_left : Option (Grid 12) := box17156_9_gram47_leftRows.map Grid.ofRows
private theorem box17156_9_gram47_left_eq : splitChild? row17156Orientation.signs box17156_9_gram47_run0 0 0 1 6 (-72551732516033) false = box17156_9_gram47_left := by decide +kernel

private def box17156_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram47_run0 0 0 1 6 (-72551732516033) true).map Grid.toRows)
private def box17156_9_gram47_right : Option (Grid 12) := box17156_9_gram47_rightRows.map Grid.ofRows
private theorem box17156_9_gram47_right_eq : splitChild? row17156Orientation.signs box17156_9_gram47_run0 0 0 1 6 (-72551732516033) true = box17156_9_gram47_right := by decide +kernel

private def box17156_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram47_left.bind (run row17156Orientation.signs 1 0x6310))).map Grid.toRows)
private def box17156_9_gram48_run0 : Option (Grid 12) := box17156_9_gram48_run0Rows.map Grid.ofRows
private theorem box17156_9_gram48_run0_eq : (box17156_9_gram47_left.bind (run row17156Orientation.signs 1 0x6310)) = box17156_9_gram48_run0 := by decide +kernel

private theorem box17156_9_gram48_run : box17156_9_gram47_left.bind (run row17156Orientation.signs 1 0x6310) = box17156_9_gram48_run0 :=
  box17156_9_gram48_run0_eq

private def box17156_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram48_run0 0 0 1 2 (51898821147916) false).map Grid.toRows)
private def box17156_9_gram48_left : Option (Grid 12) := box17156_9_gram48_leftRows.map Grid.ofRows
private theorem box17156_9_gram48_left_eq : splitChild? row17156Orientation.signs box17156_9_gram48_run0 0 0 1 2 (51898821147916) false = box17156_9_gram48_left := by decide +kernel

private def box17156_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram48_run0 0 0 1 2 (51898821147916) true).map Grid.toRows)
private def box17156_9_gram48_right : Option (Grid 12) := box17156_9_gram48_rightRows.map Grid.ofRows
private theorem box17156_9_gram48_right_eq : splitChild? row17156Orientation.signs box17156_9_gram48_run0 0 0 1 2 (51898821147916) true = box17156_9_gram48_right := by decide +kernel

private def box17156_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram48_left.bind (run row17156Orientation.signs 32 0x7062703232616341603143213240613063107094736494634063436132616341603143219460613063107496946332616341603143216130631032616341603143213261634143213210))).map Grid.toRows)
private def box17156_9_gram49_run0 : Option (Grid 12) := box17156_9_gram49_run0Rows.map Grid.ofRows
private theorem box17156_9_gram49_run0_eq : (box17156_9_gram48_left.bind (run row17156Orientation.signs 32 0x7062703232616341603143213240613063107094736494634063436132616341603143219460613063107496946332616341603143216130631032616341603143213261634143213210)) = box17156_9_gram49_run0 := by decide +kernel

private def box17156_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram49_run0.bind (run row17156Orientation.signs 5 0x70627032326163416031))).map Grid.toRows)
private def box17156_9_gram49_run32 : Option (Grid 12) := box17156_9_gram49_run32Rows.map Grid.ofRows
private theorem box17156_9_gram49_run32_eq : (box17156_9_gram49_run0.bind (run row17156Orientation.signs 5 0x70627032326163416031)) = box17156_9_gram49_run32 := by decide +kernel

private theorem box17156_9_gram49_run : box17156_9_gram48_left.bind (run row17156Orientation.signs 37 0x7062703232616341603143213240613063107094736494634063436132616341603143219460613063107496946332616341603143216130631032616341603143213261634143213210) = box17156_9_gram49_run32 :=
  run_from_eq row17156Orientation.signs 32 5 0x7062703232616341603143213240613063107094736494634063436132616341603143219460613063107496946332616341603143216130631032616341603143213261634143213210 box17156_9_gram49_run0_eq (box17156_9_gram49_run32_eq)

def box17156_9_gram49 : Tree 12 := .close 37 0x7062703232616341603143213240613063107094736494634063436132616341603143219460613063107496946332616341603143216130631032616341603143213261634143213210
private theorem box17156_9_gram49_checked : box17156_9_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram49_run (by decide +kernel)

private def box17156_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram48_right.bind (run row17156Orientation.signs 4 0x6341432140213210))).map Grid.toRows)
private def box17156_9_gram50_run0 : Option (Grid 12) := box17156_9_gram50_run0Rows.map Grid.ofRows
private theorem box17156_9_gram50_run0_eq : (box17156_9_gram48_right.bind (run row17156Orientation.signs 4 0x6341432140213210)) = box17156_9_gram50_run0 := by decide +kernel

private theorem box17156_9_gram50_run : box17156_9_gram48_right.bind (run row17156Orientation.signs 4 0x6341432140213210) = box17156_9_gram50_run0 :=
  box17156_9_gram50_run0_eq

private def box17156_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram50_run0 0 0 1 6 (-95040150798001) false).map Grid.toRows)
private def box17156_9_gram50_left : Option (Grid 12) := box17156_9_gram50_leftRows.map Grid.ofRows
private theorem box17156_9_gram50_left_eq : splitChild? row17156Orientation.signs box17156_9_gram50_run0 0 0 1 6 (-95040150798001) false = box17156_9_gram50_left := by decide +kernel

private def box17156_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram50_run0 0 0 1 6 (-95040150798001) true).map Grid.toRows)
private def box17156_9_gram50_right : Option (Grid 12) := box17156_9_gram50_rightRows.map Grid.ofRows
private theorem box17156_9_gram50_right_eq : splitChild? row17156Orientation.signs box17156_9_gram50_run0 0 0 1 6 (-95040150798001) true = box17156_9_gram50_right := by decide +kernel

private def box17156_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram50_left.bind (run row17156Orientation.signs 11 0x7164706474327094736294606310a2764061a6416031))).map Grid.toRows)
private def box17156_9_gram51_run0 : Option (Grid 12) := box17156_9_gram51_run0Rows.map Grid.ofRows
private theorem box17156_9_gram51_run0_eq : (box17156_9_gram50_left.bind (run row17156Orientation.signs 11 0x7164706474327094736294606310a2764061a6416031)) = box17156_9_gram51_run0 := by decide +kernel

private theorem box17156_9_gram51_run : box17156_9_gram50_left.bind (run row17156Orientation.signs 11 0x7164706474327094736294606310a2764061a6416031) = box17156_9_gram51_run0 :=
  box17156_9_gram51_run0_eq

private def box17156_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram51_run0 0 0 1 2 (66189528290917) false).map Grid.toRows)
private def box17156_9_gram51_left : Option (Grid 12) := box17156_9_gram51_leftRows.map Grid.ofRows
private theorem box17156_9_gram51_left_eq : splitChild? row17156Orientation.signs box17156_9_gram51_run0 0 0 1 2 (66189528290917) false = box17156_9_gram51_left := by decide +kernel

private def box17156_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram51_run0 0 0 1 2 (66189528290917) true).map Grid.toRows)
private def box17156_9_gram51_right : Option (Grid 12) := box17156_9_gram51_rightRows.map Grid.ofRows
private theorem box17156_9_gram51_right_eq : splitChild? row17156Orientation.signs box17156_9_gram51_run0 0 0 1 2 (66189528290917) true = box17156_9_gram51_right := by decide +kernel

private def box17156_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram51_left.bind (run row17156Orientation.signs 3 0x643163214321))).map Grid.toRows)
private def box17156_9_gram52_run0 : Option (Grid 12) := box17156_9_gram52_run0Rows.map Grid.ofRows
private theorem box17156_9_gram52_run0_eq : (box17156_9_gram51_left.bind (run row17156Orientation.signs 3 0x643163214321)) = box17156_9_gram52_run0 := by decide +kernel

private theorem box17156_9_gram52_run : box17156_9_gram51_left.bind (run row17156Orientation.signs 3 0x643163214321) = box17156_9_gram52_run0 :=
  box17156_9_gram52_run0_eq

def box17156_9_gram52 : Tree 12 := .close 3 0x643163214321
private theorem box17156_9_gram52_checked : box17156_9_gram52.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram52_run (by decide +kernel)

private def box17156_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram51_right.bind (run row17156Orientation.signs 32 0x532151a75187a16453a2a3827162813287a182a1a671a571a271a5217120a5b882b5b2a4a1647164a67270628571a271ba617421a32171205197b1a6a164716470649163b243a6727432513287a1a27173214321402171203210))).map Grid.toRows)
private def box17156_9_gram53_run0 : Option (Grid 12) := box17156_9_gram53_run0Rows.map Grid.ofRows
private theorem box17156_9_gram53_run0_eq : (box17156_9_gram51_right.bind (run row17156Orientation.signs 32 0x532151a75187a16453a2a3827162813287a182a1a671a571a271a5217120a5b882b5b2a4a1647164a67270628571a271ba617421a32171205197b1a6a164716470649163b243a6727432513287a1a27173214321402171203210)) = box17156_9_gram53_run0 := by decide +kernel

private def box17156_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram53_run0.bind (run row17156Orientation.signs 13 0x532151a75187a16453a2a3827162813287a182a1a671a571a271))).map Grid.toRows)
private def box17156_9_gram53_run32 : Option (Grid 12) := box17156_9_gram53_run32Rows.map Grid.ofRows
private theorem box17156_9_gram53_run32_eq : (box17156_9_gram53_run0.bind (run row17156Orientation.signs 13 0x532151a75187a16453a2a3827162813287a182a1a671a571a271)) = box17156_9_gram53_run32 := by decide +kernel

private theorem box17156_9_gram53_run : box17156_9_gram51_right.bind (run row17156Orientation.signs 45 0x532151a75187a16453a2a3827162813287a182a1a671a571a271a5217120a5b882b5b2a4a1647164a67270628571a271ba617421a32171205197b1a6a164716470649163b243a6727432513287a1a27173214321402171203210) = box17156_9_gram53_run32 :=
  run_from_eq row17156Orientation.signs 32 13 0x532151a75187a16453a2a3827162813287a182a1a671a571a271a5217120a5b882b5b2a4a1647164a67270628571a271ba617421a32171205197b1a6a164716470649163b243a6727432513287a1a27173214321402171203210 box17156_9_gram53_run0_eq (box17156_9_gram53_run32_eq)

def box17156_9_gram53 : Tree 12 := .close 45 0x532151a75187a16453a2a3827162813287a182a1a671a571a271a5217120a5b882b5b2a4a1647164a67270628571a271ba617421a32171205197b1a6a164716470649163b243a6727432513287a1a27173214321402171203210
private theorem box17156_9_gram53_checked : box17156_9_gram53.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram53_run (by decide +kernel)

def box17156_9_gram51 : Tree 12 := .split 11 0x7164706474327094736294606310a2764061a6416031 1 2 (66189528290917) box17156_9_gram52 box17156_9_gram53
private theorem box17156_9_gram51_checked : box17156_9_gram51.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram51_run box17156_9_gram51_left_eq box17156_9_gram51_right_eq box17156_9_gram52_checked box17156_9_gram53_checked

private def box17156_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram50_right.bind (run row17156Orientation.signs 2 0x64316321))).map Grid.toRows)
private def box17156_9_gram54_run0 : Option (Grid 12) := box17156_9_gram54_run0Rows.map Grid.ofRows
private theorem box17156_9_gram54_run0_eq : (box17156_9_gram50_right.bind (run row17156Orientation.signs 2 0x64316321)) = box17156_9_gram54_run0 := by decide +kernel

private theorem box17156_9_gram54_run : box17156_9_gram50_right.bind (run row17156Orientation.signs 2 0x64316321) = box17156_9_gram54_run0 :=
  box17156_9_gram54_run0_eq

def box17156_9_gram54 : Tree 12 := .close 2 0x64316321
private theorem box17156_9_gram54_checked : box17156_9_gram54.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram54_run (by decide +kernel)

def box17156_9_gram50 : Tree 12 := .split 4 0x6341432140213210 1 6 (-95040150798001) box17156_9_gram51 box17156_9_gram54
private theorem box17156_9_gram50_checked : box17156_9_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram50_run box17156_9_gram50_left_eq box17156_9_gram50_right_eq box17156_9_gram51_checked box17156_9_gram54_checked

def box17156_9_gram48 : Tree 12 := .split 1 0x6310 1 2 (51898821147916) box17156_9_gram49 box17156_9_gram50
private theorem box17156_9_gram48_checked : box17156_9_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram48_run box17156_9_gram48_left_eq box17156_9_gram48_right_eq box17156_9_gram49_checked box17156_9_gram50_checked

private def box17156_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram47_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_9_gram55_run0 : Option (Grid 12) := box17156_9_gram55_run0Rows.map Grid.ofRows
private theorem box17156_9_gram55_run0_eq : (box17156_9_gram47_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_9_gram55_run0 := by decide +kernel

private theorem box17156_9_gram55_run : box17156_9_gram47_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_9_gram55_run0 :=
  box17156_9_gram55_run0_eq

def box17156_9_gram55 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_9_gram55_checked : box17156_9_gram55.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram55_run (by decide +kernel)

def box17156_9_gram47 : Tree 12 := .split 2 0x43104021 1 6 (-72551732516033) box17156_9_gram48 box17156_9_gram55
private theorem box17156_9_gram47_checked : box17156_9_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram47_run box17156_9_gram47_left_eq box17156_9_gram47_right_eq box17156_9_gram48_checked box17156_9_gram55_checked

private def box17156_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram46_right.bind (run row17156Orientation.signs 14 0x43212130321021303210213032102130321021303210213051203210))).map Grid.toRows)
private def box17156_9_gram56_run0 : Option (Grid 12) := box17156_9_gram56_run0Rows.map Grid.ofRows
private theorem box17156_9_gram56_run0_eq : (box17156_9_gram46_right.bind (run row17156Orientation.signs 14 0x43212130321021303210213032102130321021303210213051203210)) = box17156_9_gram56_run0 := by decide +kernel

private theorem box17156_9_gram56_run : box17156_9_gram46_right.bind (run row17156Orientation.signs 14 0x43212130321021303210213032102130321021303210213051203210) = box17156_9_gram56_run0 :=
  box17156_9_gram56_run0_eq

private def box17156_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram56_run0 0 0 1 6 (-72551732516033) false).map Grid.toRows)
private def box17156_9_gram56_left : Option (Grid 12) := box17156_9_gram56_leftRows.map Grid.ofRows
private theorem box17156_9_gram56_left_eq : splitChild? row17156Orientation.signs box17156_9_gram56_run0 0 0 1 6 (-72551732516033) false = box17156_9_gram56_left := by decide +kernel

private def box17156_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram56_run0 0 0 1 6 (-72551732516033) true).map Grid.toRows)
private def box17156_9_gram56_right : Option (Grid 12) := box17156_9_gram56_rightRows.map Grid.ofRows
private theorem box17156_9_gram56_right_eq : splitChild? row17156Orientation.signs box17156_9_gram56_run0 0 0 1 6 (-72551732516033) true = box17156_9_gram56_right := by decide +kernel

private def box17156_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram56_left.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_9_gram57_run0 : Option (Grid 12) := box17156_9_gram57_run0Rows.map Grid.ofRows
private theorem box17156_9_gram57_run0_eq : (box17156_9_gram56_left.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_9_gram57_run0 := by decide +kernel

private theorem box17156_9_gram57_run : box17156_9_gram56_left.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_9_gram57_run0 :=
  box17156_9_gram57_run0_eq

private def box17156_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram57_run0 0 0 1 6 (-95040150798001) false).map Grid.toRows)
private def box17156_9_gram57_left : Option (Grid 12) := box17156_9_gram57_leftRows.map Grid.ofRows
private theorem box17156_9_gram57_left_eq : splitChild? row17156Orientation.signs box17156_9_gram57_run0 0 0 1 6 (-95040150798001) false = box17156_9_gram57_left := by decide +kernel

private def box17156_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram57_run0 0 0 1 6 (-95040150798001) true).map Grid.toRows)
private def box17156_9_gram57_right : Option (Grid 12) := box17156_9_gram57_rightRows.map Grid.ofRows
private theorem box17156_9_gram57_right_eq : splitChild? row17156Orientation.signs box17156_9_gram57_run0 0 0 1 6 (-95040150798001) true = box17156_9_gram57_right := by decide +kernel

private def box17156_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram57_left.bind (run row17156Orientation.signs 10 0xa032a276a672a276a672a276a672a276a672a641))).map Grid.toRows)
private def box17156_9_gram58_run0 : Option (Grid 12) := box17156_9_gram58_run0Rows.map Grid.ofRows
private theorem box17156_9_gram58_run0_eq : (box17156_9_gram57_left.bind (run row17156Orientation.signs 10 0xa032a276a672a276a672a276a672a276a672a641)) = box17156_9_gram58_run0 := by decide +kernel

private theorem box17156_9_gram58_run : box17156_9_gram57_left.bind (run row17156Orientation.signs 10 0xa032a276a672a276a672a276a672a276a672a641) = box17156_9_gram58_run0 :=
  box17156_9_gram58_run0_eq

private def box17156_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram58_run0 0 0 1 2 (92578817475800) false).map Grid.toRows)
private def box17156_9_gram58_left : Option (Grid 12) := box17156_9_gram58_leftRows.map Grid.ofRows
private theorem box17156_9_gram58_left_eq : splitChild? row17156Orientation.signs box17156_9_gram58_run0 0 0 1 2 (92578817475800) false = box17156_9_gram58_left := by decide +kernel

private def box17156_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram58_run0 0 0 1 2 (92578817475800) true).map Grid.toRows)
private def box17156_9_gram58_right : Option (Grid 12) := box17156_9_gram58_rightRows.map Grid.ofRows
private theorem box17156_9_gram58_right_eq : splitChild? row17156Orientation.signs box17156_9_gram58_run0 0 0 1 2 (92578817475800) true = box17156_9_gram58_right := by decide +kernel

private def box17156_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram58_left.bind (run row17156Orientation.signs 32 0xa296a295a97592a3a983a283a38282a19871a521a321a960a5b8518782b5b2a4a0646072a6718571a271ba61a02170217120a964a1647164703287a1a671a27174217321946074207320712071647064b243743251324321402173203210))).map Grid.toRows)
private def box17156_9_gram59_run0 : Option (Grid 12) := box17156_9_gram59_run0Rows.map Grid.ofRows
private theorem box17156_9_gram59_run0_eq : (box17156_9_gram58_left.bind (run row17156Orientation.signs 32 0xa296a295a97592a3a983a283a38282a19871a521a321a960a5b8518782b5b2a4a0646072a6718571a271ba61a02170217120a964a1647164703287a1a671a27174217321946074207320712071647064b243743251324321402173203210)) = box17156_9_gram59_run0 := by decide +kernel

private def box17156_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram59_run0.bind (run row17156Orientation.signs 15 0xa296a295a97592a3a983a283a38282a19871a521a321a960a5b8518782b5))).map Grid.toRows)
private def box17156_9_gram59_run32 : Option (Grid 12) := box17156_9_gram59_run32Rows.map Grid.ofRows
private theorem box17156_9_gram59_run32_eq : (box17156_9_gram59_run0.bind (run row17156Orientation.signs 15 0xa296a295a97592a3a983a283a38282a19871a521a321a960a5b8518782b5)) = box17156_9_gram59_run32 := by decide +kernel

private theorem box17156_9_gram59_run : box17156_9_gram58_left.bind (run row17156Orientation.signs 47 0xa296a295a97592a3a983a283a38282a19871a521a321a960a5b8518782b5b2a4a0646072a6718571a271ba61a02170217120a964a1647164703287a1a671a27174217321946074207320712071647064b243743251324321402173203210) = box17156_9_gram59_run32 :=
  run_from_eq row17156Orientation.signs 32 15 0xa296a295a97592a3a983a283a38282a19871a521a321a960a5b8518782b5b2a4a0646072a6718571a271ba61a02170217120a964a1647164703287a1a671a27174217321946074207320712071647064b243743251324321402173203210 box17156_9_gram59_run0_eq (box17156_9_gram59_run32_eq)

def box17156_9_gram59 : Tree 12 := .close 47 0xa296a295a97592a3a983a283a38282a19871a521a321a960a5b8518782b5b2a4a0646072a6718571a271ba61a02170217120a964a1647164703287a1a671a27174217321946074207320712071647064b243743251324321402173203210
private theorem box17156_9_gram59_checked : box17156_9_gram59.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram59_run (by decide +kernel)

private def box17156_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram58_right.bind (run row17156Orientation.signs 32 0x659353a2657275a165a1a671a271a521a32163b9a5b8b3a85197918751877186b975b7a4a1648693819391636372534287a19871a67186718571a271ba617461a3217321b9607120321051979187b0a6a1647164a06491636372b042a04287a186a1a671a2717321702121307420732071203210716470648632743282a18231432140212130732063203210))).map Grid.toRows)
private def box17156_9_gram60_run0 : Option (Grid 12) := box17156_9_gram60_run0Rows.map Grid.ofRows
private theorem box17156_9_gram60_run0_eq : (box17156_9_gram58_right.bind (run row17156Orientation.signs 32 0x659353a2657275a165a1a671a271a521a32163b9a5b8b3a85197918751877186b975b7a4a1648693819391636372534287a19871a67186718571a271ba617461a3217321b9607120321051979187b0a6a1647164a06491636372b042a04287a186a1a671a2717321702121307420732071203210716470648632743282a18231432140212130732063203210)) = box17156_9_gram60_run0 := by decide +kernel

private def box17156_9_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram60_run0.bind (run row17156Orientation.signs 32 0x659353a2657275a165a1a671a271a521a32163b9a5b8b3a85197918751877186b975b7a4a1648693819391636372534287a19871a67186718571a271ba617461a3217321b960712032105197))).map Grid.toRows)
private def box17156_9_gram60_run32 : Option (Grid 12) := box17156_9_gram60_run32Rows.map Grid.ofRows
private theorem box17156_9_gram60_run32_eq : (box17156_9_gram60_run0.bind (run row17156Orientation.signs 32 0x659353a2657275a165a1a671a271a521a32163b9a5b8b3a85197918751877186b975b7a4a1648693819391636372534287a19871a67186718571a271ba617461a3217321b960712032105197)) = box17156_9_gram60_run32 := by decide +kernel

private def box17156_9_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram60_run32.bind (run row17156Orientation.signs 6 0x659353a2657275a165a1a671))).map Grid.toRows)
private def box17156_9_gram60_run64 : Option (Grid 12) := box17156_9_gram60_run64Rows.map Grid.ofRows
private theorem box17156_9_gram60_run64_eq : (box17156_9_gram60_run32.bind (run row17156Orientation.signs 6 0x659353a2657275a165a1a671)) = box17156_9_gram60_run64 := by decide +kernel

private theorem box17156_9_gram60_run : box17156_9_gram58_right.bind (run row17156Orientation.signs 70 0x659353a2657275a165a1a671a271a521a32163b9a5b8b3a85197918751877186b975b7a4a1648693819391636372534287a19871a67186718571a271ba617461a3217321b9607120321051979187b0a6a1647164a06491636372b042a04287a186a1a671a2717321702121307420732071203210716470648632743282a18231432140212130732063203210) = box17156_9_gram60_run64 :=
  run_from_eq row17156Orientation.signs 32 38 0x659353a2657275a165a1a671a271a521a32163b9a5b8b3a85197918751877186b975b7a4a1648693819391636372534287a19871a67186718571a271ba617461a3217321b9607120321051979187b0a6a1647164a06491636372b042a04287a186a1a671a2717321702121307420732071203210716470648632743282a18231432140212130732063203210 box17156_9_gram60_run0_eq (run_from_eq row17156Orientation.signs 32 6 0x659353a2657275a165a1a671a271a521a32163b9a5b8b3a85197918751877186b975b7a4a1648693819391636372534287a19871a67186718571a271ba617461a3217321b960712032105197 box17156_9_gram60_run32_eq (box17156_9_gram60_run64_eq))

def box17156_9_gram60 : Tree 12 := .close 70 0x659353a2657275a165a1a671a271a521a32163b9a5b8b3a85197918751877186b975b7a4a1648693819391636372534287a19871a67186718571a271ba617461a3217321b9607120321051979187b0a6a1647164a06491636372b042a04287a186a1a671a2717321702121307420732071203210716470648632743282a18231432140212130732063203210
private theorem box17156_9_gram60_checked : box17156_9_gram60.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram60_run (by decide +kernel)

def box17156_9_gram58 : Tree 12 := .split 10 0xa032a276a672a276a672a276a672a276a672a641 1 2 (92578817475800) box17156_9_gram59 box17156_9_gram60
private theorem box17156_9_gram58_checked : box17156_9_gram58.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram58_run box17156_9_gram58_left_eq box17156_9_gram58_right_eq box17156_9_gram59_checked box17156_9_gram60_checked

private def box17156_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram57_right.bind (run row17156Orientation.signs 19 0x10b8b1a4a164a671ba617120a16471647064a67274324031a276b164a67273624361a6416310))).map Grid.toRows)
private def box17156_9_gram61_run0 : Option (Grid 12) := box17156_9_gram61_run0Rows.map Grid.ofRows
private theorem box17156_9_gram61_run0_eq : (box17156_9_gram57_right.bind (run row17156Orientation.signs 19 0x10b8b1a4a164a671ba617120a16471647064a67274324031a276b164a67273624361a6416310)) = box17156_9_gram61_run0 := by decide +kernel

private theorem box17156_9_gram61_run : box17156_9_gram57_right.bind (run row17156Orientation.signs 19 0x10b8b1a4a164a671ba617120a16471647064a67274324031a276b164a67273624361a6416310) = box17156_9_gram61_run0 :=
  box17156_9_gram61_run0_eq

def box17156_9_gram61 : Tree 12 := .close 19 0x10b8b1a4a164a671ba617120a16471647064a67274324031a276b164a67273624361a6416310
private theorem box17156_9_gram61_checked : box17156_9_gram61.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram61_run (by decide +kernel)

def box17156_9_gram57 : Tree 12 := .split 2 0xa276a641 1 6 (-95040150798001) box17156_9_gram58 box17156_9_gram61
private theorem box17156_9_gram57_checked : box17156_9_gram57.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram57_run box17156_9_gram57_left_eq box17156_9_gram57_right_eq box17156_9_gram58_checked box17156_9_gram61_checked

private def box17156_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram56_right.bind (run row17156Orientation.signs 4 0x1032326163416310))).map Grid.toRows)
private def box17156_9_gram62_run0 : Option (Grid 12) := box17156_9_gram62_run0Rows.map Grid.ofRows
private theorem box17156_9_gram62_run0_eq : (box17156_9_gram56_right.bind (run row17156Orientation.signs 4 0x1032326163416310)) = box17156_9_gram62_run0 := by decide +kernel

private theorem box17156_9_gram62_run : box17156_9_gram56_right.bind (run row17156Orientation.signs 4 0x1032326163416310) = box17156_9_gram62_run0 :=
  box17156_9_gram62_run0_eq

def box17156_9_gram62 : Tree 12 := .close 4 0x1032326163416310
private theorem box17156_9_gram62_checked : box17156_9_gram62.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram62_run (by decide +kernel)

def box17156_9_gram56 : Tree 12 := .split 14 0x43212130321021303210213032102130321021303210213051203210 1 6 (-72551732516033) box17156_9_gram57 box17156_9_gram62
private theorem box17156_9_gram56_checked : box17156_9_gram56.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram56_run box17156_9_gram56_left_eq box17156_9_gram56_right_eq box17156_9_gram57_checked box17156_9_gram62_checked

def box17156_9_gram46 : Tree 12 := .split 0 0x0 1 2 (80480235433919) box17156_9_gram47 box17156_9_gram56
theorem box17156_9_gram46_checked : box17156_9_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram46_run box17156_9_gram46_left_eq box17156_9_gram46_right_eq box17156_9_gram47_checked box17156_9_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
