module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box10.Bounds

/-! # Gram checks for row 17156 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_10_gram48_run : box17156_10_gram0_right.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram0_right :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram0_right

private def box17156_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram0_right 0 0 1 2 (80900397915429) false).map Grid.toRows)
private def box17156_10_gram48_left : Option (Grid 12) := box17156_10_gram48_leftRows.map Grid.ofRows
private theorem box17156_10_gram48_left_eq : splitChild? row17156Orientation.signs box17156_10_gram0_right 0 0 1 2 (80900397915429) false = box17156_10_gram48_left := by decide +kernel

private def box17156_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram0_right 0 0 1 2 (80900397915429) true).map Grid.toRows)
private def box17156_10_gram48_right : Option (Grid 12) := box17156_10_gram48_rightRows.map Grid.ofRows
private theorem box17156_10_gram48_right_eq : splitChild? row17156Orientation.signs box17156_10_gram0_right 0 0 1 2 (80900397915429) true = box17156_10_gram48_right := by decide +kernel

private def box17156_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram48_left.bind (run row17156Orientation.signs 2 0x43104021))).map Grid.toRows)
private def box17156_10_gram49_run0 : Option (Grid 12) := box17156_10_gram49_run0Rows.map Grid.ofRows
private theorem box17156_10_gram49_run0_eq : (box17156_10_gram48_left.bind (run row17156Orientation.signs 2 0x43104021)) = box17156_10_gram49_run0 := by decide +kernel

private theorem box17156_10_gram49_run : box17156_10_gram48_left.bind (run row17156Orientation.signs 2 0x43104021) = box17156_10_gram49_run0 :=
  box17156_10_gram49_run0_eq

private def box17156_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram49_run0 0 0 1 6 (-73411554828950) false).map Grid.toRows)
private def box17156_10_gram49_left : Option (Grid 12) := box17156_10_gram49_leftRows.map Grid.ofRows
private theorem box17156_10_gram49_left_eq : splitChild? row17156Orientation.signs box17156_10_gram49_run0 0 0 1 6 (-73411554828950) false = box17156_10_gram49_left := by decide +kernel

private def box17156_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram49_run0 0 0 1 6 (-73411554828950) true).map Grid.toRows)
private def box17156_10_gram49_right : Option (Grid 12) := box17156_10_gram49_rightRows.map Grid.ofRows
private theorem box17156_10_gram49_right_eq : splitChild? row17156Orientation.signs box17156_10_gram49_run0 0 0 1 6 (-73411554828950) true = box17156_10_gram49_right := by decide +kernel

private def box17156_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram49_left.bind (run row17156Orientation.signs 1 0x6310))).map Grid.toRows)
private def box17156_10_gram50_run0 : Option (Grid 12) := box17156_10_gram50_run0Rows.map Grid.ofRows
private theorem box17156_10_gram50_run0_eq : (box17156_10_gram49_left.bind (run row17156Orientation.signs 1 0x6310)) = box17156_10_gram50_run0 := by decide +kernel

private theorem box17156_10_gram50_run : box17156_10_gram49_left.bind (run row17156Orientation.signs 1 0x6310) = box17156_10_gram50_run0 :=
  box17156_10_gram50_run0_eq

private def box17156_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram50_run0 0 0 1 2 (52653058389839) false).map Grid.toRows)
private def box17156_10_gram50_left : Option (Grid 12) := box17156_10_gram50_leftRows.map Grid.ofRows
private theorem box17156_10_gram50_left_eq : splitChild? row17156Orientation.signs box17156_10_gram50_run0 0 0 1 2 (52653058389839) false = box17156_10_gram50_left := by decide +kernel

private def box17156_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram50_run0 0 0 1 2 (52653058389839) true).map Grid.toRows)
private def box17156_10_gram50_right : Option (Grid 12) := box17156_10_gram50_rightRows.map Grid.ofRows
private theorem box17156_10_gram50_right_eq : splitChild? row17156Orientation.signs box17156_10_gram50_run0 0 0 1 2 (52653058389839) true = box17156_10_gram50_right := by decide +kernel

private def box17156_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram50_left.bind (run row17156Orientation.signs 19 0x62a7a621a276a671716271647496946363414321631032616341603143213261634143213210))).map Grid.toRows)
private def box17156_10_gram51_run0 : Option (Grid 12) := box17156_10_gram51_run0Rows.map Grid.ofRows
private theorem box17156_10_gram51_run0_eq : (box17156_10_gram50_left.bind (run row17156Orientation.signs 19 0x62a7a621a276a671716271647496946363414321631032616341603143213261634143213210)) = box17156_10_gram51_run0 := by decide +kernel

private theorem box17156_10_gram51_run : box17156_10_gram50_left.bind (run row17156Orientation.signs 19 0x62a7a621a276a671716271647496946363414321631032616341603143213261634143213210) = box17156_10_gram51_run0 :=
  box17156_10_gram51_run0_eq

def box17156_10_gram51 : Tree 12 := .close 19 0x62a7a621a276a671716271647496946363414321631032616341603143213261634143213210
private theorem box17156_10_gram51_checked : box17156_10_gram51.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram51_run (by decide +kernel)

private def box17156_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram50_right.bind (run row17156Orientation.signs 3 0x634143213210))).map Grid.toRows)
private def box17156_10_gram52_run0 : Option (Grid 12) := box17156_10_gram52_run0Rows.map Grid.ofRows
private theorem box17156_10_gram52_run0_eq : (box17156_10_gram50_right.bind (run row17156Orientation.signs 3 0x634143213210)) = box17156_10_gram52_run0 := by decide +kernel

private theorem box17156_10_gram52_run : box17156_10_gram50_right.bind (run row17156Orientation.signs 3 0x634143213210) = box17156_10_gram52_run0 :=
  box17156_10_gram52_run0_eq

private def box17156_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram52_run0 0 0 1 6 (-95818242043254) false).map Grid.toRows)
private def box17156_10_gram52_left : Option (Grid 12) := box17156_10_gram52_leftRows.map Grid.ofRows
private theorem box17156_10_gram52_left_eq : splitChild? row17156Orientation.signs box17156_10_gram52_run0 0 0 1 6 (-95818242043254) false = box17156_10_gram52_left := by decide +kernel

private def box17156_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram52_run0 0 0 1 6 (-95818242043254) true).map Grid.toRows)
private def box17156_10_gram52_right : Option (Grid 12) := box17156_10_gram52_rightRows.map Grid.ofRows
private theorem box17156_10_gram52_right_eq : splitChild? row17156Orientation.signs box17156_10_gram52_run0 0 0 1 6 (-95818242043254) true = box17156_10_gram52_right := by decide +kernel

private def box17156_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram52_left.bind (run row17156Orientation.signs 3 0x6310a6416031))).map Grid.toRows)
private def box17156_10_gram53_run0 : Option (Grid 12) := box17156_10_gram53_run0Rows.map Grid.ofRows
private theorem box17156_10_gram53_run0_eq : (box17156_10_gram52_left.bind (run row17156Orientation.signs 3 0x6310a6416031)) = box17156_10_gram53_run0 := by decide +kernel

private theorem box17156_10_gram53_run : box17156_10_gram52_left.bind (run row17156Orientation.signs 3 0x6310a6416031) = box17156_10_gram53_run0 :=
  box17156_10_gram53_run0_eq

private def box17156_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram53_run0 0 0 1 2 (66776728152634) false).map Grid.toRows)
private def box17156_10_gram53_left : Option (Grid 12) := box17156_10_gram53_leftRows.map Grid.ofRows
private theorem box17156_10_gram53_left_eq : splitChild? row17156Orientation.signs box17156_10_gram53_run0 0 0 1 2 (66776728152634) false = box17156_10_gram53_left := by decide +kernel

private def box17156_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram53_run0 0 0 1 2 (66776728152634) true).map Grid.toRows)
private def box17156_10_gram53_right : Option (Grid 12) := box17156_10_gram53_rightRows.map Grid.ofRows
private theorem box17156_10_gram53_right_eq : splitChild? row17156Orientation.signs box17156_10_gram53_run0 0 0 1 2 (66776728152634) true = box17156_10_gram53_right := by decide +kernel

private def box17156_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram53_left.bind (run row17156Orientation.signs 4 0x1032326163414321))).map Grid.toRows)
private def box17156_10_gram54_run0 : Option (Grid 12) := box17156_10_gram54_run0Rows.map Grid.ofRows
private theorem box17156_10_gram54_run0_eq : (box17156_10_gram53_left.bind (run row17156Orientation.signs 4 0x1032326163414321)) = box17156_10_gram54_run0 := by decide +kernel

private theorem box17156_10_gram54_run : box17156_10_gram53_left.bind (run row17156Orientation.signs 4 0x1032326163414321) = box17156_10_gram54_run0 :=
  box17156_10_gram54_run0_eq

def box17156_10_gram54 : Tree 12 := .close 4 0x1032326163414321
private theorem box17156_10_gram54_checked : box17156_10_gram54.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram54_run (by decide +kernel)

private def box17156_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram53_right.bind (run row17156Orientation.signs 32 0xa672a281a690a09782b5b2a3a983a283b24343a2a382813282a19871a2718521a321a960b3a882b5b2a4a1647164a67282a18571a271ba61a6417421a321a021a16471648273a04287a1a671a27174217120a9647164a67274327032a271732194607120a2767364716470649163b24373627052514274325132a032503263414321402173203210))).map Grid.toRows)
private def box17156_10_gram55_run0 : Option (Grid 12) := box17156_10_gram55_run0Rows.map Grid.ofRows
private theorem box17156_10_gram55_run0_eq : (box17156_10_gram53_right.bind (run row17156Orientation.signs 32 0xa672a281a690a09782b5b2a3a983a283b24343a2a382813282a19871a2718521a321a960b3a882b5b2a4a1647164a67282a18571a271ba61a6417421a321a021a16471648273a04287a1a671a27174217120a9647164a67274327032a271732194607120a2767364716470649163b24373627052514274325132a032503263414321402173203210)) = box17156_10_gram55_run0 := by decide +kernel

private def box17156_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram55_run0.bind (run row17156Orientation.signs 32 0xa672a281a690a09782b5b2a3a983a283b24343a2a382813282a19871a2718521a321a960b3a882b5b2a4a1647164a67282a18571a271ba61a6417421a321a021a16471648273a042))).map Grid.toRows)
private def box17156_10_gram55_run32 : Option (Grid 12) := box17156_10_gram55_run32Rows.map Grid.ofRows
private theorem box17156_10_gram55_run32_eq : (box17156_10_gram55_run0.bind (run row17156Orientation.signs 32 0xa672a281a690a09782b5b2a3a983a283b24343a2a382813282a19871a2718521a321a960b3a882b5b2a4a1647164a67282a18571a271ba61a6417421a321a021a16471648273a042)) = box17156_10_gram55_run32 := by decide +kernel

private def box17156_10_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram55_run32.bind (run row17156Orientation.signs 4 0xa672a281a690a097))).map Grid.toRows)
private def box17156_10_gram55_run64 : Option (Grid 12) := box17156_10_gram55_run64Rows.map Grid.ofRows
private theorem box17156_10_gram55_run64_eq : (box17156_10_gram55_run32.bind (run row17156Orientation.signs 4 0xa672a281a690a097)) = box17156_10_gram55_run64 := by decide +kernel

private theorem box17156_10_gram55_run : box17156_10_gram53_right.bind (run row17156Orientation.signs 68 0xa672a281a690a09782b5b2a3a983a283b24343a2a382813282a19871a2718521a321a960b3a882b5b2a4a1647164a67282a18571a271ba61a6417421a321a021a16471648273a04287a1a671a27174217120a9647164a67274327032a271732194607120a2767364716470649163b24373627052514274325132a032503263414321402173203210) = box17156_10_gram55_run64 :=
  run_from_eq row17156Orientation.signs 32 36 0xa672a281a690a09782b5b2a3a983a283b24343a2a382813282a19871a2718521a321a960b3a882b5b2a4a1647164a67282a18571a271ba61a6417421a321a021a16471648273a04287a1a671a27174217120a9647164a67274327032a271732194607120a2767364716470649163b24373627052514274325132a032503263414321402173203210 box17156_10_gram55_run0_eq (run_from_eq row17156Orientation.signs 32 4 0xa672a281a690a09782b5b2a3a983a283b24343a2a382813282a19871a2718521a321a960b3a882b5b2a4a1647164a67282a18571a271ba61a6417421a321a021a16471648273a042 box17156_10_gram55_run32_eq (box17156_10_gram55_run64_eq))

def box17156_10_gram55 : Tree 12 := .close 68 0xa672a281a690a09782b5b2a3a983a283b24343a2a382813282a19871a2718521a321a960b3a882b5b2a4a1647164a67282a18571a271ba61a6417421a321a021a16471648273a04287a1a671a27174217120a9647164a67274327032a271732194607120a2767364716470649163b24373627052514274325132a032503263414321402173203210
private theorem box17156_10_gram55_checked : box17156_10_gram55.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram55_run (by decide +kernel)

def box17156_10_gram53 : Tree 12 := .split 3 0x6310a6416031 1 2 (66776728152634) box17156_10_gram54 box17156_10_gram55
private theorem box17156_10_gram53_checked : box17156_10_gram53.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram53_run box17156_10_gram53_left_eq box17156_10_gram53_right_eq box17156_10_gram54_checked box17156_10_gram55_checked

private def box17156_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram52_right.bind (run row17156Orientation.signs 2 0x64316321))).map Grid.toRows)
private def box17156_10_gram56_run0 : Option (Grid 12) := box17156_10_gram56_run0Rows.map Grid.ofRows
private theorem box17156_10_gram56_run0_eq : (box17156_10_gram52_right.bind (run row17156Orientation.signs 2 0x64316321)) = box17156_10_gram56_run0 := by decide +kernel

private theorem box17156_10_gram56_run : box17156_10_gram52_right.bind (run row17156Orientation.signs 2 0x64316321) = box17156_10_gram56_run0 :=
  box17156_10_gram56_run0_eq

def box17156_10_gram56 : Tree 12 := .close 2 0x64316321
private theorem box17156_10_gram56_checked : box17156_10_gram56.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram56_run (by decide +kernel)

def box17156_10_gram52 : Tree 12 := .split 3 0x634143213210 1 6 (-95818242043254) box17156_10_gram53 box17156_10_gram56
private theorem box17156_10_gram52_checked : box17156_10_gram52.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram52_run box17156_10_gram52_left_eq box17156_10_gram52_right_eq box17156_10_gram53_checked box17156_10_gram56_checked

def box17156_10_gram50 : Tree 12 := .split 1 0x6310 1 2 (52653058389839) box17156_10_gram51 box17156_10_gram52
private theorem box17156_10_gram50_checked : box17156_10_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram50_run box17156_10_gram50_left_eq box17156_10_gram50_right_eq box17156_10_gram51_checked box17156_10_gram52_checked

private def box17156_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram49_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_10_gram57_run0 : Option (Grid 12) := box17156_10_gram57_run0Rows.map Grid.ofRows
private theorem box17156_10_gram57_run0_eq : (box17156_10_gram49_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_10_gram57_run0 := by decide +kernel

private theorem box17156_10_gram57_run : box17156_10_gram49_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_10_gram57_run0 :=
  box17156_10_gram57_run0_eq

def box17156_10_gram57 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_10_gram57_checked : box17156_10_gram57.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram57_run (by decide +kernel)

def box17156_10_gram49 : Tree 12 := .split 2 0x43104021 1 6 (-73411554828950) box17156_10_gram50 box17156_10_gram57
private theorem box17156_10_gram49_checked : box17156_10_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram49_run box17156_10_gram49_left_eq box17156_10_gram49_right_eq box17156_10_gram50_checked box17156_10_gram57_checked

private def box17156_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram48_right.bind (run row17156Orientation.signs 12 0x432194602130321040212130321021303210213051203210))).map Grid.toRows)
private def box17156_10_gram58_run0 : Option (Grid 12) := box17156_10_gram58_run0Rows.map Grid.ofRows
private theorem box17156_10_gram58_run0_eq : (box17156_10_gram48_right.bind (run row17156Orientation.signs 12 0x432194602130321040212130321021303210213051203210)) = box17156_10_gram58_run0 := by decide +kernel

private theorem box17156_10_gram58_run : box17156_10_gram48_right.bind (run row17156Orientation.signs 12 0x432194602130321040212130321021303210213051203210) = box17156_10_gram58_run0 :=
  box17156_10_gram58_run0_eq

private def box17156_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram58_run0 0 0 1 6 (-73411554828950) false).map Grid.toRows)
private def box17156_10_gram58_left : Option (Grid 12) := box17156_10_gram58_leftRows.map Grid.ofRows
private theorem box17156_10_gram58_left_eq : splitChild? row17156Orientation.signs box17156_10_gram58_run0 0 0 1 6 (-73411554828950) false = box17156_10_gram58_left := by decide +kernel

private def box17156_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram58_run0 0 0 1 6 (-73411554828950) true).map Grid.toRows)
private def box17156_10_gram58_right : Option (Grid 12) := box17156_10_gram58_rightRows.map Grid.ofRows
private theorem box17156_10_gram58_right_eq : splitChild? row17156Orientation.signs box17156_10_gram58_run0 0 0 1 6 (-73411554828950) true = box17156_10_gram58_right := by decide +kernel

private def box17156_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram58_left.bind (run row17156Orientation.signs 6 0xa276a672a276a672a276a641))).map Grid.toRows)
private def box17156_10_gram59_run0 : Option (Grid 12) := box17156_10_gram59_run0Rows.map Grid.ofRows
private theorem box17156_10_gram59_run0_eq : (box17156_10_gram58_left.bind (run row17156Orientation.signs 6 0xa276a672a276a672a276a641)) = box17156_10_gram59_run0 := by decide +kernel

private theorem box17156_10_gram59_run : box17156_10_gram58_left.bind (run row17156Orientation.signs 6 0xa276a672a276a672a276a641) = box17156_10_gram59_run0 :=
  box17156_10_gram59_run0_eq

private def box17156_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram59_run0 0 0 1 6 (-95818242043254) false).map Grid.toRows)
private def box17156_10_gram59_left : Option (Grid 12) := box17156_10_gram59_leftRows.map Grid.ofRows
private theorem box17156_10_gram59_left_eq : splitChild? row17156Orientation.signs box17156_10_gram59_run0 0 0 1 6 (-95818242043254) false = box17156_10_gram59_left := by decide +kernel

private def box17156_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram59_run0 0 0 1 6 (-95818242043254) true).map Grid.toRows)
private def box17156_10_gram59_right : Option (Grid 12) := box17156_10_gram59_rightRows.map Grid.ofRows
private theorem box17156_10_gram59_right_eq : splitChild? row17156Orientation.signs box17156_10_gram59_run0 0 0 1 6 (-95818242043254) true = box17156_10_gram59_right := by decide +kernel

private theorem box17156_10_gram60_run : box17156_10_gram59_left.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram59_left :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram59_left

private def box17156_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram59_left 0 0 1 2 (93205996416537) false).map Grid.toRows)
private def box17156_10_gram60_left : Option (Grid 12) := box17156_10_gram60_leftRows.map Grid.ofRows
private theorem box17156_10_gram60_left_eq : splitChild? row17156Orientation.signs box17156_10_gram59_left 0 0 1 2 (93205996416537) false = box17156_10_gram60_left := by decide +kernel

private def box17156_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram59_left 0 0 1 2 (93205996416537) true).map Grid.toRows)
private def box17156_10_gram60_right : Option (Grid 12) := box17156_10_gram60_rightRows.map Grid.ofRows
private theorem box17156_10_gram60_right_eq : splitChild? row17156Orientation.signs box17156_10_gram59_left 0 0 1 2 (93205996416537) true = box17156_10_gram60_right := by decide +kernel

private def box17156_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram60_left.bind (run row17156Orientation.signs 32 0xa175a1b4b15451a25132a5b851b4b1a4ba8484a253a2a271a5218521a321a5b85187b1a682b5b2a4a16487a182a1a6718571a271ba61a6417120a164716484327432703287a1a67173217320712071647064b24374325432513282314321402173203210))).map Grid.toRows)
private def box17156_10_gram61_run0 : Option (Grid 12) := box17156_10_gram61_run0Rows.map Grid.ofRows
private theorem box17156_10_gram61_run0_eq : (box17156_10_gram60_left.bind (run row17156Orientation.signs 32 0xa175a1b4b15451a25132a5b851b4b1a4ba8484a253a2a271a5218521a321a5b85187b1a682b5b2a4a16487a182a1a6718571a271ba61a6417120a164716484327432703287a1a67173217320712071647064b24374325432513282314321402173203210)) = box17156_10_gram61_run0 := by decide +kernel

private def box17156_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram61_run0.bind (run row17156Orientation.signs 18 0xa175a1b4b15451a25132a5b851b4b1a4ba8484a253a2a271a5218521a321a5b85187b1a6))).map Grid.toRows)
private def box17156_10_gram61_run32 : Option (Grid 12) := box17156_10_gram61_run32Rows.map Grid.ofRows
private theorem box17156_10_gram61_run32_eq : (box17156_10_gram61_run0.bind (run row17156Orientation.signs 18 0xa175a1b4b15451a25132a5b851b4b1a4ba8484a253a2a271a5218521a321a5b85187b1a6)) = box17156_10_gram61_run32 := by decide +kernel

private theorem box17156_10_gram61_run : box17156_10_gram60_left.bind (run row17156Orientation.signs 50 0xa175a1b4b15451a25132a5b851b4b1a4ba8484a253a2a271a5218521a321a5b85187b1a682b5b2a4a16487a182a1a6718571a271ba61a6417120a164716484327432703287a1a67173217320712071647064b24374325432513282314321402173203210) = box17156_10_gram61_run32 :=
  run_from_eq row17156Orientation.signs 32 18 0xa175a1b4b15451a25132a5b851b4b1a4ba8484a253a2a271a5218521a321a5b85187b1a682b5b2a4a16487a182a1a6718571a271ba61a6417120a164716484327432703287a1a67173217320712071647064b24374325432513282314321402173203210 box17156_10_gram61_run0_eq (box17156_10_gram61_run32_eq)

def box17156_10_gram61 : Tree 12 := .close 50 0xa175a1b4b15451a25132a5b851b4b1a4ba8484a253a2a271a5218521a321a5b85187b1a682b5b2a4a16487a182a1a6718571a271ba61a6417120a164716484327432703287a1a67173217320712071647064b24374325432513282314321402173203210
private theorem box17156_10_gram61_checked : box17156_10_gram61.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram61_run (by decide +kernel)

private def box17156_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram60_right.bind (run row17156Orientation.signs 32 0x62a7a295a9839283a38282a1a9719871a961a521a5b85197918782b5b2a4a164a9839163b243637298718571a271ba61a321732171203210716474325132703287a1a671a27173217320712071647064743243214021213073203210))).map Grid.toRows)
private def box17156_10_gram62_run0 : Option (Grid 12) := box17156_10_gram62_run0Rows.map Grid.ofRows
private theorem box17156_10_gram62_run0_eq : (box17156_10_gram60_right.bind (run row17156Orientation.signs 32 0x62a7a295a9839283a38282a1a9719871a961a521a5b85197918782b5b2a4a164a9839163b243637298718571a271ba61a321732171203210716474325132703287a1a671a27173217320712071647064743243214021213073203210)) = box17156_10_gram62_run0 := by decide +kernel

private def box17156_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram62_run0.bind (run row17156Orientation.signs 14 0x62a7a295a9839283a38282a1a9719871a961a521a5b85197918782b5))).map Grid.toRows)
private def box17156_10_gram62_run32 : Option (Grid 12) := box17156_10_gram62_run32Rows.map Grid.ofRows
private theorem box17156_10_gram62_run32_eq : (box17156_10_gram62_run0.bind (run row17156Orientation.signs 14 0x62a7a295a9839283a38282a1a9719871a961a521a5b85197918782b5)) = box17156_10_gram62_run32 := by decide +kernel

private theorem box17156_10_gram62_run : box17156_10_gram60_right.bind (run row17156Orientation.signs 46 0x62a7a295a9839283a38282a1a9719871a961a521a5b85197918782b5b2a4a164a9839163b243637298718571a271ba61a321732171203210716474325132703287a1a671a27173217320712071647064743243214021213073203210) = box17156_10_gram62_run32 :=
  run_from_eq row17156Orientation.signs 32 14 0x62a7a295a9839283a38282a1a9719871a961a521a5b85197918782b5b2a4a164a9839163b243637298718571a271ba61a321732171203210716474325132703287a1a671a27173217320712071647064743243214021213073203210 box17156_10_gram62_run0_eq (box17156_10_gram62_run32_eq)

def box17156_10_gram62 : Tree 12 := .close 46 0x62a7a295a9839283a38282a1a9719871a961a521a5b85197918782b5b2a4a164a9839163b243637298718571a271ba61a321732171203210716474325132703287a1a671a27173217320712071647064743243214021213073203210
private theorem box17156_10_gram62_checked : box17156_10_gram62.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram62_run (by decide +kernel)

def box17156_10_gram60 : Tree 12 := .split 0 0x0 1 2 (93205996416537) box17156_10_gram61 box17156_10_gram62
private theorem box17156_10_gram60_checked : box17156_10_gram60.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram60_run box17156_10_gram60_left_eq box17156_10_gram60_right_eq box17156_10_gram61_checked box17156_10_gram62_checked

private def box17156_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram59_right.bind (run row17156Orientation.signs 20 0x10b8b1a4a164a671ba617120a16471647064a672743260414031a276b164a67273624361a6416310))).map Grid.toRows)
private def box17156_10_gram63_run0 : Option (Grid 12) := box17156_10_gram63_run0Rows.map Grid.ofRows
private theorem box17156_10_gram63_run0_eq : (box17156_10_gram59_right.bind (run row17156Orientation.signs 20 0x10b8b1a4a164a671ba617120a16471647064a672743260414031a276b164a67273624361a6416310)) = box17156_10_gram63_run0 := by decide +kernel

private theorem box17156_10_gram63_run : box17156_10_gram59_right.bind (run row17156Orientation.signs 20 0x10b8b1a4a164a671ba617120a16471647064a672743260414031a276b164a67273624361a6416310) = box17156_10_gram63_run0 :=
  box17156_10_gram63_run0_eq

def box17156_10_gram63 : Tree 12 := .close 20 0x10b8b1a4a164a671ba617120a16471647064a672743260414031a276b164a67273624361a6416310
private theorem box17156_10_gram63_checked : box17156_10_gram63.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram63_run (by decide +kernel)

def box17156_10_gram59 : Tree 12 := .split 6 0xa276a672a276a672a276a641 1 6 (-95818242043254) box17156_10_gram60 box17156_10_gram63
private theorem box17156_10_gram59_checked : box17156_10_gram59.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram59_run box17156_10_gram59_left_eq box17156_10_gram59_right_eq box17156_10_gram60_checked box17156_10_gram63_checked

private def box17156_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram58_right.bind (run row17156Orientation.signs 17 0x219692b5b2a4a273b96392639163ba4392437362b342a34261324361634163216310))).map Grid.toRows)
private def box17156_10_gram64_run0 : Option (Grid 12) := box17156_10_gram64_run0Rows.map Grid.ofRows
private theorem box17156_10_gram64_run0_eq : (box17156_10_gram58_right.bind (run row17156Orientation.signs 17 0x219692b5b2a4a273b96392639163ba4392437362b342a34261324361634163216310)) = box17156_10_gram64_run0 := by decide +kernel

private theorem box17156_10_gram64_run : box17156_10_gram58_right.bind (run row17156Orientation.signs 17 0x219692b5b2a4a273b96392639163ba4392437362b342a34261324361634163216310) = box17156_10_gram64_run0 :=
  box17156_10_gram64_run0_eq

def box17156_10_gram64 : Tree 12 := .close 17 0x219692b5b2a4a273b96392639163ba4392437362b342a34261324361634163216310
private theorem box17156_10_gram64_checked : box17156_10_gram64.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram64_run (by decide +kernel)

def box17156_10_gram58 : Tree 12 := .split 12 0x432194602130321040212130321021303210213051203210 1 6 (-73411554828950) box17156_10_gram59 box17156_10_gram64
private theorem box17156_10_gram58_checked : box17156_10_gram58.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram58_run box17156_10_gram58_left_eq box17156_10_gram58_right_eq box17156_10_gram59_checked box17156_10_gram64_checked

def box17156_10_gram48 : Tree 12 := .split 0 0x0 1 2 (80900397915429) box17156_10_gram49 box17156_10_gram58
theorem box17156_10_gram48_checked : box17156_10_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram48_run box17156_10_gram48_left_eq box17156_10_gram48_right_eq box17156_10_gram49_checked box17156_10_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
