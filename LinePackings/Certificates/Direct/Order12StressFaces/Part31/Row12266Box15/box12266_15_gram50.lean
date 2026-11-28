module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.Bounds

/-! # Gram checks for row 12266 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12266_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram2_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_15_gram50_run0 : Option (Grid 12) := box12266_15_gram50_run0Rows.map Grid.ofRows
private theorem box12266_15_gram50_run0_eq : (box12266_15_gram2_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_15_gram50_run0 := by decide +kernel

private theorem box12266_15_gram50_run : box12266_15_gram2_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_15_gram50_run0 :=
  box12266_15_gram50_run0_eq

private def box12266_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram50_run0 0 0 3 4 (74831993377561) false).map Grid.toRows)
private def box12266_15_gram50_left : Option (Grid 12) := box12266_15_gram50_leftRows.map Grid.ofRows
private theorem box12266_15_gram50_left_eq : splitChild? row12266Orientation.signs box12266_15_gram50_run0 0 0 3 4 (74831993377561) false = box12266_15_gram50_left := by decide +kernel

private def box12266_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram50_run0 0 0 3 4 (74831993377561) true).map Grid.toRows)
private def box12266_15_gram50_right : Option (Grid 12) := box12266_15_gram50_rightRows.map Grid.ofRows
private theorem box12266_15_gram50_right_eq : splitChild? row12266Orientation.signs box12266_15_gram50_run0 0 0 3 4 (74831993377561) true = box12266_15_gram50_right := by decide +kernel

private def box12266_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram50_left.bind (run row12266Orientation.signs 3 0xa37674314031))).map Grid.toRows)
private def box12266_15_gram51_run0 : Option (Grid 12) := box12266_15_gram51_run0Rows.map Grid.ofRows
private theorem box12266_15_gram51_run0_eq : (box12266_15_gram50_left.bind (run row12266Orientation.signs 3 0xa37674314031)) = box12266_15_gram51_run0 := by decide +kernel

private theorem box12266_15_gram51_run : box12266_15_gram50_left.bind (run row12266Orientation.signs 3 0xa37674314031) = box12266_15_gram51_run0 :=
  box12266_15_gram51_run0_eq

private def box12266_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram51_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box12266_15_gram51_left : Option (Grid 12) := box12266_15_gram51_leftRows.map Grid.ofRows
private theorem box12266_15_gram51_left_eq : splitChild? row12266Orientation.signs box12266_15_gram51_run0 0 0 4 6 (-164743236225480) false = box12266_15_gram51_left := by decide +kernel

private def box12266_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram51_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box12266_15_gram51_right : Option (Grid 12) := box12266_15_gram51_rightRows.map Grid.ofRows
private theorem box12266_15_gram51_right_eq : splitChild? row12266Orientation.signs box12266_15_gram51_run0 0 0 4 6 (-164743236225480) true = box12266_15_gram51_right := by decide +kernel

private def box12266_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram51_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964))).map Grid.toRows)
private def box12266_15_gram52_run0 : Option (Grid 12) := box12266_15_gram52_run0Rows.map Grid.ofRows
private theorem box12266_15_gram52_run0_eq : (box12266_15_gram51_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964)) = box12266_15_gram52_run0 := by decide +kernel

private theorem box12266_15_gram52_run : box12266_15_gram51_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964) = box12266_15_gram52_run0 :=
  box12266_15_gram52_run0_eq

private def box12266_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram52_run0 0 0 3 6 (151684281456264) false).map Grid.toRows)
private def box12266_15_gram52_left : Option (Grid 12) := box12266_15_gram52_leftRows.map Grid.ofRows
private theorem box12266_15_gram52_left_eq : splitChild? row12266Orientation.signs box12266_15_gram52_run0 0 0 3 6 (151684281456264) false = box12266_15_gram52_left := by decide +kernel

private def box12266_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram52_run0 0 0 3 6 (151684281456264) true).map Grid.toRows)
private def box12266_15_gram52_right : Option (Grid 12) := box12266_15_gram52_rightRows.map Grid.ofRows
private theorem box12266_15_gram52_right_eq : splitChild? row12266Orientation.signs box12266_15_gram52_run0 0 0 3 6 (151684281456264) true = box12266_15_gram52_right := by decide +kernel

private def box12266_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram52_left.bind (run row12266Orientation.signs 28 0x974343a2742142302130321032a974a693a64296a37692a3a793a9637263a943213032a993a6a396a37692a3a943a796a396a94393a6a376))).map Grid.toRows)
private def box12266_15_gram53_run0 : Option (Grid 12) := box12266_15_gram53_run0Rows.map Grid.ofRows
private theorem box12266_15_gram53_run0_eq : (box12266_15_gram52_left.bind (run row12266Orientation.signs 28 0x974343a2742142302130321032a974a693a64296a37692a3a793a9637263a943213032a993a6a396a37692a3a943a796a396a94393a6a376)) = box12266_15_gram53_run0 := by decide +kernel

private theorem box12266_15_gram53_run : box12266_15_gram52_left.bind (run row12266Orientation.signs 28 0x974343a2742142302130321032a974a693a64296a37692a3a793a9637263a943213032a993a6a396a37692a3a943a796a396a94393a6a376) = box12266_15_gram53_run0 :=
  box12266_15_gram53_run0_eq

def box12266_15_gram53 : Tree 12 := .close 28 0x974343a2742142302130321032a974a693a64296a37692a3a793a9637263a943213032a993a6a396a37692a3a943a796a396a94393a6a376
private theorem box12266_15_gram53_checked : box12266_15_gram53.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram53_run (by decide +kernel)

private def box12266_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram52_right.bind (run row12266Orientation.signs 7 0xa376a394a793a96393a6a396a376))).map Grid.toRows)
private def box12266_15_gram54_run0 : Option (Grid 12) := box12266_15_gram54_run0Rows.map Grid.ofRows
private theorem box12266_15_gram54_run0_eq : (box12266_15_gram52_right.bind (run row12266Orientation.signs 7 0xa376a394a793a96393a6a396a376)) = box12266_15_gram54_run0 := by decide +kernel

private theorem box12266_15_gram54_run : box12266_15_gram52_right.bind (run row12266Orientation.signs 7 0xa376a394a793a96393a6a396a376) = box12266_15_gram54_run0 :=
  box12266_15_gram54_run0_eq

def box12266_15_gram54 : Tree 12 := .close 7 0xa376a394a793a96393a6a396a376
private theorem box12266_15_gram54_checked : box12266_15_gram54.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram54_run (by decide +kernel)

def box12266_15_gram52 : Tree 12 := .split 4 0xa796a3966394a964 3 6 (151684281456264) box12266_15_gram53 box12266_15_gram54
private theorem box12266_15_gram52_checked : box12266_15_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram52_run box12266_15_gram52_left_eq box12266_15_gram52_right_eq box12266_15_gram53_checked box12266_15_gram54_checked

private def box12266_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram51_right.bind (run row12266Orientation.signs 5 0xa39474a693a6a394a964))).map Grid.toRows)
private def box12266_15_gram55_run0 : Option (Grid 12) := box12266_15_gram55_run0Rows.map Grid.ofRows
private theorem box12266_15_gram55_run0_eq : (box12266_15_gram51_right.bind (run row12266Orientation.signs 5 0xa39474a693a6a394a964)) = box12266_15_gram55_run0 := by decide +kernel

private theorem box12266_15_gram55_run : box12266_15_gram51_right.bind (run row12266Orientation.signs 5 0xa39474a693a6a394a964) = box12266_15_gram55_run0 :=
  box12266_15_gram55_run0_eq

private def box12266_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram55_run0 0 0 3 6 (157738974693208) false).map Grid.toRows)
private def box12266_15_gram55_left : Option (Grid 12) := box12266_15_gram55_leftRows.map Grid.ofRows
private theorem box12266_15_gram55_left_eq : splitChild? row12266Orientation.signs box12266_15_gram55_run0 0 0 3 6 (157738974693208) false = box12266_15_gram55_left := by decide +kernel

private def box12266_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram55_run0 0 0 3 6 (157738974693208) true).map Grid.toRows)
private def box12266_15_gram55_right : Option (Grid 12) := box12266_15_gram55_rightRows.map Grid.ofRows
private theorem box12266_15_gram55_right_eq : splitChild? row12266Orientation.signs box12266_15_gram55_run0 0 0 3 6 (157738974693208) true = box12266_15_gram55_right := by decide +kernel

private def box12266_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram55_left.bind (run row12266Orientation.signs 7 0x93a6a394908393a6a37672637063))).map Grid.toRows)
private def box12266_15_gram56_run0 : Option (Grid 12) := box12266_15_gram56_run0Rows.map Grid.ofRows
private theorem box12266_15_gram56_run0_eq : (box12266_15_gram55_left.bind (run row12266Orientation.signs 7 0x93a6a394908393a6a37672637063)) = box12266_15_gram56_run0 := by decide +kernel

private theorem box12266_15_gram56_run : box12266_15_gram55_left.bind (run row12266Orientation.signs 7 0x93a6a394908393a6a37672637063) = box12266_15_gram56_run0 :=
  box12266_15_gram56_run0_eq

private def box12266_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram56_run0 0 0 3 4 (52354182665581) false).map Grid.toRows)
private def box12266_15_gram56_left : Option (Grid 12) := box12266_15_gram56_leftRows.map Grid.ofRows
private theorem box12266_15_gram56_left_eq : splitChild? row12266Orientation.signs box12266_15_gram56_run0 0 0 3 4 (52354182665581) false = box12266_15_gram56_left := by decide +kernel

private def box12266_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram56_run0 0 0 3 4 (52354182665581) true).map Grid.toRows)
private def box12266_15_gram56_right : Option (Grid 12) := box12266_15_gram56_rightRows.map Grid.ofRows
private theorem box12266_15_gram56_right_eq : splitChild? row12266Orientation.signs box12266_15_gram56_run0 0 0 3 4 (52354182665581) true = box12266_15_gram56_right := by decide +kernel

private def box12266_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram56_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3))).map Grid.toRows)
private def box12266_15_gram57_run0 : Option (Grid 12) := box12266_15_gram57_run0Rows.map Grid.ofRows
private theorem box12266_15_gram57_run0_eq : (box12266_15_gram56_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3)) = box12266_15_gram57_run0 := by decide +kernel

private theorem box12266_15_gram57_run : box12266_15_gram56_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3) = box12266_15_gram57_run0 :=
  box12266_15_gram57_run0_eq

def box12266_15_gram57 : Tree 12 := .close 4 0x63a4a394a96464a3
private theorem box12266_15_gram57_checked : box12266_15_gram57.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram57_run (by decide +kernel)

private def box12266_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram56_right.bind (run row12266Orientation.signs 32 0xa376a732324042969276726332404296927672633240421032104296927664a3726321703210a3947263217032107093726370432170321074a693a69074a96464a37093726370432170321074a693a6a3949074a96464a37093726370432170321074a693a6a394a96464a37093217093a6a3949074904370434031))).map Grid.toRows)
private def box12266_15_gram58_run0 : Option (Grid 12) := box12266_15_gram58_run0Rows.map Grid.ofRows
private theorem box12266_15_gram58_run0_eq : (box12266_15_gram56_right.bind (run row12266Orientation.signs 32 0xa376a732324042969276726332404296927672633240421032104296927664a3726321703210a3947263217032107093726370432170321074a693a69074a96464a37093726370432170321074a693a6a3949074a96464a37093726370432170321074a693a6a394a96464a37093217093a6a3949074904370434031)) = box12266_15_gram58_run0 := by decide +kernel

private def box12266_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram58_run0.bind (run row12266Orientation.signs 30 0xa376a732324042969276726332404296927672633240421032104296927664a3726321703210a3947263217032107093726370432170321074a693a6))).map Grid.toRows)
private def box12266_15_gram58_run32 : Option (Grid 12) := box12266_15_gram58_run32Rows.map Grid.ofRows
private theorem box12266_15_gram58_run32_eq : (box12266_15_gram58_run0.bind (run row12266Orientation.signs 30 0xa376a732324042969276726332404296927672633240421032104296927664a3726321703210a3947263217032107093726370432170321074a693a6)) = box12266_15_gram58_run32 := by decide +kernel

private theorem box12266_15_gram58_run : box12266_15_gram56_right.bind (run row12266Orientation.signs 62 0xa376a732324042969276726332404296927672633240421032104296927664a3726321703210a3947263217032107093726370432170321074a693a69074a96464a37093726370432170321074a693a6a3949074a96464a37093726370432170321074a693a6a394a96464a37093217093a6a3949074904370434031) = box12266_15_gram58_run32 :=
  run_from_eq row12266Orientation.signs 32 30 0xa376a732324042969276726332404296927672633240421032104296927664a3726321703210a3947263217032107093726370432170321074a693a69074a96464a37093726370432170321074a693a6a3949074a96464a37093726370432170321074a693a6a394a96464a37093217093a6a3949074904370434031 box12266_15_gram58_run0_eq (box12266_15_gram58_run32_eq)

def box12266_15_gram58 : Tree 12 := .close 62 0xa376a732324042969276726332404296927672633240421032104296927664a3726321703210a3947263217032107093726370432170321074a693a69074a96464a37093726370432170321074a693a6a3949074a96464a37093726370432170321074a693a6a394a96464a37093217093a6a3949074904370434031
private theorem box12266_15_gram58_checked : box12266_15_gram58.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram58_run (by decide +kernel)

def box12266_15_gram56 : Tree 12 := .split 7 0x93a6a394908393a6a37672637063 3 4 (52354182665581) box12266_15_gram57 box12266_15_gram58
private theorem box12266_15_gram56_checked : box12266_15_gram56.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram56_run box12266_15_gram56_left_eq box12266_15_gram56_right_eq box12266_15_gram57_checked box12266_15_gram58_checked

private def box12266_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram55_right.bind (run row12266Orientation.signs 27 0x7142427172614261724174212130321032a774a6429692764276a394a7327261726032606130213093a6a37632767083608387637063))).map Grid.toRows)
private def box12266_15_gram59_run0 : Option (Grid 12) := box12266_15_gram59_run0Rows.map Grid.ofRows
private theorem box12266_15_gram59_run0_eq : (box12266_15_gram55_right.bind (run row12266Orientation.signs 27 0x7142427172614261724174212130321032a774a6429692764276a394a7327261726032606130213093a6a37632767083608387637063)) = box12266_15_gram59_run0 := by decide +kernel

private theorem box12266_15_gram59_run : box12266_15_gram55_right.bind (run row12266Orientation.signs 27 0x7142427172614261724174212130321032a774a6429692764276a394a7327261726032606130213093a6a37632767083608387637063) = box12266_15_gram59_run0 :=
  box12266_15_gram59_run0_eq

def box12266_15_gram59 : Tree 12 := .close 27 0x7142427172614261724174212130321032a774a6429692764276a394a7327261726032606130213093a6a37632767083608387637063
private theorem box12266_15_gram59_checked : box12266_15_gram59.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram59_run (by decide +kernel)

def box12266_15_gram55 : Tree 12 := .split 5 0xa39474a693a6a394a964 3 6 (157738974693208) box12266_15_gram56 box12266_15_gram59
private theorem box12266_15_gram55_checked : box12266_15_gram55.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram55_run box12266_15_gram55_left_eq box12266_15_gram55_right_eq box12266_15_gram56_checked box12266_15_gram59_checked

def box12266_15_gram51 : Tree 12 := .split 3 0xa37674314031 4 6 (-164743236225480) box12266_15_gram52 box12266_15_gram55
private theorem box12266_15_gram51_checked : box12266_15_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram51_run box12266_15_gram51_left_eq box12266_15_gram51_right_eq box12266_15_gram52_checked box12266_15_gram55_checked

private def box12266_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram50_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_15_gram60_run0 : Option (Grid 12) := box12266_15_gram60_run0Rows.map Grid.ofRows
private theorem box12266_15_gram60_run0_eq : (box12266_15_gram50_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_15_gram60_run0 := by decide +kernel

private theorem box12266_15_gram60_run : box12266_15_gram50_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_15_gram60_run0 :=
  box12266_15_gram60_run0_eq

private def box12266_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram60_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box12266_15_gram60_left : Option (Grid 12) := box12266_15_gram60_leftRows.map Grid.ofRows
private theorem box12266_15_gram60_left_eq : splitChild? row12266Orientation.signs box12266_15_gram60_run0 0 0 4 6 (-164743236225480) false = box12266_15_gram60_left := by decide +kernel

private def box12266_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram60_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box12266_15_gram60_right : Option (Grid 12) := box12266_15_gram60_rightRows.map Grid.ofRows
private theorem box12266_15_gram60_right_eq : splitChild? row12266Orientation.signs box12266_15_gram60_run0 0 0 4 6 (-164743236225480) true = box12266_15_gram60_right := by decide +kernel

private def box12266_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram60_left.bind (run row12266Orientation.signs 6 0x74a6a7967496a3966394a964))).map Grid.toRows)
private def box12266_15_gram61_run0 : Option (Grid 12) := box12266_15_gram61_run0Rows.map Grid.ofRows
private theorem box12266_15_gram61_run0_eq : (box12266_15_gram60_left.bind (run row12266Orientation.signs 6 0x74a6a7967496a3966394a964)) = box12266_15_gram61_run0 := by decide +kernel

private theorem box12266_15_gram61_run : box12266_15_gram60_left.bind (run row12266Orientation.signs 6 0x74a6a7967496a3966394a964) = box12266_15_gram61_run0 :=
  box12266_15_gram61_run0_eq

private def box12266_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram61_run0 0 0 3 6 (147324187638412) false).map Grid.toRows)
private def box12266_15_gram61_left : Option (Grid 12) := box12266_15_gram61_leftRows.map Grid.ofRows
private theorem box12266_15_gram61_left_eq : splitChild? row12266Orientation.signs box12266_15_gram61_run0 0 0 3 6 (147324187638412) false = box12266_15_gram61_left := by decide +kernel

private def box12266_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram61_run0 0 0 3 6 (147324187638412) true).map Grid.toRows)
private def box12266_15_gram61_right : Option (Grid 12) := box12266_15_gram61_rightRows.map Grid.ofRows
private theorem box12266_15_gram61_right_eq : splitChild? row12266Orientation.signs box12266_15_gram61_run0 0 0 3 6 (147324187638412) true = box12266_15_gram61_right := by decide +kernel

private def box12266_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram61_left.bind (run row12266Orientation.signs 7 0x429692a393a6a376427672637063))).map Grid.toRows)
private def box12266_15_gram62_run0 : Option (Grid 12) := box12266_15_gram62_run0Rows.map Grid.ofRows
private theorem box12266_15_gram62_run0_eq : (box12266_15_gram61_left.bind (run row12266Orientation.signs 7 0x429692a393a6a376427672637063)) = box12266_15_gram62_run0 := by decide +kernel

private theorem box12266_15_gram62_run : box12266_15_gram61_left.bind (run row12266Orientation.signs 7 0x429692a393a6a376427672637063) = box12266_15_gram62_run0 :=
  box12266_15_gram62_run0_eq

private def box12266_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram62_run0 0 0 3 4 (97309804089540) false).map Grid.toRows)
private def box12266_15_gram62_left : Option (Grid 12) := box12266_15_gram62_leftRows.map Grid.ofRows
private theorem box12266_15_gram62_left_eq : splitChild? row12266Orientation.signs box12266_15_gram62_run0 0 0 3 4 (97309804089540) false = box12266_15_gram62_left := by decide +kernel

private def box12266_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram62_run0 0 0 3 4 (97309804089540) true).map Grid.toRows)
private def box12266_15_gram62_right : Option (Grid 12) := box12266_15_gram62_rightRows.map Grid.ofRows
private theorem box12266_15_gram62_right_eq : splitChild? row12266Orientation.signs box12266_15_gram62_run0 0 0 3 4 (97309804089540) true = box12266_15_gram62_right := by decide +kernel

private def box12266_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram62_left.bind (run row12266Orientation.signs 17 0xa3423240a37642a3a7934263a943a342a7323240429692a372634263a34240313240))).map Grid.toRows)
private def box12266_15_gram63_run0 : Option (Grid 12) := box12266_15_gram63_run0Rows.map Grid.ofRows
private theorem box12266_15_gram63_run0_eq : (box12266_15_gram62_left.bind (run row12266Orientation.signs 17 0xa3423240a37642a3a7934263a943a342a7323240429692a372634263a34240313240)) = box12266_15_gram63_run0 := by decide +kernel

private theorem box12266_15_gram63_run : box12266_15_gram62_left.bind (run row12266Orientation.signs 17 0xa3423240a37642a3a7934263a943a342a7323240429692a372634263a34240313240) = box12266_15_gram63_run0 :=
  box12266_15_gram63_run0_eq

def box12266_15_gram63 : Tree 12 := .close 17 0xa3423240a37642a3a7934263a943a342a7323240429692a372634263a34240313240
private theorem box12266_15_gram63_checked : box12266_15_gram63.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram63_run (by decide +kernel)

private def box12266_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram62_right.bind (run row12266Orientation.signs 22 0xa043a342a04232404310a376a0764263a73270326032403132404310429692a3726342634031324043104031))).map Grid.toRows)
private def box12266_15_gram64_run0 : Option (Grid 12) := box12266_15_gram64_run0Rows.map Grid.ofRows
private theorem box12266_15_gram64_run0_eq : (box12266_15_gram62_right.bind (run row12266Orientation.signs 22 0xa043a342a04232404310a376a0764263a73270326032403132404310429692a3726342634031324043104031)) = box12266_15_gram64_run0 := by decide +kernel

private theorem box12266_15_gram64_run : box12266_15_gram62_right.bind (run row12266Orientation.signs 22 0xa043a342a04232404310a376a0764263a73270326032403132404310429692a3726342634031324043104031) = box12266_15_gram64_run0 :=
  box12266_15_gram64_run0_eq

def box12266_15_gram64 : Tree 12 := .close 22 0xa043a342a04232404310a376a0764263a73270326032403132404310429692a3726342634031324043104031
private theorem box12266_15_gram64_checked : box12266_15_gram64.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram64_run (by decide +kernel)

def box12266_15_gram62 : Tree 12 := .split 7 0x429692a393a6a376427672637063 3 4 (97309804089540) box12266_15_gram63 box12266_15_gram64
private theorem box12266_15_gram62_checked : box12266_15_gram62.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram62_run box12266_15_gram62_left_eq box12266_15_gram62_right_eq box12266_15_gram63_checked box12266_15_gram64_checked

private def box12266_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram61_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376))).map Grid.toRows)
private def box12266_15_gram65_run0 : Option (Grid 12) := box12266_15_gram65_run0Rows.map Grid.ofRows
private theorem box12266_15_gram65_run0_eq : (box12266_15_gram61_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376)) = box12266_15_gram65_run0 := by decide +kernel

private theorem box12266_15_gram65_run : box12266_15_gram61_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376) = box12266_15_gram65_run0 :=
  box12266_15_gram65_run0_eq

def box12266_15_gram65 : Tree 12 := .close 10 0x432032a94296a376a96492a3a793649393a6a376
private theorem box12266_15_gram65_checked : box12266_15_gram65.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram65_run (by decide +kernel)

def box12266_15_gram61 : Tree 12 := .split 6 0x74a6a7967496a3966394a964 3 6 (147324187638412) box12266_15_gram62 box12266_15_gram65
private theorem box12266_15_gram61_checked : box12266_15_gram61.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram61_run box12266_15_gram61_left_eq box12266_15_gram61_right_eq box12266_15_gram62_checked box12266_15_gram65_checked

private def box12266_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram60_right.bind (run row12266Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12266_15_gram66_run0 : Option (Grid 12) := box12266_15_gram66_run0Rows.map Grid.ofRows
private theorem box12266_15_gram66_run0_eq : (box12266_15_gram60_right.bind (run row12266Orientation.signs 1 0xa964)) = box12266_15_gram66_run0 := by decide +kernel

private theorem box12266_15_gram66_run : box12266_15_gram60_right.bind (run row12266Orientation.signs 1 0xa964) = box12266_15_gram66_run0 :=
  box12266_15_gram66_run0_eq

private def box12266_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram66_run0 0 0 3 6 (158078026403057) false).map Grid.toRows)
private def box12266_15_gram66_left : Option (Grid 12) := box12266_15_gram66_leftRows.map Grid.ofRows
private theorem box12266_15_gram66_left_eq : splitChild? row12266Orientation.signs box12266_15_gram66_run0 0 0 3 6 (158078026403057) false = box12266_15_gram66_left := by decide +kernel

private def box12266_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram66_run0 0 0 3 6 (158078026403057) true).map Grid.toRows)
private def box12266_15_gram66_right : Option (Grid 12) := box12266_15_gram66_rightRows.map Grid.ofRows
private theorem box12266_15_gram66_right_eq : splitChild? row12266Orientation.signs box12266_15_gram66_run0 0 0 3 6 (158078026403057) true = box12266_15_gram66_right := by decide +kernel

private def box12266_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram66_left.bind (run row12266Orientation.signs 5 0x90419143a37672637063))).map Grid.toRows)
private def box12266_15_gram67_run0 : Option (Grid 12) := box12266_15_gram67_run0Rows.map Grid.ofRows
private theorem box12266_15_gram67_run0_eq : (box12266_15_gram66_left.bind (run row12266Orientation.signs 5 0x90419143a37672637063)) = box12266_15_gram67_run0 := by decide +kernel

private theorem box12266_15_gram67_run : box12266_15_gram66_left.bind (run row12266Orientation.signs 5 0x90419143a37672637063) = box12266_15_gram67_run0 :=
  box12266_15_gram67_run0_eq

private def box12266_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram67_run0 0 0 3 4 (97309804089540) false).map Grid.toRows)
private def box12266_15_gram67_left : Option (Grid 12) := box12266_15_gram67_leftRows.map Grid.ofRows
private theorem box12266_15_gram67_left_eq : splitChild? row12266Orientation.signs box12266_15_gram67_run0 0 0 3 4 (97309804089540) false = box12266_15_gram67_left := by decide +kernel

private def box12266_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram67_run0 0 0 3 4 (97309804089540) true).map Grid.toRows)
private def box12266_15_gram67_right : Option (Grid 12) := box12266_15_gram67_rightRows.map Grid.ofRows
private theorem box12266_15_gram67_right_eq : splitChild? row12266Orientation.signs box12266_15_gram67_run0 0 0 3 4 (97309804089540) true = box12266_15_gram67_right := by decide +kernel

private def box12266_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram67_left.bind (run row12266Orientation.signs 3 0x421074314031))).map Grid.toRows)
private def box12266_15_gram68_run0 : Option (Grid 12) := box12266_15_gram68_run0Rows.map Grid.ofRows
private theorem box12266_15_gram68_run0_eq : (box12266_15_gram67_left.bind (run row12266Orientation.signs 3 0x421074314031)) = box12266_15_gram68_run0 := by decide +kernel

private theorem box12266_15_gram68_run : box12266_15_gram67_left.bind (run row12266Orientation.signs 3 0x421074314031) = box12266_15_gram68_run0 :=
  box12266_15_gram68_run0_eq

private def box12266_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram68_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box12266_15_gram68_left : Option (Grid 12) := box12266_15_gram68_leftRows.map Grid.ofRows
private theorem box12266_15_gram68_left_eq : splitChild? row12266Orientation.signs box12266_15_gram68_run0 0 0 4 6 (-142265425513501) false = box12266_15_gram68_left := by decide +kernel

private def box12266_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram68_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box12266_15_gram68_right : Option (Grid 12) := box12266_15_gram68_rightRows.map Grid.ofRows
private theorem box12266_15_gram68_right_eq : splitChild? row12266Orientation.signs box12266_15_gram68_run0 0 0 4 6 (-142265425513501) true = box12266_15_gram68_right := by decide +kernel

private def box12266_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram68_left.bind (run row12266Orientation.signs 16 0x7062603232707240324074204296427670939043704374a693a692a6a796a964))).map Grid.toRows)
private def box12266_15_gram69_run0 : Option (Grid 12) := box12266_15_gram69_run0Rows.map Grid.ofRows
private theorem box12266_15_gram69_run0_eq : (box12266_15_gram68_left.bind (run row12266Orientation.signs 16 0x7062603232707240324074204296427670939043704374a693a692a6a796a964)) = box12266_15_gram69_run0 := by decide +kernel

private theorem box12266_15_gram69_run : box12266_15_gram68_left.bind (run row12266Orientation.signs 16 0x7062603232707240324074204296427670939043704374a693a692a6a796a964) = box12266_15_gram69_run0 :=
  box12266_15_gram69_run0_eq

def box12266_15_gram69 : Tree 12 := .close 16 0x7062603232707240324074204296427670939043704374a693a692a6a796a964
private theorem box12266_15_gram69_checked : box12266_15_gram69.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram69_run (by decide +kernel)

private def box12266_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram68_right.bind (run row12266Orientation.signs 11 0x327672a332404296a39492a3324093a64296a394a964))).map Grid.toRows)
private def box12266_15_gram70_run0 : Option (Grid 12) := box12266_15_gram70_run0Rows.map Grid.ofRows
private theorem box12266_15_gram70_run0_eq : (box12266_15_gram68_right.bind (run row12266Orientation.signs 11 0x327672a332404296a39492a3324093a64296a394a964)) = box12266_15_gram70_run0 := by decide +kernel

private theorem box12266_15_gram70_run : box12266_15_gram68_right.bind (run row12266Orientation.signs 11 0x327672a332404296a39492a3324093a64296a394a964) = box12266_15_gram70_run0 :=
  box12266_15_gram70_run0_eq

def box12266_15_gram70 : Tree 12 := .close 11 0x327672a332404296a39492a3324093a64296a394a964
private theorem box12266_15_gram70_checked : box12266_15_gram70.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram70_run (by decide +kernel)

def box12266_15_gram68 : Tree 12 := .split 3 0x421074314031 4 6 (-142265425513501) box12266_15_gram69 box12266_15_gram70
private theorem box12266_15_gram68_checked : box12266_15_gram68.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram68_run box12266_15_gram68_left_eq box12266_15_gram68_right_eq box12266_15_gram69_checked box12266_15_gram70_checked

private def box12266_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram67_right.bind (run row12266Orientation.signs 13 0x9143431093a6a3944031431093a6a39440314310403143104031))).map Grid.toRows)
private def box12266_15_gram71_run0 : Option (Grid 12) := box12266_15_gram71_run0Rows.map Grid.ofRows
private theorem box12266_15_gram71_run0_eq : (box12266_15_gram67_right.bind (run row12266Orientation.signs 13 0x9143431093a6a3944031431093a6a39440314310403143104031)) = box12266_15_gram71_run0 := by decide +kernel

private theorem box12266_15_gram71_run : box12266_15_gram67_right.bind (run row12266Orientation.signs 13 0x9143431093a6a3944031431093a6a39440314310403143104031) = box12266_15_gram71_run0 :=
  box12266_15_gram71_run0_eq

private def box12266_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram71_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box12266_15_gram71_left : Option (Grid 12) := box12266_15_gram71_leftRows.map Grid.ofRows
private theorem box12266_15_gram71_left_eq : splitChild? row12266Orientation.signs box12266_15_gram71_run0 0 0 4 6 (-142265425513501) false = box12266_15_gram71_left := by decide +kernel

private def box12266_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram71_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box12266_15_gram71_right : Option (Grid 12) := box12266_15_gram71_rightRows.map Grid.ofRows
private theorem box12266_15_gram71_right_eq : splitChild? row12266Orientation.signs box12266_15_gram71_run0 0 0 4 6 (-142265425513501) true = box12266_15_gram71_right := by decide +kernel

private def box12266_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram71_left.bind (run row12266Orientation.signs 22 0x7420429692a372637043324074204310429692a37093726390434031324074a693a6a7964296a394a9649271))).map Grid.toRows)
private def box12266_15_gram72_run0 : Option (Grid 12) := box12266_15_gram72_run0Rows.map Grid.ofRows
private theorem box12266_15_gram72_run0_eq : (box12266_15_gram71_left.bind (run row12266Orientation.signs 22 0x7420429692a372637043324074204310429692a37093726390434031324074a693a6a7964296a394a9649271)) = box12266_15_gram72_run0 := by decide +kernel

private theorem box12266_15_gram72_run : box12266_15_gram71_left.bind (run row12266Orientation.signs 22 0x7420429692a372637043324074204310429692a37093726390434031324074a693a6a7964296a394a9649271) = box12266_15_gram72_run0 :=
  box12266_15_gram72_run0_eq

def box12266_15_gram72 : Tree 12 := .close 22 0x7420429692a372637043324074204310429692a37093726390434031324074a693a6a7964296a394a9649271
private theorem box12266_15_gram72_checked : box12266_15_gram72.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram72_run (by decide +kernel)

private def box12266_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram71_right.bind (run row12266Orientation.signs 25 0xa076a064a073a04270426042a73274326032423132402130429692a4a3947263423132404310421074a64296a96492714031))).map Grid.toRows)
private def box12266_15_gram73_run0 : Option (Grid 12) := box12266_15_gram73_run0Rows.map Grid.ofRows
private theorem box12266_15_gram73_run0_eq : (box12266_15_gram71_right.bind (run row12266Orientation.signs 25 0xa076a064a073a04270426042a73274326032423132402130429692a4a3947263423132404310421074a64296a96492714031)) = box12266_15_gram73_run0 := by decide +kernel

private theorem box12266_15_gram73_run : box12266_15_gram71_right.bind (run row12266Orientation.signs 25 0xa076a064a073a04270426042a73274326032423132402130429692a4a3947263423132404310421074a64296a96492714031) = box12266_15_gram73_run0 :=
  box12266_15_gram73_run0_eq

def box12266_15_gram73 : Tree 12 := .close 25 0xa076a064a073a04270426042a73274326032423132402130429692a4a3947263423132404310421074a64296a96492714031
private theorem box12266_15_gram73_checked : box12266_15_gram73.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram73_run (by decide +kernel)

def box12266_15_gram71 : Tree 12 := .split 13 0x9143431093a6a3944031431093a6a39440314310403143104031 4 6 (-142265425513501) box12266_15_gram72 box12266_15_gram73
private theorem box12266_15_gram71_checked : box12266_15_gram71.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram71_run box12266_15_gram71_left_eq box12266_15_gram71_right_eq box12266_15_gram72_checked box12266_15_gram73_checked

def box12266_15_gram67 : Tree 12 := .split 5 0x90419143a37672637063 3 4 (97309804089540) box12266_15_gram68 box12266_15_gram71
private theorem box12266_15_gram67_checked : box12266_15_gram67.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram67_run box12266_15_gram67_left_eq box12266_15_gram67_right_eq box12266_15_gram68_checked box12266_15_gram71_checked

private def box12266_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram66_right.bind (run row12266Orientation.signs 12 0x432042969276726172606130213032767083608387637063))).map Grid.toRows)
private def box12266_15_gram74_run0 : Option (Grid 12) := box12266_15_gram74_run0Rows.map Grid.ofRows
private theorem box12266_15_gram74_run0_eq : (box12266_15_gram66_right.bind (run row12266Orientation.signs 12 0x432042969276726172606130213032767083608387637063)) = box12266_15_gram74_run0 := by decide +kernel

private theorem box12266_15_gram74_run : box12266_15_gram66_right.bind (run row12266Orientation.signs 12 0x432042969276726172606130213032767083608387637063) = box12266_15_gram74_run0 :=
  box12266_15_gram74_run0_eq

def box12266_15_gram74 : Tree 12 := .close 12 0x432042969276726172606130213032767083608387637063
private theorem box12266_15_gram74_checked : box12266_15_gram74.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram74_run (by decide +kernel)

def box12266_15_gram66 : Tree 12 := .split 1 0xa964 3 6 (158078026403057) box12266_15_gram67 box12266_15_gram74
private theorem box12266_15_gram66_checked : box12266_15_gram66.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram66_run box12266_15_gram66_left_eq box12266_15_gram66_right_eq box12266_15_gram67_checked box12266_15_gram74_checked

def box12266_15_gram60 : Tree 12 := .split 1 0x4031 4 6 (-164743236225480) box12266_15_gram61 box12266_15_gram66
private theorem box12266_15_gram60_checked : box12266_15_gram60.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram60_run box12266_15_gram60_left_eq box12266_15_gram60_right_eq box12266_15_gram61_checked box12266_15_gram66_checked

def box12266_15_gram50 : Tree 12 := .split 1 0x9376 3 4 (74831993377561) box12266_15_gram51 box12266_15_gram60
theorem box12266_15_gram50_checked : box12266_15_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram50_run box12266_15_gram50_left_eq box12266_15_gram50_right_eq box12266_15_gram51_checked box12266_15_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
