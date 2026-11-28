module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box18976_4_start : Option (Grid 12) := box18976_4_startRows.map Grid.ofRows
private theorem box18976_4_start_eq : (some (angleStart row18976Pattern row18976Cuts (205265626766245, 205635062673177))) = box18976_4_start := by decide +kernel

private def box18976_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_start.bind (run row18976Orientation.signs 12 0x215361526532213032102153213032106153215321303210))).map Grid.toRows)
private def box18976_4_gram0_run0 : Option (Grid 12) := box18976_4_gram0_run0Rows.map Grid.ofRows
private theorem box18976_4_gram0_run0_eq : (box18976_4_start.bind (run row18976Orientation.signs 12 0x215361526532213032102153213032106153215321303210)) = box18976_4_gram0_run0 := by decide +kernel

private theorem box18976_4_gram0_run : box18976_4_start.bind (run row18976Orientation.signs 12 0x215361526532213032102153213032106153215321303210) = box18976_4_gram0_run0 :=
  box18976_4_gram0_run0_eq

private def box18976_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram0_run0 0 0 4 5 (114066519206825) false).map Grid.toRows)
private def box18976_4_gram0_left : Option (Grid 12) := box18976_4_gram0_leftRows.map Grid.ofRows
private theorem box18976_4_gram0_left_eq : splitChild? row18976Orientation.signs box18976_4_gram0_run0 0 0 4 5 (114066519206825) false = box18976_4_gram0_left := by decide +kernel

private def box18976_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram0_run0 0 0 4 5 (114066519206825) true).map Grid.toRows)
private def box18976_4_gram0_right : Option (Grid 12) := box18976_4_gram0_rightRows.map Grid.ofRows
private theorem box18976_4_gram0_right_eq : splitChild? row18976Orientation.signs box18976_4_gram0_run0 0 0 4 5 (114066519206825) true = box18976_4_gram0_right := by decide +kernel

private def box18976_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram0_left.bind (run row18976Orientation.signs 17 0x43653210215365322130321081632153613260322130321021532130321021303210))).map Grid.toRows)
private def box18976_4_gram1_run0 : Option (Grid 12) := box18976_4_gram1_run0Rows.map Grid.ofRows
private theorem box18976_4_gram1_run0_eq : (box18976_4_gram0_left.bind (run row18976Orientation.signs 17 0x43653210215365322130321081632153613260322130321021532130321021303210)) = box18976_4_gram1_run0 := by decide +kernel

private theorem box18976_4_gram1_run : box18976_4_gram0_left.bind (run row18976Orientation.signs 17 0x43653210215365322130321081632153613260322130321021532130321021303210) = box18976_4_gram1_run0 :=
  box18976_4_gram1_run0_eq

private def box18976_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram1_run0 0 0 3 4 (146872319593439) false).map Grid.toRows)
private def box18976_4_gram1_left : Option (Grid 12) := box18976_4_gram1_leftRows.map Grid.ofRows
private theorem box18976_4_gram1_left_eq : splitChild? row18976Orientation.signs box18976_4_gram1_run0 0 0 3 4 (146872319593439) false = box18976_4_gram1_left := by decide +kernel

private def box18976_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram1_run0 0 0 3 4 (146872319593439) true).map Grid.toRows)
private def box18976_4_gram1_right : Option (Grid 12) := box18976_4_gram1_rightRows.map Grid.ofRows
private theorem box18976_4_gram1_right_eq : splitChild? row18976Orientation.signs box18976_4_gram1_run0 0 0 3 4 (146872319593439) true = box18976_4_gram1_right := by decide +kernel

private def box18976_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram1_left.bind (run row18976Orientation.signs 24 0x604242314365608453646354546342636453654365324031213032104286436582656354856354636453215365325341))).map Grid.toRows)
private def box18976_4_gram2_run0 : Option (Grid 12) := box18976_4_gram2_run0Rows.map Grid.ofRows
private theorem box18976_4_gram2_run0_eq : (box18976_4_gram1_left.bind (run row18976Orientation.signs 24 0x604242314365608453646354546342636453654365324031213032104286436582656354856354636453215365325341)) = box18976_4_gram2_run0 := by decide +kernel

private theorem box18976_4_gram2_run : box18976_4_gram1_left.bind (run row18976Orientation.signs 24 0x604242314365608453646354546342636453654365324031213032104286436582656354856354636453215365325341) = box18976_4_gram2_run0 :=
  box18976_4_gram2_run0_eq

def box18976_4_gram2 : Tree 12 := .close 24 0x604242314365608453646354546342636453654365324031213032104286436582656354856354636453215365325341
private theorem box18976_4_gram2_checked : box18976_4_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box18976_4_gram2_run (by decide +kernel)

private def box18976_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram1_right.bind (run row18976Orientation.signs 5 0x64316184814364314031))).map Grid.toRows)
private def box18976_4_gram3_run0 : Option (Grid 12) := box18976_4_gram3_run0Rows.map Grid.ofRows
private theorem box18976_4_gram3_run0_eq : (box18976_4_gram1_right.bind (run row18976Orientation.signs 5 0x64316184814364314031)) = box18976_4_gram3_run0 := by decide +kernel

private theorem box18976_4_gram3_run : box18976_4_gram1_right.bind (run row18976Orientation.signs 5 0x64316184814364314031) = box18976_4_gram3_run0 :=
  box18976_4_gram3_run0_eq

private def box18976_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram3_run0 0 0 4 5 (68282247473649) false).map Grid.toRows)
private def box18976_4_gram3_left : Option (Grid 12) := box18976_4_gram3_leftRows.map Grid.ofRows
private theorem box18976_4_gram3_left_eq : splitChild? row18976Orientation.signs box18976_4_gram3_run0 0 0 4 5 (68282247473649) false = box18976_4_gram3_left := by decide +kernel

private def box18976_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram3_run0 0 0 4 5 (68282247473649) true).map Grid.toRows)
private def box18976_4_gram3_right : Option (Grid 12) := box18976_4_gram3_rightRows.map Grid.ofRows
private theorem box18976_4_gram3_right_eq : splitChild? row18976Orientation.signs box18976_4_gram3_run0 0 0 4 5 (68282247473649) true = box18976_4_gram3_right := by decide +kernel

private theorem box18976_4_gram4_run : box18976_4_gram3_left.bind (run row18976Orientation.signs 0 0x0) = box18976_4_gram3_left :=
  run_from_zero row18976Orientation.signs 0 box18976_4_gram3_left

private def box18976_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram3_left 0 0 3 4 (176253691133308) false).map Grid.toRows)
private def box18976_4_gram4_left : Option (Grid 12) := box18976_4_gram4_leftRows.map Grid.ofRows
private theorem box18976_4_gram4_left_eq : splitChild? row18976Orientation.signs box18976_4_gram3_left 0 0 3 4 (176253691133308) false = box18976_4_gram4_left := by decide +kernel

private def box18976_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram3_left 0 0 3 4 (176253691133308) true).map Grid.toRows)
private def box18976_4_gram4_right : Option (Grid 12) := box18976_4_gram4_rightRows.map Grid.ofRows
private theorem box18976_4_gram4_right_eq : splitChild? row18976Orientation.signs box18976_4_gram3_left 0 0 3 4 (176253691133308) true = box18976_4_gram4_right := by decide +kernel

private def box18976_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram4_left.bind (run row18976Orientation.signs 14 0x31606320326561846084536463545463645365438143653253414031))).map Grid.toRows)
private def box18976_4_gram5_run0 : Option (Grid 12) := box18976_4_gram5_run0Rows.map Grid.ofRows
private theorem box18976_4_gram5_run0_eq : (box18976_4_gram4_left.bind (run row18976Orientation.signs 14 0x31606320326561846084536463545463645365438143653253414031)) = box18976_4_gram5_run0 := by decide +kernel

private theorem box18976_4_gram5_run : box18976_4_gram4_left.bind (run row18976Orientation.signs 14 0x31606320326561846084536463545463645365438143653253414031) = box18976_4_gram5_run0 :=
  box18976_4_gram5_run0_eq

def box18976_4_gram5 : Tree 12 := .close 14 0x31606320326561846084536463545463645365438143653253414031
private theorem box18976_4_gram5_checked : box18976_4_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box18976_4_gram5_run (by decide +kernel)

private def box18976_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram4_right.bind (run row18976Orientation.signs 8 0x81636132632121303210216361848143))).map Grid.toRows)
private def box18976_4_gram6_run0 : Option (Grid 12) := box18976_4_gram6_run0Rows.map Grid.ofRows
private theorem box18976_4_gram6_run0_eq : (box18976_4_gram4_right.bind (run row18976Orientation.signs 8 0x81636132632121303210216361848143)) = box18976_4_gram6_run0 := by decide +kernel

private theorem box18976_4_gram6_run : box18976_4_gram4_right.bind (run row18976Orientation.signs 8 0x81636132632121303210216361848143) = box18976_4_gram6_run0 :=
  box18976_4_gram6_run0_eq

def box18976_4_gram6 : Tree 12 := .close 8 0x81636132632121303210216361848143
private theorem box18976_4_gram6_checked : box18976_4_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box18976_4_gram6_run (by decide +kernel)

def box18976_4_gram4 : Tree 12 := .split 0 0x0 3 4 (176253691133308) box18976_4_gram5 box18976_4_gram6
private theorem box18976_4_gram4_checked : box18976_4_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box18976_4_gram4_run box18976_4_gram4_left_eq box18976_4_gram4_right_eq box18976_4_gram5_checked box18976_4_gram6_checked

private def box18976_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram3_right.bind (run row18976Orientation.signs 32 0x504140314321502121303210428621636431632182402130321042868265618481632163653261324051643142315021854021303210428661848163216361326431502121303210618481632153613221303210215353415041))).map Grid.toRows)
private def box18976_4_gram7_run0 : Option (Grid 12) := box18976_4_gram7_run0Rows.map Grid.ofRows
private theorem box18976_4_gram7_run0_eq : (box18976_4_gram3_right.bind (run row18976Orientation.signs 32 0x504140314321502121303210428621636431632182402130321042868265618481632163653261324051643142315021854021303210428661848163216361326431502121303210618481632153613221303210215353415041)) = box18976_4_gram7_run0 := by decide +kernel

private def box18976_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram7_run0.bind (run row18976Orientation.signs 13 0x5041403143215021213032104286216364316321824021303210))).map Grid.toRows)
private def box18976_4_gram7_run32 : Option (Grid 12) := box18976_4_gram7_run32Rows.map Grid.ofRows
private theorem box18976_4_gram7_run32_eq : (box18976_4_gram7_run0.bind (run row18976Orientation.signs 13 0x5041403143215021213032104286216364316321824021303210)) = box18976_4_gram7_run32 := by decide +kernel

private theorem box18976_4_gram7_run : box18976_4_gram3_right.bind (run row18976Orientation.signs 45 0x504140314321502121303210428621636431632182402130321042868265618481632163653261324051643142315021854021303210428661848163216361326431502121303210618481632153613221303210215353415041) = box18976_4_gram7_run32 :=
  run_from_eq row18976Orientation.signs 32 13 0x504140314321502121303210428621636431632182402130321042868265618481632163653261324051643142315021854021303210428661848163216361326431502121303210618481632153613221303210215353415041 box18976_4_gram7_run0_eq (box18976_4_gram7_run32_eq)

def box18976_4_gram7 : Tree 12 := .close 45 0x504140314321502121303210428621636431632182402130321042868265618481632163653261324051643142315021854021303210428661848163216361326431502121303210618481632153613221303210215353415041
private theorem box18976_4_gram7_checked : box18976_4_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box18976_4_gram7_run (by decide +kernel)

def box18976_4_gram3 : Tree 12 := .split 5 0x64316184814364314031 4 5 (68282247473649) box18976_4_gram4 box18976_4_gram7
private theorem box18976_4_gram3_checked : box18976_4_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_4_gram3_run box18976_4_gram3_left_eq box18976_4_gram3_right_eq box18976_4_gram4_checked box18976_4_gram7_checked

def box18976_4_gram1 : Tree 12 := .split 17 0x43653210215365322130321081632153613260322130321021532130321021303210 3 4 (146872319593439) box18976_4_gram2 box18976_4_gram3
private theorem box18976_4_gram1_checked : box18976_4_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_4_gram1_run box18976_4_gram1_left_eq box18976_4_gram1_right_eq box18976_4_gram2_checked box18976_4_gram3_checked

private def box18976_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram0_right.bind (run row18976Orientation.signs 28 0x213032102153b052613242b1ba21502121303210b25442532153a152603242b121303210b254215342312130321043852153425121303210))).map Grid.toRows)
private def box18976_4_gram8_run0 : Option (Grid 12) := box18976_4_gram8_run0Rows.map Grid.ofRows
private theorem box18976_4_gram8_run0_eq : (box18976_4_gram0_right.bind (run row18976Orientation.signs 28 0x213032102153b052613242b1ba21502121303210b25442532153a152603242b121303210b254215342312130321043852153425121303210)) = box18976_4_gram8_run0 := by decide +kernel

private theorem box18976_4_gram8_run : box18976_4_gram0_right.bind (run row18976Orientation.signs 28 0x213032102153b052613242b1ba21502121303210b25442532153a152603242b121303210b254215342312130321043852153425121303210) = box18976_4_gram8_run0 :=
  box18976_4_gram8_run0_eq

private def box18976_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram8_run0 0 0 3 4 (135905652598457) false).map Grid.toRows)
private def box18976_4_gram8_left : Option (Grid 12) := box18976_4_gram8_leftRows.map Grid.ofRows
private theorem box18976_4_gram8_left_eq : splitChild? row18976Orientation.signs box18976_4_gram8_run0 0 0 3 4 (135905652598457) false = box18976_4_gram8_left := by decide +kernel

private def box18976_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram8_run0 0 0 3 4 (135905652598457) true).map Grid.toRows)
private def box18976_4_gram8_right : Option (Grid 12) := box18976_4_gram8_rightRows.map Grid.ofRows
private theorem box18976_4_gram8_right_eq : splitChild? row18976Orientation.signs box18976_4_gram8_run0 0 0 3 4 (135905652598457) true = box18976_4_gram8_right := by decide +kernel

private def box18976_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram8_left.bind (run row18976Orientation.signs 3 0x8143b043b341))).map Grid.toRows)
private def box18976_4_gram9_run0 : Option (Grid 12) := box18976_4_gram9_run0Rows.map Grid.ofRows
private theorem box18976_4_gram9_run0_eq : (box18976_4_gram8_left.bind (run row18976Orientation.signs 3 0x8143b043b341)) = box18976_4_gram9_run0 := by decide +kernel

private theorem box18976_4_gram9_run : box18976_4_gram8_left.bind (run row18976Orientation.signs 3 0x8143b043b341) = box18976_4_gram9_run0 :=
  box18976_4_gram9_run0_eq

private def box18976_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram9_run0 0 0 4 5 (155125421192489) false).map Grid.toRows)
private def box18976_4_gram9_left : Option (Grid 12) := box18976_4_gram9_leftRows.map Grid.ofRows
private theorem box18976_4_gram9_left_eq : splitChild? row18976Orientation.signs box18976_4_gram9_run0 0 0 4 5 (155125421192489) false = box18976_4_gram9_left := by decide +kernel

private def box18976_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram9_run0 0 0 4 5 (155125421192489) true).map Grid.toRows)
private def box18976_4_gram9_right : Option (Grid 12) := box18976_4_gram9_rightRows.map Grid.ofRows
private theorem box18976_4_gram9_right_eq : splitChild? row18976Orientation.signs box18976_4_gram9_run0 0 0 4 5 (155125421192489) true = box18976_4_gram9_right := by decide +kernel

private def box18976_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram9_left.bind (run row18976Orientation.signs 6 0x6184915464534253a4514051))).map Grid.toRows)
private def box18976_4_gram10_run0 : Option (Grid 12) := box18976_4_gram10_run0Rows.map Grid.ofRows
private theorem box18976_4_gram10_run0_eq : (box18976_4_gram9_left.bind (run row18976Orientation.signs 6 0x6184915464534253a4514051)) = box18976_4_gram10_run0 := by decide +kernel

private theorem box18976_4_gram10_run : box18976_4_gram9_left.bind (run row18976Orientation.signs 6 0x6184915464534253a4514051) = box18976_4_gram10_run0 :=
  box18976_4_gram10_run0_eq

private def box18976_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram10_run0 0 0 3 4 (101040947561097) false).map Grid.toRows)
private def box18976_4_gram10_left : Option (Grid 12) := box18976_4_gram10_leftRows.map Grid.ofRows
private theorem box18976_4_gram10_left_eq : splitChild? row18976Orientation.signs box18976_4_gram10_run0 0 0 3 4 (101040947561097) false = box18976_4_gram10_left := by decide +kernel

private def box18976_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_4_gram10_run0 0 0 3 4 (101040947561097) true).map Grid.toRows)
private def box18976_4_gram10_right : Option (Grid 12) := box18976_4_gram10_rightRows.map Grid.ofRows
private theorem box18976_4_gram10_right_eq : splitChild? row18976Orientation.signs box18976_4_gram10_run0 0 0 3 4 (101040947561097) true = box18976_4_gram10_right := by decide +kernel

private def box18976_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram10_left.bind (run row18976Orientation.signs 31 0x63a9a3b7ba53b342a3429342a63242b19361b2403240213063203210a3b792a6438521b4a6946184608442636453b243b0436532b341934153414031b340))).map Grid.toRows)
private def box18976_4_gram11_run0 : Option (Grid 12) := box18976_4_gram11_run0Rows.map Grid.ofRows
private theorem box18976_4_gram11_run0_eq : (box18976_4_gram10_left.bind (run row18976Orientation.signs 31 0x63a9a3b7ba53b342a3429342a63242b19361b2403240213063203210a3b792a6438521b4a6946184608442636453b243b0436532b341934153414031b340)) = box18976_4_gram11_run0 := by decide +kernel

private theorem box18976_4_gram11_run : box18976_4_gram10_left.bind (run row18976Orientation.signs 31 0x63a9a3b7ba53b342a3429342a63242b19361b2403240213063203210a3b792a6438521b4a6946184608442636453b243b0436532b341934153414031b340) = box18976_4_gram11_run0 :=
  box18976_4_gram11_run0_eq

def box18976_4_gram11 : Tree 12 := .close 31 0x63a9a3b7ba53b342a3429342a63242b19361b2403240213063203210a3b792a6438521b4a6946184608442636453b243b0436532b341934153414031b340
private theorem box18976_4_gram11_checked : box18976_4_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box18976_4_gram11_run (by decide +kernel)

private def box18976_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram10_right.bind (run row18976Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031))).map Grid.toRows)
private def box18976_4_gram12_run0 : Option (Grid 12) := box18976_4_gram12_run0Rows.map Grid.ofRows
private theorem box18976_4_gram12_run0_eq : (box18976_4_gram10_right.bind (run row18976Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031)) = box18976_4_gram12_run0 := by decide +kernel

private theorem box18976_4_gram12_run : box18976_4_gram10_right.bind (run row18976Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031) = box18976_4_gram12_run0 :=
  box18976_4_gram12_run0_eq

def box18976_4_gram12 : Tree 12 := .close 15 0x643242316321432142602130321061846084426321538143534164314031
private theorem box18976_4_gram12_checked : box18976_4_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box18976_4_gram12_run (by decide +kernel)

def box18976_4_gram10 : Tree 12 := .split 6 0x6184915464534253a4514051 3 4 (101040947561097) box18976_4_gram11 box18976_4_gram12
private theorem box18976_4_gram10_checked : box18976_4_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box18976_4_gram10_run box18976_4_gram10_left_eq box18976_4_gram10_right_eq box18976_4_gram11_checked box18976_4_gram12_checked

private def box18976_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram9_right.bind (run row18976Orientation.signs 10 0x543232515341423121303210438521b4b2544253))).map Grid.toRows)
private def box18976_4_gram13_run0 : Option (Grid 12) := box18976_4_gram13_run0Rows.map Grid.ofRows
private theorem box18976_4_gram13_run0_eq : (box18976_4_gram9_right.bind (run row18976Orientation.signs 10 0x543232515341423121303210438521b4b2544253)) = box18976_4_gram13_run0 := by decide +kernel

private theorem box18976_4_gram13_run : box18976_4_gram9_right.bind (run row18976Orientation.signs 10 0x543232515341423121303210438521b4b2544253) = box18976_4_gram13_run0 :=
  box18976_4_gram13_run0_eq

def box18976_4_gram13 : Tree 12 := .close 10 0x543232515341423121303210438521b4b2544253
private theorem box18976_4_gram13_checked : box18976_4_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box18976_4_gram13_run (by decide +kernel)

def box18976_4_gram9 : Tree 12 := .split 3 0x8143b043b341 4 5 (155125421192489) box18976_4_gram10 box18976_4_gram13
private theorem box18976_4_gram9_checked : box18976_4_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box18976_4_gram9_run box18976_4_gram9_left_eq box18976_4_gram9_right_eq box18976_4_gram10_checked box18976_4_gram13_checked

private def box18976_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_4_gram8_right.bind (run row18976Orientation.signs 21 0x64a9a496a694a452a632643264314231213043103210a3b742532153b35240515341b254543242314031))).map Grid.toRows)
private def box18976_4_gram14_run0 : Option (Grid 12) := box18976_4_gram14_run0Rows.map Grid.ofRows
private theorem box18976_4_gram14_run0_eq : (box18976_4_gram8_right.bind (run row18976Orientation.signs 21 0x64a9a496a694a452a632643264314231213043103210a3b742532153b35240515341b254543242314031)) = box18976_4_gram14_run0 := by decide +kernel

private theorem box18976_4_gram14_run : box18976_4_gram8_right.bind (run row18976Orientation.signs 21 0x64a9a496a694a452a632643264314231213043103210a3b742532153b35240515341b254543242314031) = box18976_4_gram14_run0 :=
  box18976_4_gram14_run0_eq

def box18976_4_gram14 : Tree 12 := .close 21 0x64a9a496a694a452a632643264314231213043103210a3b742532153b35240515341b254543242314031
private theorem box18976_4_gram14_checked : box18976_4_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box18976_4_gram14_run (by decide +kernel)

def box18976_4_gram8 : Tree 12 := .split 28 0x213032102153b052613242b1ba21502121303210b25442532153a152603242b121303210b254215342312130321043852153425121303210 3 4 (135905652598457) box18976_4_gram9 box18976_4_gram14
private theorem box18976_4_gram8_checked : box18976_4_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_4_gram8_run box18976_4_gram8_left_eq box18976_4_gram8_right_eq box18976_4_gram9_checked box18976_4_gram14_checked

def box18976_4_gram0 : Tree 12 := .split 12 0x215361526532213032102153213032106153215321303210 4 5 (114066519206825) box18976_4_gram1 box18976_4_gram8
private theorem box18976_4_gram0_checked : box18976_4_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_4_start = true :=
  Tree.checkToFrom_split_eq box18976_4_gram0_run box18976_4_gram0_left_eq box18976_4_gram0_right_eq box18976_4_gram1_checked box18976_4_gram8_checked

def box18976_4 : CoherenceTree 12 := .box box18976_4_gram0

theorem box18976_4_checked : box18976_4.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box18976_4_gram0)
    box18976_4_start_eq box18976_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
