module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box19932_13_start : Option (Grid 12) := box19932_13_startRows.map Grid.ofRows
private theorem box19932_13_start_eq : (some (angleStart row19932Pattern row19932Cuts (209329421742506, 209698857649439))) = box19932_13_start := by decide +kernel

private def box19932_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_start.bind (run row19932Orientation.signs 19 0x2130321021303210215365b22130321021532130321063a795b6a97421533251753121303210))).map Grid.toRows)
private def box19932_13_gram0_run0 : Option (Grid 12) := box19932_13_gram0_run0Rows.map Grid.ofRows
private theorem box19932_13_gram0_run0_eq : (box19932_13_start.bind (run row19932Orientation.signs 19 0x2130321021303210215365b22130321021532130321063a795b6a97421533251753121303210)) = box19932_13_gram0_run0 := by decide +kernel

private theorem box19932_13_gram0_run : box19932_13_start.bind (run row19932Orientation.signs 19 0x2130321021303210215365b22130321021532130321063a795b6a97421533251753121303210) = box19932_13_gram0_run0 :=
  box19932_13_gram0_run0_eq

private def box19932_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram0_run0 0 0 3 6 (104701788894059) false).map Grid.toRows)
private def box19932_13_gram0_left : Option (Grid 12) := box19932_13_gram0_leftRows.map Grid.ofRows
private theorem box19932_13_gram0_left_eq : splitChild? row19932Orientation.signs box19932_13_gram0_run0 0 0 3 6 (104701788894059) false = box19932_13_gram0_left := by decide +kernel

private def box19932_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram0_run0 0 0 3 6 (104701788894059) true).map Grid.toRows)
private def box19932_13_gram0_right : Option (Grid 12) := box19932_13_gram0_rightRows.map Grid.ofRows
private theorem box19932_13_gram0_right_eq : splitChild? row19932Orientation.signs box19932_13_gram0_run0 0 0 3 6 (104701788894059) true = box19932_13_gram0_right := by decide +kernel

private def box19932_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram0_left.bind (run row19932Orientation.signs 19 0x6032502121303210215321303210215321303210215321303210215332102130321061532153))).map Grid.toRows)
private def box19932_13_gram1_run0 : Option (Grid 12) := box19932_13_gram1_run0Rows.map Grid.ofRows
private theorem box19932_13_gram1_run0_eq : (box19932_13_gram0_left.bind (run row19932Orientation.signs 19 0x6032502121303210215321303210215321303210215321303210215332102130321061532153)) = box19932_13_gram1_run0 := by decide +kernel

private theorem box19932_13_gram1_run : box19932_13_gram0_left.bind (run row19932Orientation.signs 19 0x6032502121303210215321303210215321303210215321303210215332102130321061532153) = box19932_13_gram1_run0 :=
  box19932_13_gram1_run0_eq

private def box19932_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram1_run0 0 0 0 6 (119753724410626) false).map Grid.toRows)
private def box19932_13_gram1_left : Option (Grid 12) := box19932_13_gram1_leftRows.map Grid.ofRows
private theorem box19932_13_gram1_left_eq : splitChild? row19932Orientation.signs box19932_13_gram1_run0 0 0 0 6 (119753724410626) false = box19932_13_gram1_left := by decide +kernel

private def box19932_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram1_run0 0 0 0 6 (119753724410626) true).map Grid.toRows)
private def box19932_13_gram1_right : Option (Grid 12) := box19932_13_gram1_rightRows.map Grid.ofRows
private theorem box19932_13_gram1_right_eq : splitChild? row19932Orientation.signs box19932_13_gram1_run0 0 0 0 6 (119753724410626) true = box19932_13_gram1_right := by decide +kernel

private def box19932_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram1_left.bind (run row19932Orientation.signs 32 0x30616351605165315031536061305063615360536532536163515031536061305063615360536532536163515360613032105063615321536532603253616351536061303210615321536032536163515360613021303210615321536532536163516130))).map Grid.toRows)
private def box19932_13_gram2_run0 : Option (Grid 12) := box19932_13_gram2_run0Rows.map Grid.ofRows
private theorem box19932_13_gram2_run0_eq : (box19932_13_gram1_left.bind (run row19932Orientation.signs 32 0x30616351605165315031536061305063615360536532536163515031536061305063615360536532536163515360613032105063615321536532603253616351536061303210615321536032536163515360613021303210615321536532536163516130)) = box19932_13_gram2_run0 := by decide +kernel

private def box19932_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram2_run0.bind (run row19932Orientation.signs 18 0x306163516051653150315360613050636153605365325361635150315360613050636153))).map Grid.toRows)
private def box19932_13_gram2_run32 : Option (Grid 12) := box19932_13_gram2_run32Rows.map Grid.ofRows
private theorem box19932_13_gram2_run32_eq : (box19932_13_gram2_run0.bind (run row19932Orientation.signs 18 0x306163516051653150315360613050636153605365325361635150315360613050636153)) = box19932_13_gram2_run32 := by decide +kernel

private theorem box19932_13_gram2_run : box19932_13_gram1_left.bind (run row19932Orientation.signs 50 0x30616351605165315031536061305063615360536532536163515031536061305063615360536532536163515360613032105063615321536532603253616351536061303210615321536032536163515360613021303210615321536532536163516130) = box19932_13_gram2_run32 :=
  run_from_eq row19932Orientation.signs 32 18 0x30616351605165315031536061305063615360536532536163515031536061305063615360536532536163515360613032105063615321536532603253616351536061303210615321536032536163515360613021303210615321536532536163516130 box19932_13_gram2_run0_eq (box19932_13_gram2_run32_eq)

def box19932_13_gram2 : Tree 12 := .close 50 0x30616351605165315031536061305063615360536532536163515031536061305063615360536532536163515360613032105063615321536532603253616351536061303210615321536032536163515360613021303210615321536532536163516130
private theorem box19932_13_gram2_checked : box19932_13_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_13_gram2_run (by decide +kernel)

private def box19932_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram1_right.bind (run row19932Orientation.signs 1 0x5062))).map Grid.toRows)
private def box19932_13_gram3_run0 : Option (Grid 12) := box19932_13_gram3_run0Rows.map Grid.ofRows
private theorem box19932_13_gram3_run0_eq : (box19932_13_gram1_right.bind (run row19932Orientation.signs 1 0x5062)) = box19932_13_gram3_run0 := by decide +kernel

private theorem box19932_13_gram3_run : box19932_13_gram1_right.bind (run row19932Orientation.signs 1 0x5062) = box19932_13_gram3_run0 :=
  box19932_13_gram3_run0_eq

private def box19932_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram3_run0 0 0 3 6 (67289080423830) false).map Grid.toRows)
private def box19932_13_gram3_left : Option (Grid 12) := box19932_13_gram3_leftRows.map Grid.ofRows
private theorem box19932_13_gram3_left_eq : splitChild? row19932Orientation.signs box19932_13_gram3_run0 0 0 3 6 (67289080423830) false = box19932_13_gram3_left := by decide +kernel

private def box19932_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram3_run0 0 0 3 6 (67289080423830) true).map Grid.toRows)
private def box19932_13_gram3_right : Option (Grid 12) := box19932_13_gram3_rightRows.map Grid.ofRows
private theorem box19932_13_gram3_right_eq : splitChild? row19932Orientation.signs box19932_13_gram3_run0 0 0 3 6 (67289080423830) true = box19932_13_gram3_right := by decide +kernel

private def box19932_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram3_left.bind (run row19932Orientation.signs 1 0x6532))).map Grid.toRows)
private def box19932_13_gram4_run0 : Option (Grid 12) := box19932_13_gram4_run0Rows.map Grid.ofRows
private theorem box19932_13_gram4_run0_eq : (box19932_13_gram3_left.bind (run row19932Orientation.signs 1 0x6532)) = box19932_13_gram4_run0 := by decide +kernel

private theorem box19932_13_gram4_run : box19932_13_gram3_left.bind (run row19932Orientation.signs 1 0x6532) = box19932_13_gram4_run0 :=
  box19932_13_gram4_run0_eq

private def box19932_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram4_run0 0 0 0 6 (154370970374766) false).map Grid.toRows)
private def box19932_13_gram4_left : Option (Grid 12) := box19932_13_gram4_leftRows.map Grid.ofRows
private theorem box19932_13_gram4_left_eq : splitChild? row19932Orientation.signs box19932_13_gram4_run0 0 0 0 6 (154370970374766) false = box19932_13_gram4_left := by decide +kernel

private def box19932_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram4_run0 0 0 0 6 (154370970374766) true).map Grid.toRows)
private def box19932_13_gram4_right : Option (Grid 12) := box19932_13_gram4_rightRows.map Grid.ofRows
private theorem box19932_13_gram4_right_eq : splitChild? row19932Orientation.signs box19932_13_gram4_run0 0 0 0 6 (154370970374766) true = box19932_13_gram4_right := by decide +kernel

private theorem box19932_13_gram5_run : box19932_13_gram4_left.bind (run row19932Orientation.signs 0 0x0) = box19932_13_gram4_left :=
  run_from_zero row19932Orientation.signs 0 box19932_13_gram4_left

private def box19932_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram4_left 0 0 3 6 (48582726188716) false).map Grid.toRows)
private def box19932_13_gram5_left : Option (Grid 12) := box19932_13_gram5_leftRows.map Grid.ofRows
private theorem box19932_13_gram5_left_eq : splitChild? row19932Orientation.signs box19932_13_gram4_left 0 0 3 6 (48582726188716) false = box19932_13_gram5_left := by decide +kernel

private def box19932_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram4_left 0 0 3 6 (48582726188716) true).map Grid.toRows)
private def box19932_13_gram5_right : Option (Grid 12) := box19932_13_gram5_rightRows.map Grid.ofRows
private theorem box19932_13_gram5_right_eq : splitChild? row19932Orientation.signs box19932_13_gram4_left 0 0 3 6 (48582726188716) true = box19932_13_gram5_right := by decide +kernel

private def box19932_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram5_left.bind (run row19932Orientation.signs 26 0x219691742130321097a6a9409074615321539062927153619031917472639175936595746153547153617260a076617375637063))).map Grid.toRows)
private def box19932_13_gram6_run0 : Option (Grid 12) := box19932_13_gram6_run0Rows.map Grid.ofRows
private theorem box19932_13_gram6_run0_eq : (box19932_13_gram5_left.bind (run row19932Orientation.signs 26 0x219691742130321097a6a9409074615321539062927153619031917472639175936595746153547153617260a076617375637063)) = box19932_13_gram6_run0 := by decide +kernel

private theorem box19932_13_gram6_run : box19932_13_gram5_left.bind (run row19932Orientation.signs 26 0x219691742130321097a6a9409074615321539062927153619031917472639175936595746153547153617260a076617375637063) = box19932_13_gram6_run0 :=
  box19932_13_gram6_run0_eq

private def box19932_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram6_run0 0 0 0 6 (137062347392696) false).map Grid.toRows)
private def box19932_13_gram6_left : Option (Grid 12) := box19932_13_gram6_leftRows.map Grid.ofRows
private theorem box19932_13_gram6_left_eq : splitChild? row19932Orientation.signs box19932_13_gram6_run0 0 0 0 6 (137062347392696) false = box19932_13_gram6_left := by decide +kernel

private def box19932_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_13_gram6_run0 0 0 0 6 (137062347392696) true).map Grid.toRows)
private def box19932_13_gram6_right : Option (Grid 12) := box19932_13_gram6_rightRows.map Grid.ofRows
private theorem box19932_13_gram6_right_eq : splitChild? row19932Orientation.signs box19932_13_gram6_run0 0 0 0 6 (137062347392696) true = box19932_13_gram6_right := by decide +kernel

private def box19932_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram6_left.bind (run row19932Orientation.signs 3 0x653153606130))).map Grid.toRows)
private def box19932_13_gram7_run0 : Option (Grid 12) := box19932_13_gram7_run0Rows.map Grid.ofRows
private theorem box19932_13_gram7_run0_eq : (box19932_13_gram6_left.bind (run row19932Orientation.signs 3 0x653153606130)) = box19932_13_gram7_run0 := by decide +kernel

private theorem box19932_13_gram7_run : box19932_13_gram6_left.bind (run row19932Orientation.signs 3 0x653153606130) = box19932_13_gram7_run0 :=
  box19932_13_gram7_run0_eq

def box19932_13_gram7 : Tree 12 := .close 3 0x653153606130
private theorem box19932_13_gram7_checked : box19932_13_gram7.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box19932_13_gram7_run (by decide +kernel)

private def box19932_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram6_right.bind (run row19932Orientation.signs 18 0x105353625361325153602130321021965063615353625062653253613260613021303210))).map Grid.toRows)
private def box19932_13_gram8_run0 : Option (Grid 12) := box19932_13_gram8_run0Rows.map Grid.ofRows
private theorem box19932_13_gram8_run0_eq : (box19932_13_gram6_right.bind (run row19932Orientation.signs 18 0x105353625361325153602130321021965063615353625062653253613260613021303210)) = box19932_13_gram8_run0 := by decide +kernel

private theorem box19932_13_gram8_run : box19932_13_gram6_right.bind (run row19932Orientation.signs 18 0x105353625361325153602130321021965063615353625062653253613260613021303210) = box19932_13_gram8_run0 :=
  box19932_13_gram8_run0_eq

def box19932_13_gram8 : Tree 12 := .close 18 0x105353625361325153602130321021965063615353625062653253613260613021303210
private theorem box19932_13_gram8_checked : box19932_13_gram8.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box19932_13_gram8_run (by decide +kernel)

def box19932_13_gram6 : Tree 12 := .split 26 0x219691742130321097a6a9409074615321539062927153619031917472639175936595746153547153617260a076617375637063 0 6 (137062347392696) box19932_13_gram7 box19932_13_gram8
private theorem box19932_13_gram6_checked : box19932_13_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box19932_13_gram6_run box19932_13_gram6_left_eq box19932_13_gram6_right_eq box19932_13_gram7_checked box19932_13_gram8_checked

private def box19932_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram5_right.bind (run row19932Orientation.signs 10 0x6310615353626052321050632153536153606130))).map Grid.toRows)
private def box19932_13_gram9_run0 : Option (Grid 12) := box19932_13_gram9_run0Rows.map Grid.ofRows
private theorem box19932_13_gram9_run0_eq : (box19932_13_gram5_right.bind (run row19932Orientation.signs 10 0x6310615353626052321050632153536153606130)) = box19932_13_gram9_run0 := by decide +kernel

private theorem box19932_13_gram9_run : box19932_13_gram5_right.bind (run row19932Orientation.signs 10 0x6310615353626052321050632153536153606130) = box19932_13_gram9_run0 :=
  box19932_13_gram9_run0_eq

def box19932_13_gram9 : Tree 12 := .close 10 0x6310615353626052321050632153536153606130
private theorem box19932_13_gram9_checked : box19932_13_gram9.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box19932_13_gram9_run (by decide +kernel)

def box19932_13_gram5 : Tree 12 := .split 0 0x0 3 6 (48582726188716) box19932_13_gram6 box19932_13_gram9
private theorem box19932_13_gram5_checked : box19932_13_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box19932_13_gram5_run box19932_13_gram5_left_eq box19932_13_gram5_right_eq box19932_13_gram6_checked box19932_13_gram9_checked

private def box19932_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062))).map Grid.toRows)
private def box19932_13_gram10_run0 : Option (Grid 12) := box19932_13_gram10_run0Rows.map Grid.ofRows
private theorem box19932_13_gram10_run0_eq : (box19932_13_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062)) = box19932_13_gram10_run0 := by decide +kernel

private theorem box19932_13_gram10_run : box19932_13_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062) = box19932_13_gram10_run0 :=
  box19932_13_gram10_run0_eq

def box19932_13_gram10 : Tree 12 := .close 5 0x50212130321021505062
private theorem box19932_13_gram10_checked : box19932_13_gram10.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box19932_13_gram10_run (by decide +kernel)

def box19932_13_gram4 : Tree 12 := .split 1 0x6532 0 6 (154370970374766) box19932_13_gram5 box19932_13_gram10
private theorem box19932_13_gram4_checked : box19932_13_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box19932_13_gram4_run box19932_13_gram4_left_eq box19932_13_gram4_right_eq box19932_13_gram5_checked box19932_13_gram10_checked

private def box19932_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362))).map Grid.toRows)
private def box19932_13_gram11_run0 : Option (Grid 12) := box19932_13_gram11_run0Rows.map Grid.ofRows
private theorem box19932_13_gram11_run0_eq : (box19932_13_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362)) = box19932_13_gram11_run0 := by decide +kernel

private theorem box19932_13_gram11_run : box19932_13_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362) = box19932_13_gram11_run0 :=
  box19932_13_gram11_run0_eq

def box19932_13_gram11 : Tree 12 := .close 5 0x53626532321021535362
private theorem box19932_13_gram11_checked : box19932_13_gram11.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_13_gram11_run (by decide +kernel)

def box19932_13_gram3 : Tree 12 := .split 1 0x5062 3 6 (67289080423830) box19932_13_gram4 box19932_13_gram11
private theorem box19932_13_gram3_checked : box19932_13_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_13_gram3_run box19932_13_gram3_left_eq box19932_13_gram3_right_eq box19932_13_gram4_checked box19932_13_gram11_checked

def box19932_13_gram1 : Tree 12 := .split 19 0x6032502121303210215321303210215321303210215321303210215332102130321061532153 0 6 (119753724410626) box19932_13_gram2 box19932_13_gram3
private theorem box19932_13_gram1_checked : box19932_13_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_13_gram1_run box19932_13_gram1_left_eq box19932_13_gram1_right_eq box19932_13_gram2_checked box19932_13_gram3_checked

private def box19932_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_13_gram0_right.bind (run row19932Orientation.signs 20 0x605265325361605165315031502121306120321063a7a37661532153536260526532603250213210))).map Grid.toRows)
private def box19932_13_gram12_run0 : Option (Grid 12) := box19932_13_gram12_run0Rows.map Grid.ofRows
private theorem box19932_13_gram12_run0_eq : (box19932_13_gram0_right.bind (run row19932Orientation.signs 20 0x605265325361605165315031502121306120321063a7a37661532153536260526532603250213210)) = box19932_13_gram12_run0 := by decide +kernel

private theorem box19932_13_gram12_run : box19932_13_gram0_right.bind (run row19932Orientation.signs 20 0x605265325361605165315031502121306120321063a7a37661532153536260526532603250213210) = box19932_13_gram12_run0 :=
  box19932_13_gram12_run0_eq

def box19932_13_gram12 : Tree 12 := .close 20 0x605265325361605165315031502121306120321063a7a37661532153536260526532603250213210
private theorem box19932_13_gram12_checked : box19932_13_gram12.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_13_gram12_run (by decide +kernel)

def box19932_13_gram0 : Tree 12 := .split 19 0x2130321021303210215365b22130321021532130321063a795b6a97421533251753121303210 3 6 (104701788894059) box19932_13_gram1 box19932_13_gram12
private theorem box19932_13_gram0_checked : box19932_13_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_13_start = true :=
  Tree.checkToFrom_split_eq box19932_13_gram0_run box19932_13_gram0_left_eq box19932_13_gram0_right_eq box19932_13_gram1_checked box19932_13_gram12_checked

def box19932_13 : CoherenceTree 12 := .box box19932_13_gram0

theorem box19932_13_checked : box19932_13.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box19932_13_gram0)
    box19932_13_start_eq box19932_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
