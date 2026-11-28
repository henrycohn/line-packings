module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box21513_1_start : Option (Grid 12) := box21513_1_startRows.map Grid.ofRows
private theorem box21513_1_start_eq : (some (angleStart row21513Pattern row21513Cuts (204157319045446, 204526754952379))) = box21513_1_start := by decide +kernel

private def box21513_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_start.bind (run row21513Orientation.signs 13 0x2153543242312130321021534230213032104253215385313280))).map Grid.toRows)
private def box21513_1_gram0_run0 : Option (Grid 12) := box21513_1_gram0_run0Rows.map Grid.ofRows
private theorem box21513_1_gram0_run0_eq : (box21513_1_start.bind (run row21513Orientation.signs 13 0x2153543242312130321021534230213032104253215385313280)) = box21513_1_gram0_run0 := by decide +kernel

private theorem box21513_1_gram0_run : box21513_1_start.bind (run row21513Orientation.signs 13 0x2153543242312130321021534230213032104253215385313280) = box21513_1_gram0_run0 :=
  box21513_1_gram0_run0_eq

private def box21513_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram0_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box21513_1_gram0_left : Option (Grid 12) := box21513_1_gram0_leftRows.map Grid.ofRows
private theorem box21513_1_gram0_left_eq : splitChild? row21513Orientation.signs box21513_1_gram0_run0 0 0 4 7 (-109603744591010) false = box21513_1_gram0_left := by decide +kernel

private def box21513_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram0_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box21513_1_gram0_right : Option (Grid 12) := box21513_1_gram0_rightRows.map Grid.ofRows
private theorem box21513_1_gram0_right_eq : splitChild? row21513Orientation.signs box21513_1_gram0_run0 0 0 4 7 (-109603744591010) true = box21513_1_gram0_right := by decide +kernel

private def box21513_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram0_left.bind (run row21513Orientation.signs 11 0x42102130541032102153502121303210215321303210))).map Grid.toRows)
private def box21513_1_gram1_run0 : Option (Grid 12) := box21513_1_gram1_run0Rows.map Grid.ofRows
private theorem box21513_1_gram1_run0_eq : (box21513_1_gram0_left.bind (run row21513Orientation.signs 11 0x42102130541032102153502121303210215321303210)) = box21513_1_gram1_run0 := by decide +kernel

private theorem box21513_1_gram1_run : box21513_1_gram0_left.bind (run row21513Orientation.signs 11 0x42102130541032102153502121303210215321303210) = box21513_1_gram1_run0 :=
  box21513_1_gram1_run0_eq

private def box21513_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram1_run0 0 0 0 7 (121187472729976) false).map Grid.toRows)
private def box21513_1_gram1_left : Option (Grid 12) := box21513_1_gram1_leftRows.map Grid.ofRows
private theorem box21513_1_gram1_left_eq : splitChild? row21513Orientation.signs box21513_1_gram1_run0 0 0 0 7 (121187472729976) false = box21513_1_gram1_left := by decide +kernel

private def box21513_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram1_run0 0 0 0 7 (121187472729976) true).map Grid.toRows)
private def box21513_1_gram1_right : Option (Grid 12) := box21513_1_gram1_rightRows.map Grid.ofRows
private theorem box21513_1_gram1_right_eq : splitChild? row21513Orientation.signs box21513_1_gram1_run0 0 0 0 7 (121187472729976) true = box21513_1_gram1_right := by decide +kernel

private theorem box21513_1_gram2_run : box21513_1_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_1_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_1_gram1_left

private def box21513_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram1_left 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box21513_1_gram2_left : Option (Grid 12) := box21513_1_gram2_leftRows.map Grid.ofRows
private theorem box21513_1_gram2_left_eq : splitChild? row21513Orientation.signs box21513_1_gram1_left 0 0 4 7 (-157065249771695) false = box21513_1_gram2_left := by decide +kernel

private def box21513_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram1_left 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box21513_1_gram2_right : Option (Grid 12) := box21513_1_gram2_rightRows.map Grid.ofRows
private theorem box21513_1_gram2_right_eq : splitChild? row21513Orientation.signs box21513_1_gram1_left 0 0 4 7 (-157065249771695) true = box21513_1_gram2_right := by decide +kernel

private def box21513_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram2_left.bind (run row21513Orientation.signs 2 0x71947054))).map Grid.toRows)
private def box21513_1_gram3_run0 : Option (Grid 12) := box21513_1_gram3_run0Rows.map Grid.ofRows
private theorem box21513_1_gram3_run0_eq : (box21513_1_gram2_left.bind (run row21513Orientation.signs 2 0x71947054)) = box21513_1_gram3_run0 := by decide +kernel

private theorem box21513_1_gram3_run : box21513_1_gram2_left.bind (run row21513Orientation.signs 2 0x71947054) = box21513_1_gram3_run0 :=
  box21513_1_gram3_run0_eq

private def box21513_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram3_run0 0 0 0 7 (80083103291618) false).map Grid.toRows)
private def box21513_1_gram3_left : Option (Grid 12) := box21513_1_gram3_leftRows.map Grid.ofRows
private theorem box21513_1_gram3_left_eq : splitChild? row21513Orientation.signs box21513_1_gram3_run0 0 0 0 7 (80083103291618) false = box21513_1_gram3_left := by decide +kernel

private def box21513_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram3_run0 0 0 0 7 (80083103291618) true).map Grid.toRows)
private def box21513_1_gram3_right : Option (Grid 12) := box21513_1_gram3_rightRows.map Grid.ofRows
private theorem box21513_1_gram3_right_eq : splitChild? row21513Orientation.signs box21513_1_gram3_run0 0 0 0 7 (80083103291618) true = box21513_1_gram3_right := by decide +kernel

private def box21513_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram3_left.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_1_gram4_run0 : Option (Grid 12) := box21513_1_gram4_run0Rows.map Grid.ofRows
private theorem box21513_1_gram4_run0_eq : (box21513_1_gram3_left.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_1_gram4_run0 := by decide +kernel

private theorem box21513_1_gram4_run : box21513_1_gram3_left.bind (run row21513Orientation.signs 2 0x50415470) = box21513_1_gram4_run0 :=
  box21513_1_gram4_run0_eq

def box21513_1_gram4 : Tree 12 := .close 2 0x50415470
private theorem box21513_1_gram4_checked : box21513_1_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_1_gram4_run (by decide +kernel)

private def box21513_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram3_right.bind (run row21513Orientation.signs 32 0x724074204210429770429281423132402140213042104297214381329281324021304210429721438132928132402130429781329281423132402130429721538132928142313240213042104297928132402130421042972153928132402130421042979281324021304210215332404297928191747140))).map Grid.toRows)
private def box21513_1_gram5_run0 : Option (Grid 12) := box21513_1_gram5_run0Rows.map Grid.ofRows
private theorem box21513_1_gram5_run0_eq : (box21513_1_gram3_right.bind (run row21513Orientation.signs 32 0x724074204210429770429281423132402140213042104297214381329281324021304210429721438132928132402130429781329281423132402130429721538132928142313240213042104297928132402130421042972153928132402130421042979281324021304210215332404297928191747140)) = box21513_1_gram5_run0 := by decide +kernel

private def box21513_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram5_run0.bind (run row21513Orientation.signs 28 0x7240742042104297704292814231324021402130421042972143813292813240213042104297214381329281324021304297813292814231))).map Grid.toRows)
private def box21513_1_gram5_run32 : Option (Grid 12) := box21513_1_gram5_run32Rows.map Grid.ofRows
private theorem box21513_1_gram5_run32_eq : (box21513_1_gram5_run0.bind (run row21513Orientation.signs 28 0x7240742042104297704292814231324021402130421042972143813292813240213042104297214381329281324021304297813292814231)) = box21513_1_gram5_run32 := by decide +kernel

private theorem box21513_1_gram5_run : box21513_1_gram3_right.bind (run row21513Orientation.signs 60 0x724074204210429770429281423132402140213042104297214381329281324021304210429721438132928132402130429781329281423132402130429721538132928142313240213042104297928132402130421042972153928132402130421042979281324021304210215332404297928191747140) = box21513_1_gram5_run32 :=
  run_from_eq row21513Orientation.signs 32 28 0x724074204210429770429281423132402140213042104297214381329281324021304210429721438132928132402130429781329281423132402130429721538132928142313240213042104297928132402130421042972153928132402130421042979281324021304210215332404297928191747140 box21513_1_gram5_run0_eq (box21513_1_gram5_run32_eq)

def box21513_1_gram5 : Tree 12 := .close 60 0x724074204210429770429281423132402140213042104297214381329281324021304210429721438132928132402130429781329281423132402130429721538132928142313240213042104297928132402130421042972153928132402130421042979281324021304210215332404297928191747140
private theorem box21513_1_gram5_checked : box21513_1_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box21513_1_gram5_run (by decide +kernel)

def box21513_1_gram3 : Tree 12 := .split 2 0x71947054 0 7 (80083103291618) box21513_1_gram4 box21513_1_gram5
private theorem box21513_1_gram3_checked : box21513_1_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_1_gram3_run box21513_1_gram3_left_eq box21513_1_gram3_right_eq box21513_1_gram4_checked box21513_1_gram5_checked

private def box21513_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram2_right.bind (run row21513Orientation.signs 1 0x7540))).map Grid.toRows)
private def box21513_1_gram6_run0 : Option (Grid 12) := box21513_1_gram6_run0Rows.map Grid.ofRows
private theorem box21513_1_gram6_run0_eq : (box21513_1_gram2_right.bind (run row21513Orientation.signs 1 0x7540)) = box21513_1_gram6_run0 := by decide +kernel

private theorem box21513_1_gram6_run : box21513_1_gram2_right.bind (run row21513Orientation.signs 1 0x7540) = box21513_1_gram6_run0 :=
  box21513_1_gram6_run0_eq

def box21513_1_gram6 : Tree 12 := .close 1 0x7540
private theorem box21513_1_gram6_checked : box21513_1_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_1_gram6_run (by decide +kernel)

def box21513_1_gram2 : Tree 12 := .split 0 0x0 4 7 (-157065249771695) box21513_1_gram3 box21513_1_gram6
private theorem box21513_1_gram2_checked : box21513_1_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_1_gram2_run box21513_1_gram2_left_eq box21513_1_gram2_right_eq box21513_1_gram3_checked box21513_1_gram6_checked

private theorem box21513_1_gram7_run : box21513_1_gram1_right.bind (run row21513Orientation.signs 0 0x0) = box21513_1_gram1_right :=
  run_from_zero row21513Orientation.signs 0 box21513_1_gram1_right

private def box21513_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram1_right 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box21513_1_gram7_left : Option (Grid 12) := box21513_1_gram7_leftRows.map Grid.ofRows
private theorem box21513_1_gram7_left_eq : splitChild? row21513Orientation.signs box21513_1_gram1_right 0 0 4 7 (-157065249771695) false = box21513_1_gram7_left := by decide +kernel

private def box21513_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram1_right 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box21513_1_gram7_right : Option (Grid 12) := box21513_1_gram7_rightRows.map Grid.ofRows
private theorem box21513_1_gram7_right_eq : splitChild? row21513Orientation.signs box21513_1_gram1_right 0 0 4 7 (-157065249771695) true = box21513_1_gram7_right := by decide +kernel

private def box21513_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram7_left.bind (run row21513Orientation.signs 10 0x2140213032102143324042979281917471947140))).map Grid.toRows)
private def box21513_1_gram8_run0 : Option (Grid 12) := box21513_1_gram8_run0Rows.map Grid.ofRows
private theorem box21513_1_gram8_run0_eq : (box21513_1_gram7_left.bind (run row21513Orientation.signs 10 0x2140213032102143324042979281917471947140)) = box21513_1_gram8_run0 := by decide +kernel

private theorem box21513_1_gram8_run : box21513_1_gram7_left.bind (run row21513Orientation.signs 10 0x2140213032102143324042979281917471947140) = box21513_1_gram8_run0 :=
  box21513_1_gram8_run0_eq

def box21513_1_gram8 : Tree 12 := .close 10 0x2140213032102143324042979281917471947140
private theorem box21513_1_gram8_checked : box21513_1_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box21513_1_gram8_run (by decide +kernel)

private theorem box21513_1_gram9_run : box21513_1_gram7_right.bind (run row21513Orientation.signs 0 0x0) = box21513_1_gram7_right :=
  run_from_zero row21513Orientation.signs 0 box21513_1_gram7_right

private def box21513_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram7_right 0 0 0 7 (162857113841177) false).map Grid.toRows)
private def box21513_1_gram9_left : Option (Grid 12) := box21513_1_gram9_leftRows.map Grid.ofRows
private theorem box21513_1_gram9_left_eq : splitChild? row21513Orientation.signs box21513_1_gram7_right 0 0 0 7 (162857113841177) false = box21513_1_gram9_left := by decide +kernel

private def box21513_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram7_right 0 0 0 7 (162857113841177) true).map Grid.toRows)
private def box21513_1_gram9_right : Option (Grid 12) := box21513_1_gram9_rightRows.map Grid.ofRows
private theorem box21513_1_gram9_right_eq : splitChild? row21513Orientation.signs box21513_1_gram7_right 0 0 0 7 (162857113841177) true = box21513_1_gram9_right := by decide +kernel

private def box21513_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram9_left.bind (run row21513Orientation.signs 5 0x74204297928191747120))).map Grid.toRows)
private def box21513_1_gram10_run0 : Option (Grid 12) := box21513_1_gram10_run0Rows.map Grid.ofRows
private theorem box21513_1_gram10_run0_eq : (box21513_1_gram9_left.bind (run row21513Orientation.signs 5 0x74204297928191747120)) = box21513_1_gram10_run0 := by decide +kernel

private theorem box21513_1_gram10_run : box21513_1_gram9_left.bind (run row21513Orientation.signs 5 0x74204297928191747120) = box21513_1_gram10_run0 :=
  box21513_1_gram10_run0_eq

def box21513_1_gram10 : Tree 12 := .close 5 0x74204297928191747120
private theorem box21513_1_gram10_checked : box21513_1_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box21513_1_gram10_run (by decide +kernel)

private def box21513_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram9_right.bind (run row21513Orientation.signs 8 0x21402130321021434297928191747140))).map Grid.toRows)
private def box21513_1_gram11_run0 : Option (Grid 12) := box21513_1_gram11_run0Rows.map Grid.ofRows
private theorem box21513_1_gram11_run0_eq : (box21513_1_gram9_right.bind (run row21513Orientation.signs 8 0x21402130321021434297928191747140)) = box21513_1_gram11_run0 := by decide +kernel

private theorem box21513_1_gram11_run : box21513_1_gram9_right.bind (run row21513Orientation.signs 8 0x21402130321021434297928191747140) = box21513_1_gram11_run0 :=
  box21513_1_gram11_run0_eq

def box21513_1_gram11 : Tree 12 := .close 8 0x21402130321021434297928191747140
private theorem box21513_1_gram11_checked : box21513_1_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box21513_1_gram11_run (by decide +kernel)

def box21513_1_gram9 : Tree 12 := .split 0 0x0 0 7 (162857113841177) box21513_1_gram10 box21513_1_gram11
private theorem box21513_1_gram9_checked : box21513_1_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box21513_1_gram9_run box21513_1_gram9_left_eq box21513_1_gram9_right_eq box21513_1_gram10_checked box21513_1_gram11_checked

def box21513_1_gram7 : Tree 12 := .split 0 0x0 4 7 (-157065249771695) box21513_1_gram8 box21513_1_gram9
private theorem box21513_1_gram7_checked : box21513_1_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_1_gram7_run box21513_1_gram7_left_eq box21513_1_gram7_right_eq box21513_1_gram8_checked box21513_1_gram9_checked

def box21513_1_gram1 : Tree 12 := .split 11 0x42102130541032102153502121303210215321303210 0 7 (121187472729976) box21513_1_gram2 box21513_1_gram7
private theorem box21513_1_gram1_checked : box21513_1_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_1_gram1_run box21513_1_gram1_left_eq box21513_1_gram1_right_eq box21513_1_gram2_checked box21513_1_gram7_checked

private def box21513_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram0_right.bind (run row21513Orientation.signs 22 0x7120541042107054618261525021213054103210215365828532502121303210215321303210215321303210))).map Grid.toRows)
private def box21513_1_gram12_run0 : Option (Grid 12) := box21513_1_gram12_run0Rows.map Grid.ofRows
private theorem box21513_1_gram12_run0_eq : (box21513_1_gram0_right.bind (run row21513Orientation.signs 22 0x7120541042107054618261525021213054103210215365828532502121303210215321303210215321303210)) = box21513_1_gram12_run0 := by decide +kernel

private theorem box21513_1_gram12_run : box21513_1_gram0_right.bind (run row21513Orientation.signs 22 0x7120541042107054618261525021213054103210215365828532502121303210215321303210215321303210) = box21513_1_gram12_run0 :=
  box21513_1_gram12_run0_eq

private def box21513_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram12_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box21513_1_gram12_left : Option (Grid 12) := box21513_1_gram12_leftRows.map Grid.ofRows
private theorem box21513_1_gram12_left_eq : splitChild? row21513Orientation.signs box21513_1_gram12_run0 0 0 4 7 (-62142239410325) false = box21513_1_gram12_left := by decide +kernel

private def box21513_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_1_gram12_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box21513_1_gram12_right : Option (Grid 12) := box21513_1_gram12_rightRows.map Grid.ofRows
private theorem box21513_1_gram12_right_eq : splitChild? row21513Orientation.signs box21513_1_gram12_run0 0 0 4 7 (-62142239410325) true = box21513_1_gram12_right := by decide +kernel

private def box21513_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram12_left.bind (run row21513Orientation.signs 7 0x7420429792817420429791747140))).map Grid.toRows)
private def box21513_1_gram13_run0 : Option (Grid 12) := box21513_1_gram13_run0Rows.map Grid.ofRows
private theorem box21513_1_gram13_run0_eq : (box21513_1_gram12_left.bind (run row21513Orientation.signs 7 0x7420429792817420429791747140)) = box21513_1_gram13_run0 := by decide +kernel

private theorem box21513_1_gram13_run : box21513_1_gram12_left.bind (run row21513Orientation.signs 7 0x7420429792817420429791747140) = box21513_1_gram13_run0 :=
  box21513_1_gram13_run0_eq

def box21513_1_gram13 : Tree 12 := .close 7 0x7420429792817420429791747140
private theorem box21513_1_gram13_checked : box21513_1_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box21513_1_gram13_run (by decide +kernel)

private def box21513_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_1_gram12_right.bind (run row21513Orientation.signs 17 0x60949064647290726072768187217640714074204297927490747054547175407140))).map Grid.toRows)
private def box21513_1_gram14_run0 : Option (Grid 12) := box21513_1_gram14_run0Rows.map Grid.ofRows
private theorem box21513_1_gram14_run0_eq : (box21513_1_gram12_right.bind (run row21513Orientation.signs 17 0x60949064647290726072768187217640714074204297927490747054547175407140)) = box21513_1_gram14_run0 := by decide +kernel

private theorem box21513_1_gram14_run : box21513_1_gram12_right.bind (run row21513Orientation.signs 17 0x60949064647290726072768187217640714074204297927490747054547175407140) = box21513_1_gram14_run0 :=
  box21513_1_gram14_run0_eq

def box21513_1_gram14 : Tree 12 := .close 17 0x60949064647290726072768187217640714074204297927490747054547175407140
private theorem box21513_1_gram14_checked : box21513_1_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box21513_1_gram14_run (by decide +kernel)

def box21513_1_gram12 : Tree 12 := .split 22 0x7120541042107054618261525021213054103210215365828532502121303210215321303210215321303210 4 7 (-62142239410325) box21513_1_gram13 box21513_1_gram14
private theorem box21513_1_gram12_checked : box21513_1_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_1_gram12_run box21513_1_gram12_left_eq box21513_1_gram12_right_eq box21513_1_gram13_checked box21513_1_gram14_checked

def box21513_1_gram0 : Tree 12 := .split 13 0x2153543242312130321021534230213032104253215385313280 4 7 (-109603744591010) box21513_1_gram1 box21513_1_gram12
private theorem box21513_1_gram0_checked : box21513_1_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_1_start = true :=
  Tree.checkToFrom_split_eq box21513_1_gram0_run box21513_1_gram0_left_eq box21513_1_gram0_right_eq box21513_1_gram1_checked box21513_1_gram12_checked

def box21513_1 : CoherenceTree 12 := .box box21513_1_gram0

theorem box21513_1_checked : box21513_1.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box21513_1_gram0)
    box21513_1_start_eq box21513_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
