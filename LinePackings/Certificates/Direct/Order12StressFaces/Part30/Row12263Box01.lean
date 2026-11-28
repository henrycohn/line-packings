module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12263_1_start : Option (Grid 12) := box12263_1_startRows.map Grid.ofRows
private theorem box12263_1_start_eq : (some (angleStart row12263Pattern row12263Cuts (204157319045446, 204526754952379))) = box12263_1_start := by decide +kernel

private def box12263_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_start.bind (run row12263Orientation.signs 15 0x92714031213032102130321043912130321072b6b976a974917421303210))).map Grid.toRows)
private def box12263_1_gram0_run0 : Option (Grid 12) := box12263_1_gram0_run0Rows.map Grid.ofRows
private theorem box12263_1_gram0_run0_eq : (box12263_1_start.bind (run row12263Orientation.signs 15 0x92714031213032102130321043912130321072b6b976a974917421303210)) = box12263_1_gram0_run0 := by decide +kernel

private theorem box12263_1_gram0_run : box12263_1_start.bind (run row12263Orientation.signs 15 0x92714031213032102130321043912130321072b6b976a974917421303210) = box12263_1_gram0_run0 :=
  box12263_1_gram0_run0_eq

private def box12263_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram0_run0 0 0 6 8 (-109603744591010) false).map Grid.toRows)
private def box12263_1_gram0_left : Option (Grid 12) := box12263_1_gram0_leftRows.map Grid.ofRows
private theorem box12263_1_gram0_left_eq : splitChild? row12263Orientation.signs box12263_1_gram0_run0 0 0 6 8 (-109603744591010) false = box12263_1_gram0_left := by decide +kernel

private def box12263_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram0_run0 0 0 6 8 (-109603744591010) true).map Grid.toRows)
private def box12263_1_gram0_right : Option (Grid 12) := box12263_1_gram0_rightRows.map Grid.ofRows
private theorem box12263_1_gram0_right_eq : splitChild? row12263Orientation.signs box12263_1_gram0_run0 0 0 6 8 (-109603744591010) true = box12263_1_gram0_right := by decide +kernel

private def box12263_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram0_left.bind (run row12263Orientation.signs 30 0x928686959285958265829562865265988296956292716598729195802130904140313280431082969271403121304310403132804310829640314310))).map Grid.toRows)
private def box12263_1_gram1_run0 : Option (Grid 12) := box12263_1_gram1_run0Rows.map Grid.ofRows
private theorem box12263_1_gram1_run0_eq : (box12263_1_gram0_left.bind (run row12263Orientation.signs 30 0x928686959285958265829562865265988296956292716598729195802130904140313280431082969271403121304310403132804310829640314310)) = box12263_1_gram1_run0 := by decide +kernel

private theorem box12263_1_gram1_run : box12263_1_gram0_left.bind (run row12263Orientation.signs 30 0x928686959285958265829562865265988296956292716598729195802130904140313280431082969271403121304310403132804310829640314310) = box12263_1_gram1_run0 :=
  box12263_1_gram1_run0_eq

def box12263_1_gram1 : Tree 12 := .close 30 0x928686959285958265829562865265988296956292716598729195802130904140313280431082969271403121304310403132804310829640314310
private theorem box12263_1_gram1_checked : box12263_1_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box12263_1_gram1_run (by decide +kernel)

private def box12263_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram0_right.bind (run row12263Orientation.signs 11 0x95804310819393419041403143104031431040314310))).map Grid.toRows)
private def box12263_1_gram2_run0 : Option (Grid 12) := box12263_1_gram2_run0Rows.map Grid.ofRows
private theorem box12263_1_gram2_run0_eq : (box12263_1_gram0_right.bind (run row12263Orientation.signs 11 0x95804310819393419041403143104031431040314310)) = box12263_1_gram2_run0 := by decide +kernel

private theorem box12263_1_gram2_run : box12263_1_gram0_right.bind (run row12263Orientation.signs 11 0x95804310819393419041403143104031431040314310) = box12263_1_gram2_run0 :=
  box12263_1_gram2_run0_eq

private def box12263_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram2_run0 0 0 8 11 (-109603744591010) false).map Grid.toRows)
private def box12263_1_gram2_left : Option (Grid 12) := box12263_1_gram2_leftRows.map Grid.ofRows
private theorem box12263_1_gram2_left_eq : splitChild? row12263Orientation.signs box12263_1_gram2_run0 0 0 8 11 (-109603744591010) false = box12263_1_gram2_left := by decide +kernel

private def box12263_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram2_run0 0 0 8 11 (-109603744591010) true).map Grid.toRows)
private def box12263_1_gram2_right : Option (Grid 12) := box12263_1_gram2_rightRows.map Grid.ofRows
private theorem box12263_1_gram2_right_eq : splitChild? row12263Orientation.signs box12263_1_gram2_run0 0 0 8 11 (-109603744591010) true = box12263_1_gram2_right := by decide +kernel

private def box12263_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram2_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_1_gram3_run0 : Option (Grid 12) := box12263_1_gram3_run0Rows.map Grid.ofRows
private theorem box12263_1_gram3_run0_eq : (box12263_1_gram2_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_1_gram3_run0 := by decide +kernel

private theorem box12263_1_gram3_run : box12263_1_gram2_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_1_gram3_run0 :=
  box12263_1_gram3_run0_eq

private def box12263_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram3_run0 0 0 6 8 (-62142239410325) false).map Grid.toRows)
private def box12263_1_gram3_left : Option (Grid 12) := box12263_1_gram3_leftRows.map Grid.ofRows
private theorem box12263_1_gram3_left_eq : splitChild? row12263Orientation.signs box12263_1_gram3_run0 0 0 6 8 (-62142239410325) false = box12263_1_gram3_left := by decide +kernel

private def box12263_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram3_run0 0 0 6 8 (-62142239410325) true).map Grid.toRows)
private def box12263_1_gram3_right : Option (Grid 12) := box12263_1_gram3_rightRows.map Grid.ofRows
private theorem box12263_1_gram3_right_eq : splitChild? row12263Orientation.signs box12263_1_gram3_run0 0 0 6 8 (-62142239410325) true = box12263_1_gram3_right := by decide +kernel

private def box12263_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram3_left.bind (run row12263Orientation.signs 32 0x9072976290627042703242919271726190414031613021304320321042ba63b74297219772b6a2763276b28560722130321063ba219772b68296b3a2927172baa2b6b28561988296))).map Grid.toRows)
private def box12263_1_gram4_run0 : Option (Grid 12) := box12263_1_gram4_run0Rows.map Grid.ofRows
private theorem box12263_1_gram4_run0_eq : (box12263_1_gram3_left.bind (run row12263Orientation.signs 32 0x9072976290627042703242919271726190414031613021304320321042ba63b74297219772b6a2763276b28560722130321063ba219772b68296b3a2927172baa2b6b28561988296)) = box12263_1_gram4_run0 := by decide +kernel

private def box12263_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram4_run0.bind (run row12263Orientation.signs 4 0x9072976290627042))).map Grid.toRows)
private def box12263_1_gram4_run32 : Option (Grid 12) := box12263_1_gram4_run32Rows.map Grid.ofRows
private theorem box12263_1_gram4_run32_eq : (box12263_1_gram4_run0.bind (run row12263Orientation.signs 4 0x9072976290627042)) = box12263_1_gram4_run32 := by decide +kernel

private theorem box12263_1_gram4_run : box12263_1_gram3_left.bind (run row12263Orientation.signs 36 0x9072976290627042703242919271726190414031613021304320321042ba63b74297219772b6a2763276b28560722130321063ba219772b68296b3a2927172baa2b6b28561988296) = box12263_1_gram4_run32 :=
  run_from_eq row12263Orientation.signs 32 4 0x9072976290627042703242919271726190414031613021304320321042ba63b74297219772b6a2763276b28560722130321063ba219772b68296b3a2927172baa2b6b28561988296 box12263_1_gram4_run0_eq (box12263_1_gram4_run32_eq)

def box12263_1_gram4 : Tree 12 := .close 36 0x9072976290627042703242919271726190414031613021304320321042ba63b74297219772b6a2763276b28560722130321063ba219772b68296b3a2927172baa2b6b28561988296
private theorem box12263_1_gram4_checked : box12263_1_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12263_1_gram4_run (by decide +kernel)

private theorem box12263_1_gram5_run : box12263_1_gram3_right.bind (run row12263Orientation.signs 0 0x0) = box12263_1_gram3_right :=
  run_from_zero row12263Orientation.signs 0 box12263_1_gram3_right

private def box12263_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram3_right 0 0 8 11 (-157065249771695) false).map Grid.toRows)
private def box12263_1_gram5_left : Option (Grid 12) := box12263_1_gram5_leftRows.map Grid.ofRows
private theorem box12263_1_gram5_left_eq : splitChild? row12263Orientation.signs box12263_1_gram3_right 0 0 8 11 (-157065249771695) false = box12263_1_gram5_left := by decide +kernel

private def box12263_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram3_right 0 0 8 11 (-157065249771695) true).map Grid.toRows)
private def box12263_1_gram5_right : Option (Grid 12) := box12263_1_gram5_rightRows.map Grid.ofRows
private theorem box12263_1_gram5_right_eq : splitChild? row12263Orientation.signs box12263_1_gram3_right 0 0 8 11 (-157065249771695) true = box12263_1_gram5_right := by decide +kernel

private def box12263_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5))).map Grid.toRows)
private def box12263_1_gram6_run0 : Option (Grid 12) := box12263_1_gram6_run0Rows.map Grid.ofRows
private theorem box12263_1_gram6_run0_eq : (box12263_1_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5)) = box12263_1_gram6_run0 := by decide +kernel

private theorem box12263_1_gram6_run : box12263_1_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5) = box12263_1_gram6_run0 :=
  box12263_1_gram6_run0_eq

private def box12263_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram6_run0 0 0 6 8 (-38411486819983) false).map Grid.toRows)
private def box12263_1_gram6_left : Option (Grid 12) := box12263_1_gram6_leftRows.map Grid.ofRows
private theorem box12263_1_gram6_left_eq : splitChild? row12263Orientation.signs box12263_1_gram6_run0 0 0 6 8 (-38411486819983) false = box12263_1_gram6_left := by decide +kernel

private def box12263_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram6_run0 0 0 6 8 (-38411486819983) true).map Grid.toRows)
private def box12263_1_gram6_right : Option (Grid 12) := box12263_1_gram6_rightRows.map Grid.ofRows
private theorem box12263_1_gram6_right_eq : splitChild? row12263Orientation.signs box12263_1_gram6_run0 0 0 6 8 (-38411486819983) true = box12263_1_gram6_right := by decide +kernel

private def box12263_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram6_left.bind (run row12263Orientation.signs 15 0x3120219792b672b6b296b985b285956292712130321065b8219782969286))).map Grid.toRows)
private def box12263_1_gram7_run0 : Option (Grid 12) := box12263_1_gram7_run0Rows.map Grid.ofRows
private theorem box12263_1_gram7_run0_eq : (box12263_1_gram6_left.bind (run row12263Orientation.signs 15 0x3120219792b672b6b296b985b285956292712130321065b8219782969286)) = box12263_1_gram7_run0 := by decide +kernel

private theorem box12263_1_gram7_run : box12263_1_gram6_left.bind (run row12263Orientation.signs 15 0x3120219792b672b6b296b985b285956292712130321065b8219782969286) = box12263_1_gram7_run0 :=
  box12263_1_gram7_run0_eq

def box12263_1_gram7 : Tree 12 := .close 15 0x3120219792b672b6b296b985b285956292712130321065b8219782969286
private theorem box12263_1_gram7_checked : box12263_1_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box12263_1_gram7_run (by decide +kernel)

private def box12263_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram6_right.bind (run row12263Orientation.signs 27 0xb096b086b076b98560926082607295629062b052703260327291927121303210219772b6b28682b592712130321065b8219772b6b286))).map Grid.toRows)
private def box12263_1_gram8_run0 : Option (Grid 12) := box12263_1_gram8_run0Rows.map Grid.ofRows
private theorem box12263_1_gram8_run0_eq : (box12263_1_gram6_right.bind (run row12263Orientation.signs 27 0xb096b086b076b98560926082607295629062b052703260327291927121303210219772b6b28682b592712130321065b8219772b6b286)) = box12263_1_gram8_run0 := by decide +kernel

private theorem box12263_1_gram8_run : box12263_1_gram6_right.bind (run row12263Orientation.signs 27 0xb096b086b076b98560926082607295629062b052703260327291927121303210219772b6b28682b592712130321065b8219772b6b286) = box12263_1_gram8_run0 :=
  box12263_1_gram8_run0_eq

def box12263_1_gram8 : Tree 12 := .close 27 0xb096b086b076b98560926082607295629062b052703260327291927121303210219772b6b28682b592712130321065b8219772b6b286
private theorem box12263_1_gram8_checked : box12263_1_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box12263_1_gram8_run (by decide +kernel)

def box12263_1_gram6 : Tree 12 := .split 2 0x82b5b2a5 6 8 (-38411486819983) box12263_1_gram7 box12263_1_gram8
private theorem box12263_1_gram6_checked : box12263_1_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box12263_1_gram6_run box12263_1_gram6_left_eq box12263_1_gram6_right_eq box12263_1_gram7_checked box12263_1_gram8_checked

private def box12263_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram5_right.bind (run row12263Orientation.signs 14 0xb28682b5b28582a332102197a8b672b6b296b985956265b8a8b787b6))).map Grid.toRows)
private def box12263_1_gram9_run0 : Option (Grid 12) := box12263_1_gram9_run0Rows.map Grid.ofRows
private theorem box12263_1_gram9_run0_eq : (box12263_1_gram5_right.bind (run row12263Orientation.signs 14 0xb28682b5b28582a332102197a8b672b6b296b985956265b8a8b787b6)) = box12263_1_gram9_run0 := by decide +kernel

private theorem box12263_1_gram9_run : box12263_1_gram5_right.bind (run row12263Orientation.signs 14 0xb28682b5b28582a332102197a8b672b6b296b985956265b8a8b787b6) = box12263_1_gram9_run0 :=
  box12263_1_gram9_run0_eq

def box12263_1_gram9 : Tree 12 := .close 14 0xb28682b5b28582a332102197a8b672b6b296b985956265b8a8b787b6
private theorem box12263_1_gram9_checked : box12263_1_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box12263_1_gram9_run (by decide +kernel)

def box12263_1_gram5 : Tree 12 := .split 0 0x0 8 11 (-157065249771695) box12263_1_gram6 box12263_1_gram9
private theorem box12263_1_gram5_checked : box12263_1_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12263_1_gram5_run box12263_1_gram5_left_eq box12263_1_gram5_right_eq box12263_1_gram6_checked box12263_1_gram9_checked

def box12263_1_gram3 : Tree 12 := .split 1 0x82b5 6 8 (-62142239410325) box12263_1_gram4 box12263_1_gram5
private theorem box12263_1_gram3_checked : box12263_1_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12263_1_gram3_run box12263_1_gram3_left_eq box12263_1_gram3_right_eq box12263_1_gram4_checked box12263_1_gram5_checked

private theorem box12263_1_gram10_run : box12263_1_gram2_right.bind (run row12263Orientation.signs 0 0x0) = box12263_1_gram2_right :=
  run_from_zero row12263Orientation.signs 0 box12263_1_gram2_right

private def box12263_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram2_right 0 0 6 8 (-62142239410325) false).map Grid.toRows)
private def box12263_1_gram10_left : Option (Grid 12) := box12263_1_gram10_leftRows.map Grid.ofRows
private theorem box12263_1_gram10_left_eq : splitChild? row12263Orientation.signs box12263_1_gram2_right 0 0 6 8 (-62142239410325) false = box12263_1_gram10_left := by decide +kernel

private def box12263_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram2_right 0 0 6 8 (-62142239410325) true).map Grid.toRows)
private def box12263_1_gram10_right : Option (Grid 12) := box12263_1_gram10_rightRows.map Grid.ofRows
private theorem box12263_1_gram10_right_eq : splitChild? row12263Orientation.signs box12263_1_gram2_right 0 0 6 8 (-62142239410325) true = box12263_1_gram10_right := by decide +kernel

private def box12263_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram10_left.bind (run row12263Orientation.signs 6 0xa8b6a896a8b7a9b687b6b986))).map Grid.toRows)
private def box12263_1_gram11_run0 : Option (Grid 12) := box12263_1_gram11_run0Rows.map Grid.ofRows
private theorem box12263_1_gram11_run0_eq : (box12263_1_gram10_left.bind (run row12263Orientation.signs 6 0xa8b6a896a8b7a9b687b6b986)) = box12263_1_gram11_run0 := by decide +kernel

private theorem box12263_1_gram11_run : box12263_1_gram10_left.bind (run row12263Orientation.signs 6 0xa8b6a896a8b7a9b687b6b986) = box12263_1_gram11_run0 :=
  box12263_1_gram11_run0_eq

def box12263_1_gram11 : Tree 12 := .close 6 0xa8b6a896a8b7a9b687b6b986
private theorem box12263_1_gram11_checked : box12263_1_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_1_gram11_run (by decide +kernel)

private theorem box12263_1_gram12_run : box12263_1_gram10_right.bind (run row12263Orientation.signs 0 0x0) = box12263_1_gram10_right :=
  run_from_zero row12263Orientation.signs 0 box12263_1_gram10_right

private def box12263_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram10_right 0 0 8 11 (-62142239410325) false).map Grid.toRows)
private def box12263_1_gram12_left : Option (Grid 12) := box12263_1_gram12_leftRows.map Grid.ofRows
private theorem box12263_1_gram12_left_eq : splitChild? row12263Orientation.signs box12263_1_gram10_right 0 0 8 11 (-62142239410325) false = box12263_1_gram12_left := by decide +kernel

private def box12263_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_1_gram10_right 0 0 8 11 (-62142239410325) true).map Grid.toRows)
private def box12263_1_gram12_right : Option (Grid 12) := box12263_1_gram12_rightRows.map Grid.ofRows
private theorem box12263_1_gram12_right_eq : splitChild? row12263Orientation.signs box12263_1_gram10_right 0 0 8 11 (-62142239410325) true = box12263_1_gram12_right := by decide +kernel

private def box12263_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram12_left.bind (run row12263Orientation.signs 22 0x97327291329192312130321093b8219772b6b296b985956292712130321065b82197b38787b672b6b296b985))).map Grid.toRows)
private def box12263_1_gram13_run0 : Option (Grid 12) := box12263_1_gram13_run0Rows.map Grid.ofRows
private theorem box12263_1_gram13_run0_eq : (box12263_1_gram12_left.bind (run row12263Orientation.signs 22 0x97327291329192312130321093b8219772b6b296b985956292712130321065b82197b38787b672b6b296b985)) = box12263_1_gram13_run0 := by decide +kernel

private theorem box12263_1_gram13_run : box12263_1_gram12_left.bind (run row12263Orientation.signs 22 0x97327291329192312130321093b8219772b6b296b985956292712130321065b82197b38787b672b6b296b985) = box12263_1_gram13_run0 :=
  box12263_1_gram13_run0_eq

def box12263_1_gram13 : Tree 12 := .close 22 0x97327291329192312130321093b8219772b6b296b985956292712130321065b82197b38787b672b6b296b985
private theorem box12263_1_gram13_checked : box12263_1_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box12263_1_gram13_run (by decide +kernel)

private def box12263_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_1_gram12_right.bind (run row12263Orientation.signs 17 0x8074849340737043439170919310906293b870b860b8b38787b6b086b985b085b083))).map Grid.toRows)
private def box12263_1_gram14_run0 : Option (Grid 12) := box12263_1_gram14_run0Rows.map Grid.ofRows
private theorem box12263_1_gram14_run0_eq : (box12263_1_gram12_right.bind (run row12263Orientation.signs 17 0x8074849340737043439170919310906293b870b860b8b38787b6b086b985b085b083)) = box12263_1_gram14_run0 := by decide +kernel

private theorem box12263_1_gram14_run : box12263_1_gram12_right.bind (run row12263Orientation.signs 17 0x8074849340737043439170919310906293b870b860b8b38787b6b086b985b085b083) = box12263_1_gram14_run0 :=
  box12263_1_gram14_run0_eq

def box12263_1_gram14 : Tree 12 := .close 17 0x8074849340737043439170919310906293b870b860b8b38787b6b086b985b085b083
private theorem box12263_1_gram14_checked : box12263_1_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box12263_1_gram14_run (by decide +kernel)

def box12263_1_gram12 : Tree 12 := .split 0 0x0 8 11 (-62142239410325) box12263_1_gram13 box12263_1_gram14
private theorem box12263_1_gram12_checked : box12263_1_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box12263_1_gram12_run box12263_1_gram12_left_eq box12263_1_gram12_right_eq box12263_1_gram13_checked box12263_1_gram14_checked

def box12263_1_gram10 : Tree 12 := .split 0 0x0 6 8 (-62142239410325) box12263_1_gram11 box12263_1_gram12
private theorem box12263_1_gram10_checked : box12263_1_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12263_1_gram10_run box12263_1_gram10_left_eq box12263_1_gram10_right_eq box12263_1_gram11_checked box12263_1_gram12_checked

def box12263_1_gram2 : Tree 12 := .split 11 0x95804310819393419041403143104031431040314310 8 11 (-109603744591010) box12263_1_gram3 box12263_1_gram10
private theorem box12263_1_gram2_checked : box12263_1_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_1_gram2_run box12263_1_gram2_left_eq box12263_1_gram2_right_eq box12263_1_gram3_checked box12263_1_gram10_checked

def box12263_1_gram0 : Tree 12 := .split 15 0x92714031213032102130321043912130321072b6b976a974917421303210 6 8 (-109603744591010) box12263_1_gram1 box12263_1_gram2
private theorem box12263_1_gram0_checked : box12263_1_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_1_start = true :=
  Tree.checkToFrom_split_eq box12263_1_gram0_run box12263_1_gram0_left_eq box12263_1_gram0_right_eq box12263_1_gram1_checked box12263_1_gram2_checked

def box12263_1 : CoherenceTree 12 := .box box12263_1_gram0

theorem box12263_1_checked : box12263_1.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12263_1_gram0)
    box12263_1_start_eq box12263_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
