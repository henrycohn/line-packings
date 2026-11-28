module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10542_5_start : Option (Grid 12) := box10542_5_startRows.map Grid.ofRows
private theorem box10542_5_start_eq : (some (angleStart row10542Pattern row10542Cuts (205635062673177, 206004498580110))) = box10542_5_start := by decide +kernel

private def box10542_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130))).map Grid.toRows)
private def box10542_5_gram0_run0 : Option (Grid 12) := box10542_5_gram0_run0Rows.map Grid.ofRows
private theorem box10542_5_gram0_run0_eq : (box10542_5_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130)) = box10542_5_gram0_run0 := by decide +kernel

private theorem box10542_5_gram0_run : box10542_5_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130) = box10542_5_gram0_run0 :=
  box10542_5_gram0_run0_eq

private def box10542_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram0_run0 0 0 1 10 (119780880999862) false).map Grid.toRows)
private def box10542_5_gram0_left : Option (Grid 12) := box10542_5_gram0_leftRows.map Grid.ofRows
private theorem box10542_5_gram0_left_eq : splitChild? row10542Orientation.signs box10542_5_gram0_run0 0 0 1 10 (119780880999862) false = box10542_5_gram0_left := by decide +kernel

private def box10542_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram0_run0 0 0 1 10 (119780880999862) true).map Grid.toRows)
private def box10542_5_gram0_right : Option (Grid 12) := box10542_5_gram0_rightRows.map Grid.ofRows
private theorem box10542_5_gram0_right_eq : splitChild? row10542Orientation.signs box10542_5_gram0_run0 0 0 1 10 (119780880999862) true = box10542_5_gram0_right := by decide +kernel

private def box10542_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310a1b4b1a44031))).map Grid.toRows)
private def box10542_5_gram1_run0 : Option (Grid 12) := box10542_5_gram1_run0Rows.map Grid.ofRows
private theorem box10542_5_gram1_run0_eq : (box10542_5_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310a1b4b1a44031)) = box10542_5_gram1_run0 := by decide +kernel

private theorem box10542_5_gram1_run : box10542_5_gram0_left.bind (run row10542Orientation.signs 11 0x81434310403143104031431040314310a1b4b1a44031) = box10542_5_gram1_run0 :=
  box10542_5_gram1_run0_eq

private def box10542_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram1_run0 0 0 1 8 (149741392734026) false).map Grid.toRows)
private def box10542_5_gram1_left : Option (Grid 12) := box10542_5_gram1_leftRows.map Grid.ofRows
private theorem box10542_5_gram1_left_eq : splitChild? row10542Orientation.signs box10542_5_gram1_run0 0 0 1 8 (149741392734026) false = box10542_5_gram1_left := by decide +kernel

private def box10542_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram1_run0 0 0 1 8 (149741392734026) true).map Grid.toRows)
private def box10542_5_gram1_right : Option (Grid 12) := box10542_5_gram1_rightRows.map Grid.ofRows
private theorem box10542_5_gram1_right_eq : splitChild? row10542Orientation.signs box10542_5_gram1_run0 0 0 1 8 (149741392734026) true = box10542_5_gram1_right := by decide +kernel

private def box10542_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram1_left.bind (run row10542Orientation.signs 32 0x932121b032a021a0a380a180a310a286a086a8949384b1849184b0848143b052b2a14391a081ba41a94180414031a6808230a21060a8a1b4a0b4a894b1849184b084814350a2a9814381a0818041))).map Grid.toRows)
private def box10542_5_gram2_run0 : Option (Grid 12) := box10542_5_gram2_run0Rows.map Grid.ofRows
private theorem box10542_5_gram2_run0_eq : (box10542_5_gram1_left.bind (run row10542Orientation.signs 32 0x932121b032a021a0a380a180a310a286a086a8949384b1849184b0848143b052b2a14391a081ba41a94180414031a6808230a21060a8a1b4a0b4a894b1849184b084814350a2a9814381a0818041)) = box10542_5_gram2_run0 := by decide +kernel

private def box10542_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram2_run0.bind (run row10542Orientation.signs 7 0x932121b032a021a0a380a180a310))).map Grid.toRows)
private def box10542_5_gram2_run32 : Option (Grid 12) := box10542_5_gram2_run32Rows.map Grid.ofRows
private theorem box10542_5_gram2_run32_eq : (box10542_5_gram2_run0.bind (run row10542Orientation.signs 7 0x932121b032a021a0a380a180a310)) = box10542_5_gram2_run32 := by decide +kernel

private theorem box10542_5_gram2_run : box10542_5_gram1_left.bind (run row10542Orientation.signs 39 0x932121b032a021a0a380a180a310a286a086a8949384b1849184b0848143b052b2a14391a081ba41a94180414031a6808230a21060a8a1b4a0b4a894b1849184b084814350a2a9814381a0818041) = box10542_5_gram2_run32 :=
  run_from_eq row10542Orientation.signs 32 7 0x932121b032a021a0a380a180a310a286a086a8949384b1849184b0848143b052b2a14391a081ba41a94180414031a6808230a21060a8a1b4a0b4a894b1849184b084814350a2a9814381a0818041 box10542_5_gram2_run0_eq (box10542_5_gram2_run32_eq)

def box10542_5_gram2 : Tree 12 := .close 39 0x932121b032a021a0a380a180a310a286a086a8949384b1849184b0848143b052b2a14391a081ba41a94180414031a6808230a21060a8a1b4a0b4a894b1849184b084814350a2a9814381a0818041
private theorem box10542_5_gram2_checked : box10542_5_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram2_run (by decide +kernel)

private def box10542_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram1_right.bind (run row10542Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10542_5_gram3_run0 : Option (Grid 12) := box10542_5_gram3_run0Rows.map Grid.ofRows
private theorem box10542_5_gram3_run0_eq : (box10542_5_gram1_right.bind (run row10542Orientation.signs 2 0x43919184)) = box10542_5_gram3_run0 := by decide +kernel

private theorem box10542_5_gram3_run : box10542_5_gram1_right.bind (run row10542Orientation.signs 2 0x43919184) = box10542_5_gram3_run0 :=
  box10542_5_gram3_run0_eq

private def box10542_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram3_run0 0 0 1 10 (76759159569187) false).map Grid.toRows)
private def box10542_5_gram3_left : Option (Grid 12) := box10542_5_gram3_leftRows.map Grid.ofRows
private theorem box10542_5_gram3_left_eq : splitChild? row10542Orientation.signs box10542_5_gram3_run0 0 0 1 10 (76759159569187) false = box10542_5_gram3_left := by decide +kernel

private def box10542_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram3_run0 0 0 1 10 (76759159569187) true).map Grid.toRows)
private def box10542_5_gram3_right : Option (Grid 12) := box10542_5_gram3_rightRows.map Grid.ofRows
private theorem box10542_5_gram3_right_eq : splitChild? row10542Orientation.signs box10542_5_gram3_run0 0 0 1 10 (76759159569187) true = box10542_5_gram3_right := by decide +kernel

private def box10542_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram3_left.bind (run row10542Orientation.signs 10 0xa871873171a8a194a98487a3a87387a1a391a941))).map Grid.toRows)
private def box10542_5_gram4_run0 : Option (Grid 12) := box10542_5_gram4_run0Rows.map Grid.ofRows
private theorem box10542_5_gram4_run0_eq : (box10542_5_gram3_left.bind (run row10542Orientation.signs 10 0xa871873171a8a194a98487a3a87387a1a391a941)) = box10542_5_gram4_run0 := by decide +kernel

private theorem box10542_5_gram4_run : box10542_5_gram3_left.bind (run row10542Orientation.signs 10 0xa871873171a8a194a98487a3a87387a1a391a941) = box10542_5_gram4_run0 :=
  box10542_5_gram4_run0_eq

def box10542_5_gram4 : Tree 12 := .close 10 0xa871873171a8a194a98487a3a87387a1a391a941
private theorem box10542_5_gram4_checked : box10542_5_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram4_run (by decide +kernel)

private def box10542_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_5_gram5_run0 : Option (Grid 12) := box10542_5_gram5_run0Rows.map Grid.ofRows
private theorem box10542_5_gram5_run0_eq : (box10542_5_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_5_gram5_run0 := by decide +kernel

private theorem box10542_5_gram5_run : box10542_5_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_5_gram5_run0 :=
  box10542_5_gram5_run0_eq

private def box10542_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram5_run0 0 0 1 8 (177872945657068) false).map Grid.toRows)
private def box10542_5_gram5_left : Option (Grid 12) := box10542_5_gram5_leftRows.map Grid.ofRows
private theorem box10542_5_gram5_left_eq : splitChild? row10542Orientation.signs box10542_5_gram5_run0 0 0 1 8 (177872945657068) false = box10542_5_gram5_left := by decide +kernel

private def box10542_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram5_run0 0 0 1 8 (177872945657068) true).map Grid.toRows)
private def box10542_5_gram5_right : Option (Grid 12) := box10542_5_gram5_rightRows.map Grid.ofRows
private theorem box10542_5_gram5_right_eq : splitChild? row10542Orientation.signs box10542_5_gram5_run0 0 0 1 8 (177872945657068) true = box10542_5_gram5_right := by decide +kernel

private def box10542_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram5_left.bind (run row10542Orientation.signs 16 0x923193212130321021baa286a894ba41a941a680823060a8b1849184a0818031))).map Grid.toRows)
private def box10542_5_gram6_run0 : Option (Grid 12) := box10542_5_gram6_run0Rows.map Grid.ofRows
private theorem box10542_5_gram6_run0_eq : (box10542_5_gram5_left.bind (run row10542Orientation.signs 16 0x923193212130321021baa286a894ba41a941a680823060a8b1849184a0818031)) = box10542_5_gram6_run0 := by decide +kernel

private theorem box10542_5_gram6_run : box10542_5_gram5_left.bind (run row10542Orientation.signs 16 0x923193212130321021baa286a894ba41a941a680823060a8b1849184a0818031) = box10542_5_gram6_run0 :=
  box10542_5_gram6_run0_eq

def box10542_5_gram6 : Tree 12 := .close 16 0x923193212130321021baa286a894ba41a941a680823060a8b1849184a0818031
private theorem box10542_5_gram6_checked : box10542_5_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram6_run (by decide +kernel)

private def box10542_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram5_right.bind (run row10542Orientation.signs 11 0xa680ba85a081a041903140318230b184918443818031))).map Grid.toRows)
private def box10542_5_gram7_run0 : Option (Grid 12) := box10542_5_gram7_run0Rows.map Grid.ofRows
private theorem box10542_5_gram7_run0_eq : (box10542_5_gram5_right.bind (run row10542Orientation.signs 11 0xa680ba85a081a041903140318230b184918443818031)) = box10542_5_gram7_run0 := by decide +kernel

private theorem box10542_5_gram7_run : box10542_5_gram5_right.bind (run row10542Orientation.signs 11 0xa680ba85a081a041903140318230b184918443818031) = box10542_5_gram7_run0 :=
  box10542_5_gram7_run0_eq

private def box10542_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram7_run0 0 0 1 10 (98270020284524) false).map Grid.toRows)
private def box10542_5_gram7_left : Option (Grid 12) := box10542_5_gram7_leftRows.map Grid.ofRows
private theorem box10542_5_gram7_left_eq : splitChild? row10542Orientation.signs box10542_5_gram7_run0 0 0 1 10 (98270020284524) false = box10542_5_gram7_left := by decide +kernel

private def box10542_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram7_run0 0 0 1 10 (98270020284524) true).map Grid.toRows)
private def box10542_5_gram7_right : Option (Grid 12) := box10542_5_gram7_rightRows.map Grid.ofRows
private theorem box10542_5_gram7_right_eq : splitChild? row10542Orientation.signs box10542_5_gram7_run0 0 0 1 10 (98270020284524) true = box10542_5_gram7_right := by decide +kernel

private def box10542_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram7_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941))).map Grid.toRows)
private def box10542_5_gram8_run0 : Option (Grid 12) := box10542_5_gram8_run0Rows.map Grid.ofRows
private theorem box10542_5_gram8_run0_eq : (box10542_5_gram7_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941)) = box10542_5_gram8_run0 := by decide +kernel

private theorem box10542_5_gram8_run : box10542_5_gram7_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941) = box10542_5_gram8_run0 :=
  box10542_5_gram8_run0_eq

def box10542_5_gram8 : Tree 12 := .close 4 0xa87387a1a391a941
private theorem box10542_5_gram8_checked : box10542_5_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram8_run (by decide +kernel)

private def box10542_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram7_right.bind (run row10542Orientation.signs 12 0x90629231321021ba60a8a2b5ba85b2a185baa286ba41a841))).map Grid.toRows)
private def box10542_5_gram9_run0 : Option (Grid 12) := box10542_5_gram9_run0Rows.map Grid.ofRows
private theorem box10542_5_gram9_run0_eq : (box10542_5_gram7_right.bind (run row10542Orientation.signs 12 0x90629231321021ba60a8a2b5ba85b2a185baa286ba41a841)) = box10542_5_gram9_run0 := by decide +kernel

private theorem box10542_5_gram9_run : box10542_5_gram7_right.bind (run row10542Orientation.signs 12 0x90629231321021ba60a8a2b5ba85b2a185baa286ba41a841) = box10542_5_gram9_run0 :=
  box10542_5_gram9_run0_eq

def box10542_5_gram9 : Tree 12 := .close 12 0x90629231321021ba60a8a2b5ba85b2a185baa286ba41a841
private theorem box10542_5_gram9_checked : box10542_5_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box10542_5_gram9_run (by decide +kernel)

def box10542_5_gram7 : Tree 12 := .split 11 0xa680ba85a081a041903140318230b184918443818031 1 10 (98270020284524) box10542_5_gram8 box10542_5_gram9
private theorem box10542_5_gram7_checked : box10542_5_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram7_run box10542_5_gram7_left_eq box10542_5_gram7_right_eq box10542_5_gram8_checked box10542_5_gram9_checked

def box10542_5_gram5 : Tree 12 := .split 1 0xa041 1 8 (177872945657068) box10542_5_gram6 box10542_5_gram7
private theorem box10542_5_gram5_checked : box10542_5_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram5_run box10542_5_gram5_left_eq box10542_5_gram5_right_eq box10542_5_gram6_checked box10542_5_gram7_checked

def box10542_5_gram3 : Tree 12 := .split 2 0x43919184 1 10 (76759159569187) box10542_5_gram4 box10542_5_gram5
private theorem box10542_5_gram3_checked : box10542_5_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram3_run box10542_5_gram3_left_eq box10542_5_gram3_right_eq box10542_5_gram4_checked box10542_5_gram5_checked

def box10542_5_gram1 : Tree 12 := .split 11 0x81434310403143104031431040314310a1b4b1a44031 1 8 (149741392734026) box10542_5_gram2 box10542_5_gram3
private theorem box10542_5_gram1_checked : box10542_5_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_5_gram1_run box10542_5_gram1_left_eq box10542_5_gram1_right_eq box10542_5_gram2_checked box10542_5_gram3_checked

private def box10542_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram0_right.bind (run row10542Orientation.signs 8 0x814343104031431040314310a0414031))).map Grid.toRows)
private def box10542_5_gram10_run0 : Option (Grid 12) := box10542_5_gram10_run0Rows.map Grid.ofRows
private theorem box10542_5_gram10_run0_eq : (box10542_5_gram0_right.bind (run row10542Orientation.signs 8 0x814343104031431040314310a0414031)) = box10542_5_gram10_run0 := by decide +kernel

private theorem box10542_5_gram10_run : box10542_5_gram0_right.bind (run row10542Orientation.signs 8 0x814343104031431040314310a0414031) = box10542_5_gram10_run0 :=
  box10542_5_gram10_run0_eq

private def box10542_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram10_run0 0 0 1 8 (149741392734026) false).map Grid.toRows)
private def box10542_5_gram10_left : Option (Grid 12) := box10542_5_gram10_leftRows.map Grid.ofRows
private theorem box10542_5_gram10_left_eq : splitChild? row10542Orientation.signs box10542_5_gram10_run0 0 0 1 8 (149741392734026) false = box10542_5_gram10_left := by decide +kernel

private def box10542_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram10_run0 0 0 1 8 (149741392734026) true).map Grid.toRows)
private def box10542_5_gram10_right : Option (Grid 12) := box10542_5_gram10_rightRows.map Grid.ofRows
private theorem box10542_5_gram10_right_eq : splitChild? row10542Orientation.signs box10542_5_gram10_run0 0 0 1 8 (149741392734026) true = box10542_5_gram10_right := by decide +kernel

private def box10542_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_5_gram11_run0 : Option (Grid 12) := box10542_5_gram11_run0Rows.map Grid.ofRows
private theorem box10542_5_gram11_run0_eq : (box10542_5_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_5_gram11_run0 := by decide +kernel

private theorem box10542_5_gram11_run : box10542_5_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_5_gram11_run0 :=
  box10542_5_gram11_run0_eq

def box10542_5_gram11 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_5_gram11_checked : box10542_5_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram11_run (by decide +kernel)

private def box10542_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram10_right.bind (run row10542Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10542_5_gram12_run0 : Option (Grid 12) := box10542_5_gram12_run0Rows.map Grid.ofRows
private theorem box10542_5_gram12_run0_eq : (box10542_5_gram10_right.bind (run row10542Orientation.signs 2 0x43919184)) = box10542_5_gram12_run0 := by decide +kernel

private theorem box10542_5_gram12_run : box10542_5_gram10_right.bind (run row10542Orientation.signs 2 0x43919184) = box10542_5_gram12_run0 :=
  box10542_5_gram12_run0_eq

private def box10542_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram12_run0 0 0 1 10 (162892689789986) false).map Grid.toRows)
private def box10542_5_gram12_left : Option (Grid 12) := box10542_5_gram12_leftRows.map Grid.ofRows
private theorem box10542_5_gram12_left_eq : splitChild? row10542Orientation.signs box10542_5_gram12_run0 0 0 1 10 (162892689789986) false = box10542_5_gram12_left := by decide +kernel

private def box10542_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram12_run0 0 0 1 10 (162892689789986) true).map Grid.toRows)
private def box10542_5_gram12_right : Option (Grid 12) := box10542_5_gram12_rightRows.map Grid.ofRows
private theorem box10542_5_gram12_right_eq : splitChild? row10542Orientation.signs box10542_5_gram12_run0 0 0 1 10 (162892689789986) true = box10542_5_gram12_right := by decide +kernel

private def box10542_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram12_left.bind (run row10542Orientation.signs 4 0x4310403143104031))).map Grid.toRows)
private def box10542_5_gram13_run0 : Option (Grid 12) := box10542_5_gram13_run0Rows.map Grid.ofRows
private theorem box10542_5_gram13_run0_eq : (box10542_5_gram12_left.bind (run row10542Orientation.signs 4 0x4310403143104031)) = box10542_5_gram13_run0 := by decide +kernel

private theorem box10542_5_gram13_run : box10542_5_gram12_left.bind (run row10542Orientation.signs 4 0x4310403143104031) = box10542_5_gram13_run0 :=
  box10542_5_gram13_run0_eq

private def box10542_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram13_run0 0 0 1 8 (177872945657068) false).map Grid.toRows)
private def box10542_5_gram13_left : Option (Grid 12) := box10542_5_gram13_leftRows.map Grid.ofRows
private theorem box10542_5_gram13_left_eq : splitChild? row10542Orientation.signs box10542_5_gram13_run0 0 0 1 8 (177872945657068) false = box10542_5_gram13_left := by decide +kernel

private def box10542_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram13_run0 0 0 1 8 (177872945657068) true).map Grid.toRows)
private def box10542_5_gram13_right : Option (Grid 12) := box10542_5_gram13_rightRows.map Grid.ofRows
private theorem box10542_5_gram13_right_eq : splitChild? row10542Orientation.signs box10542_5_gram13_run0 0 0 1 8 (177872945657068) true = box10542_5_gram13_right := by decide +kernel

private def box10542_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram13_left.bind (run row10542Orientation.signs 32 0xa432a2b142b1b29142913291923121b0ba403240431042104296b0949384b0849062923140316480431060a893844031a680a840431043914031b18491844381a0818031))).map Grid.toRows)
private def box10542_5_gram14_run0 : Option (Grid 12) := box10542_5_gram14_run0Rows.map Grid.ofRows
private theorem box10542_5_gram14_run0_eq : (box10542_5_gram13_left.bind (run row10542Orientation.signs 32 0xa432a2b142b1b29142913291923121b0ba403240431042104296b0949384b0849062923140316480431060a893844031a680a840431043914031b18491844381a0818031)) = box10542_5_gram14_run0 := by decide +kernel

private def box10542_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram14_run0.bind (run row10542Orientation.signs 2 0xa432a2b1))).map Grid.toRows)
private def box10542_5_gram14_run32 : Option (Grid 12) := box10542_5_gram14_run32Rows.map Grid.ofRows
private theorem box10542_5_gram14_run32_eq : (box10542_5_gram14_run0.bind (run row10542Orientation.signs 2 0xa432a2b1)) = box10542_5_gram14_run32 := by decide +kernel

private theorem box10542_5_gram14_run : box10542_5_gram13_left.bind (run row10542Orientation.signs 34 0xa432a2b142b1b29142913291923121b0ba403240431042104296b0949384b0849062923140316480431060a893844031a680a840431043914031b18491844381a0818031) = box10542_5_gram14_run32 :=
  run_from_eq row10542Orientation.signs 32 2 0xa432a2b142b1b29142913291923121b0ba403240431042104296b0949384b0849062923140316480431060a893844031a680a840431043914031b18491844381a0818031 box10542_5_gram14_run0_eq (box10542_5_gram14_run32_eq)

def box10542_5_gram14 : Tree 12 := .close 34 0xa432a2b142b1b29142913291923121b0ba403240431042104296b0949384b0849062923140316480431060a893844031a680a840431043914031b18491844381a0818031
private theorem box10542_5_gram14_checked : box10542_5_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram14_run (by decide +kernel)

private def box10542_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram13_right.bind (run row10542Orientation.signs 9 0xb391403193b8b3914391b384b18491848031))).map Grid.toRows)
private def box10542_5_gram15_run0 : Option (Grid 12) := box10542_5_gram15_run0Rows.map Grid.ofRows
private theorem box10542_5_gram15_run0_eq : (box10542_5_gram13_right.bind (run row10542Orientation.signs 9 0xb391403193b8b3914391b384b18491848031)) = box10542_5_gram15_run0 := by decide +kernel

private theorem box10542_5_gram15_run : box10542_5_gram13_right.bind (run row10542Orientation.signs 9 0xb391403193b8b3914391b384b18491848031) = box10542_5_gram15_run0 :=
  box10542_5_gram15_run0_eq

private def box10542_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram15_run0 0 0 1 10 (141336785394924) false).map Grid.toRows)
private def box10542_5_gram15_left : Option (Grid 12) := box10542_5_gram15_leftRows.map Grid.ofRows
private theorem box10542_5_gram15_left_eq : splitChild? row10542Orientation.signs box10542_5_gram15_run0 0 0 1 10 (141336785394924) false = box10542_5_gram15_left := by decide +kernel

private def box10542_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram15_run0 0 0 1 10 (141336785394924) true).map Grid.toRows)
private def box10542_5_gram15_right : Option (Grid 12) := box10542_5_gram15_rightRows.map Grid.ofRows
private theorem box10542_5_gram15_right_eq : splitChild? row10542Orientation.signs box10542_5_gram15_run0 0 0 1 10 (141336785394924) true = box10542_5_gram15_right := by decide +kernel

private theorem box10542_5_gram16_run : box10542_5_gram15_left.bind (run row10542Orientation.signs 0 0x0) = box10542_5_gram15_left :=
  run_from_zero row10542Orientation.signs 0 box10542_5_gram15_left

private def box10542_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram15_left 0 0 1 8 (191938722118589) false).map Grid.toRows)
private def box10542_5_gram16_left : Option (Grid 12) := box10542_5_gram16_leftRows.map Grid.ofRows
private theorem box10542_5_gram16_left_eq : splitChild? row10542Orientation.signs box10542_5_gram15_left 0 0 1 8 (191938722118589) false = box10542_5_gram16_left := by decide +kernel

private def box10542_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram15_left 0 0 1 8 (191938722118589) true).map Grid.toRows)
private def box10542_5_gram16_right : Option (Grid 12) := box10542_5_gram16_rightRows.map Grid.ofRows
private theorem box10542_5_gram16_right_eq : splitChild? row10542Orientation.signs box10542_5_gram15_left 0 0 1 8 (191938722118589) true = box10542_5_gram16_right := by decide +kernel

private def box10542_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram16_left.bind (run row10542Orientation.signs 14 0x10b9b098b094906292319031403193b860a8b38491844381a0818031))).map Grid.toRows)
private def box10542_5_gram17_run0 : Option (Grid 12) := box10542_5_gram17_run0Rows.map Grid.ofRows
private theorem box10542_5_gram17_run0_eq : (box10542_5_gram16_left.bind (run row10542Orientation.signs 14 0x10b9b098b094906292319031403193b860a8b38491844381a0818031)) = box10542_5_gram17_run0 := by decide +kernel

private theorem box10542_5_gram17_run : box10542_5_gram16_left.bind (run row10542Orientation.signs 14 0x10b9b098b094906292319031403193b860a8b38491844381a0818031) = box10542_5_gram17_run0 :=
  box10542_5_gram17_run0_eq

def box10542_5_gram17 : Tree 12 := .close 14 0x10b9b098b094906292319031403193b860a8b38491844381a0818031
private theorem box10542_5_gram17_checked : box10542_5_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram17_run (by decide +kernel)

private def box10542_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram16_right.bind (run row10542Orientation.signs 15 0x90629231903132404210429692314031648093b860a8b3844381a0818031))).map Grid.toRows)
private def box10542_5_gram18_run0 : Option (Grid 12) := box10542_5_gram18_run0Rows.map Grid.ofRows
private theorem box10542_5_gram18_run0_eq : (box10542_5_gram16_right.bind (run row10542Orientation.signs 15 0x90629231903132404210429692314031648093b860a8b3844381a0818031)) = box10542_5_gram18_run0 := by decide +kernel

private theorem box10542_5_gram18_run : box10542_5_gram16_right.bind (run row10542Orientation.signs 15 0x90629231903132404210429692314031648093b860a8b3844381a0818031) = box10542_5_gram18_run0 :=
  box10542_5_gram18_run0_eq

def box10542_5_gram18 : Tree 12 := .close 15 0x90629231903132404210429692314031648093b860a8b3844381a0818031
private theorem box10542_5_gram18_checked : box10542_5_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box10542_5_gram18_run (by decide +kernel)

def box10542_5_gram16 : Tree 12 := .split 0 0x0 1 8 (191938722118589) box10542_5_gram17 box10542_5_gram18
private theorem box10542_5_gram16_checked : box10542_5_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box10542_5_gram16_run box10542_5_gram16_left_eq box10542_5_gram16_right_eq box10542_5_gram17_checked box10542_5_gram18_checked

private def box10542_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram15_right.bind (run row10542Orientation.signs 11 0x85baba8585baba8585baba85a68085baba41a841a041))).map Grid.toRows)
private def box10542_5_gram19_run0 : Option (Grid 12) := box10542_5_gram19_run0Rows.map Grid.ofRows
private theorem box10542_5_gram19_run0_eq : (box10542_5_gram15_right.bind (run row10542Orientation.signs 11 0x85baba8585baba8585baba85a68085baba41a841a041)) = box10542_5_gram19_run0 := by decide +kernel

private theorem box10542_5_gram19_run : box10542_5_gram15_right.bind (run row10542Orientation.signs 11 0x85baba8585baba8585baba85a68085baba41a841a041) = box10542_5_gram19_run0 :=
  box10542_5_gram19_run0_eq

private def box10542_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram19_run0 0 0 1 8 (191938722118589) false).map Grid.toRows)
private def box10542_5_gram19_left : Option (Grid 12) := box10542_5_gram19_leftRows.map Grid.ofRows
private theorem box10542_5_gram19_left_eq : splitChild? row10542Orientation.signs box10542_5_gram19_run0 0 0 1 8 (191938722118589) false = box10542_5_gram19_left := by decide +kernel

private def box10542_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram19_run0 0 0 1 8 (191938722118589) true).map Grid.toRows)
private def box10542_5_gram19_right : Option (Grid 12) := box10542_5_gram19_rightRows.map Grid.ofRows
private theorem box10542_5_gram19_right_eq : splitChild? row10542Orientation.signs box10542_5_gram19_run0 0 0 1 8 (191938722118589) true = box10542_5_gram19_right := by decide +kernel

private def box10542_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram19_left.bind (run row10542Orientation.signs 32 0xb2a1b291a291a941923121b0b19032409130931093b8b0984296a286b2a5ba85b094b3849062b3914391ba41923190314031a68064808230421085ba93b860a8b384b18491844381a0814081a8418031))).map Grid.toRows)
private def box10542_5_gram20_run0 : Option (Grid 12) := box10542_5_gram20_run0Rows.map Grid.ofRows
private theorem box10542_5_gram20_run0_eq : (box10542_5_gram19_left.bind (run row10542Orientation.signs 32 0xb2a1b291a291a941923121b0b19032409130931093b8b0984296a286b2a5ba85b094b3849062b3914391ba41923190314031a68064808230421085ba93b860a8b384b18491844381a0814081a8418031)) = box10542_5_gram20_run0 := by decide +kernel

private def box10542_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram20_run0.bind (run row10542Orientation.signs 8 0xb2a1b291a291a941923121b0b1903240))).map Grid.toRows)
private def box10542_5_gram20_run32 : Option (Grid 12) := box10542_5_gram20_run32Rows.map Grid.ofRows
private theorem box10542_5_gram20_run32_eq : (box10542_5_gram20_run0.bind (run row10542Orientation.signs 8 0xb2a1b291a291a941923121b0b1903240)) = box10542_5_gram20_run32 := by decide +kernel

private theorem box10542_5_gram20_run : box10542_5_gram19_left.bind (run row10542Orientation.signs 40 0xb2a1b291a291a941923121b0b19032409130931093b8b0984296a286b2a5ba85b094b3849062b3914391ba41923190314031a68064808230421085ba93b860a8b384b18491844381a0814081a8418031) = box10542_5_gram20_run32 :=
  run_from_eq row10542Orientation.signs 32 8 0xb2a1b291a291a941923121b0b19032409130931093b8b0984296a286b2a5ba85b094b3849062b3914391ba41923190314031a68064808230421085ba93b860a8b384b18491844381a0814081a8418031 box10542_5_gram20_run0_eq (box10542_5_gram20_run32_eq)

def box10542_5_gram20 : Tree 12 := .close 40 0xb2a1b291a291a941923121b0b19032409130931093b8b0984296a286b2a5ba85b094b3849062b3914391ba41923190314031a68064808230421085ba93b860a8b384b18491844381a0814081a8418031
private theorem box10542_5_gram20_checked : box10542_5_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram20_run (by decide +kernel)

private def box10542_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram19_right.bind (run row10542Orientation.signs 28 0x906260529231903150ba93b860a8a8b5a0b5ba85b384b084a083b391a3914391ba41a941403185ba93b850a8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_5_gram21_run0 : Option (Grid 12) := box10542_5_gram21_run0Rows.map Grid.ofRows
private theorem box10542_5_gram21_run0_eq : (box10542_5_gram19_right.bind (run row10542Orientation.signs 28 0x906260529231903150ba93b860a8a8b5a0b5ba85b384b084a083b391a3914391ba41a941403185ba93b850a8b384b18491844381a8418031)) = box10542_5_gram21_run0 := by decide +kernel

private theorem box10542_5_gram21_run : box10542_5_gram19_right.bind (run row10542Orientation.signs 28 0x906260529231903150ba93b860a8a8b5a0b5ba85b384b084a083b391a3914391ba41a941403185ba93b850a8b384b18491844381a8418031) = box10542_5_gram21_run0 :=
  box10542_5_gram21_run0_eq

def box10542_5_gram21 : Tree 12 := .close 28 0x906260529231903150ba93b860a8a8b5a0b5ba85b384b084a083b391a3914391ba41a941403185ba93b850a8b384b18491844381a8418031
private theorem box10542_5_gram21_checked : box10542_5_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box10542_5_gram21_run (by decide +kernel)

def box10542_5_gram19 : Tree 12 := .split 11 0x85baba8585baba8585baba85a68085baba41a841a041 1 8 (191938722118589) box10542_5_gram20 box10542_5_gram21
private theorem box10542_5_gram19_checked : box10542_5_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram19_run box10542_5_gram19_left_eq box10542_5_gram19_right_eq box10542_5_gram20_checked box10542_5_gram21_checked

def box10542_5_gram15 : Tree 12 := .split 9 0xb391403193b8b3914391b384b18491848031 1 10 (141336785394924) box10542_5_gram16 box10542_5_gram19
private theorem box10542_5_gram15_checked : box10542_5_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram15_run box10542_5_gram15_left_eq box10542_5_gram15_right_eq box10542_5_gram16_checked box10542_5_gram19_checked

def box10542_5_gram13 : Tree 12 := .split 4 0x4310403143104031 1 8 (177872945657068) box10542_5_gram14 box10542_5_gram15
private theorem box10542_5_gram13_checked : box10542_5_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box10542_5_gram13_run box10542_5_gram13_left_eq box10542_5_gram13_right_eq box10542_5_gram14_checked box10542_5_gram15_checked

private def box10542_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram12_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_5_gram22_run0 : Option (Grid 12) := box10542_5_gram22_run0Rows.map Grid.ofRows
private theorem box10542_5_gram22_run0_eq : (box10542_5_gram12_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_5_gram22_run0 := by decide +kernel

private theorem box10542_5_gram22_run : box10542_5_gram12_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_5_gram22_run0 :=
  box10542_5_gram22_run0_eq

private def box10542_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram22_run0 0 0 1 8 (177872945657068) false).map Grid.toRows)
private def box10542_5_gram22_left : Option (Grid 12) := box10542_5_gram22_leftRows.map Grid.ofRows
private theorem box10542_5_gram22_left_eq : splitChild? row10542Orientation.signs box10542_5_gram22_run0 0 0 1 8 (177872945657068) false = box10542_5_gram22_left := by decide +kernel

private def box10542_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram22_run0 0 0 1 8 (177872945657068) true).map Grid.toRows)
private def box10542_5_gram22_right : Option (Grid 12) := box10542_5_gram22_rightRows.map Grid.ofRows
private theorem box10542_5_gram22_right_eq : splitChild? row10542Orientation.signs box10542_5_gram22_run0 0 0 1 8 (177872945657068) true = box10542_5_gram22_right := by decide +kernel

private def box10542_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram22_left.bind (run row10542Orientation.signs 27 0x40988094906292714031431060a897a372a371a3a391a9414031a680a8404310a9b4a183a3914391ba414031b1849184a08343818031))).map Grid.toRows)
private def box10542_5_gram23_run0 : Option (Grid 12) := box10542_5_gram23_run0Rows.map Grid.ofRows
private theorem box10542_5_gram23_run0_eq : (box10542_5_gram22_left.bind (run row10542Orientation.signs 27 0x40988094906292714031431060a897a372a371a3a391a9414031a680a8404310a9b4a183a3914391ba414031b1849184a08343818031)) = box10542_5_gram23_run0 := by decide +kernel

private theorem box10542_5_gram23_run : box10542_5_gram22_left.bind (run row10542Orientation.signs 27 0x40988094906292714031431060a897a372a371a3a391a9414031a680a8404310a9b4a183a3914391ba414031b1849184a08343818031) = box10542_5_gram23_run0 :=
  box10542_5_gram23_run0_eq

def box10542_5_gram23 : Tree 12 := .close 27 0x40988094906292714031431060a897a372a371a3a391a9414031a680a8404310a9b4a183a3914391ba414031b1849184a08343818031
private theorem box10542_5_gram23_checked : box10542_5_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram23_run (by decide +kernel)

private def box10542_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram22_right.bind (run row10542Orientation.signs 2 0xb1849184))).map Grid.toRows)
private def box10542_5_gram24_run0 : Option (Grid 12) := box10542_5_gram24_run0Rows.map Grid.ofRows
private theorem box10542_5_gram24_run0_eq : (box10542_5_gram22_right.bind (run row10542Orientation.signs 2 0xb1849184)) = box10542_5_gram24_run0 := by decide +kernel

private theorem box10542_5_gram24_run : box10542_5_gram22_right.bind (run row10542Orientation.signs 2 0xb1849184) = box10542_5_gram24_run0 :=
  box10542_5_gram24_run0_eq

private def box10542_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram24_run0 0 0 1 10 (183887978663891) false).map Grid.toRows)
private def box10542_5_gram24_left : Option (Grid 12) := box10542_5_gram24_leftRows.map Grid.ofRows
private theorem box10542_5_gram24_left_eq : splitChild? row10542Orientation.signs box10542_5_gram24_run0 0 0 1 10 (183887978663891) false = box10542_5_gram24_left := by decide +kernel

private def box10542_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram24_run0 0 0 1 10 (183887978663891) true).map Grid.toRows)
private def box10542_5_gram24_right : Option (Grid 12) := box10542_5_gram24_rightRows.map Grid.ofRows
private theorem box10542_5_gram24_right_eq : splitChild? row10542Orientation.signs box10542_5_gram24_run0 0 0 1 10 (183887978663891) true = box10542_5_gram24_right := by decide +kernel

private def box10542_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram24_left.bind (run row10542Orientation.signs 7 0x85baba8551a485baa391ba41a941))).map Grid.toRows)
private def box10542_5_gram25_run0 : Option (Grid 12) := box10542_5_gram25_run0Rows.map Grid.ofRows
private theorem box10542_5_gram25_run0_eq : (box10542_5_gram24_left.bind (run row10542Orientation.signs 7 0x85baba8551a485baa391ba41a941)) = box10542_5_gram25_run0 := by decide +kernel

private theorem box10542_5_gram25_run : box10542_5_gram24_left.bind (run row10542Orientation.signs 7 0x85baba8551a485baa391ba41a941) = box10542_5_gram25_run0 :=
  box10542_5_gram25_run0_eq

private def box10542_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram25_run0 0 0 1 8 (191938722118589) false).map Grid.toRows)
private def box10542_5_gram25_left : Option (Grid 12) := box10542_5_gram25_leftRows.map Grid.ofRows
private theorem box10542_5_gram25_left_eq : splitChild? row10542Orientation.signs box10542_5_gram25_run0 0 0 1 8 (191938722118589) false = box10542_5_gram25_left := by decide +kernel

private def box10542_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_5_gram25_run0 0 0 1 8 (191938722118589) true).map Grid.toRows)
private def box10542_5_gram25_right : Option (Grid 12) := box10542_5_gram25_rightRows.map Grid.ofRows
private theorem box10542_5_gram25_right_eq : splitChild? row10542Orientation.signs box10542_5_gram25_run0 0 0 1 8 (191938722118589) true = box10542_5_gram25_right := by decide +kernel

private def box10542_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram25_left.bind (run row10542Orientation.signs 32 0x905295a1923190313240421051ba50ba51b995b893a850a84296a8b5b08495a3a3919381ba41a94192314031648093a853a860a8b1849184a08343814081a8418031))).map Grid.toRows)
private def box10542_5_gram26_run0 : Option (Grid 12) := box10542_5_gram26_run0Rows.map Grid.ofRows
private theorem box10542_5_gram26_run0_eq : (box10542_5_gram25_left.bind (run row10542Orientation.signs 32 0x905295a1923190313240421051ba50ba51b995b893a850a84296a8b5b08495a3a3919381ba41a94192314031648093a853a860a8b1849184a08343814081a8418031)) = box10542_5_gram26_run0 := by decide +kernel

private def box10542_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram26_run0.bind (run row10542Orientation.signs 1 0x9052))).map Grid.toRows)
private def box10542_5_gram26_run32 : Option (Grid 12) := box10542_5_gram26_run32Rows.map Grid.ofRows
private theorem box10542_5_gram26_run32_eq : (box10542_5_gram26_run0.bind (run row10542Orientation.signs 1 0x9052)) = box10542_5_gram26_run32 := by decide +kernel

private theorem box10542_5_gram26_run : box10542_5_gram25_left.bind (run row10542Orientation.signs 33 0x905295a1923190313240421051ba50ba51b995b893a850a84296a8b5b08495a3a3919381ba41a94192314031648093a853a860a8b1849184a08343814081a8418031) = box10542_5_gram26_run32 :=
  run_from_eq row10542Orientation.signs 32 1 0x905295a1923190313240421051ba50ba51b995b893a850a84296a8b5b08495a3a3919381ba41a94192314031648093a853a860a8b1849184a08343814081a8418031 box10542_5_gram26_run0_eq (box10542_5_gram26_run32_eq)

def box10542_5_gram26 : Tree 12 := .close 33 0x905295a1923190313240421051ba50ba51b995b893a850a84296a8b5b08495a3a3919381ba41a94192314031648093a853a860a8b1849184a08343814081a8418031
private theorem box10542_5_gram26_checked : box10542_5_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box10542_5_gram26_run (by decide +kernel)

private def box10542_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram25_right.bind (run row10542Orientation.signs 23 0x906260529231903150ba93a860a850a8a697a8b5ba85b08497a3b043b391a3914391ba41a941b184918443818031))).map Grid.toRows)
private def box10542_5_gram27_run0 : Option (Grid 12) := box10542_5_gram27_run0Rows.map Grid.ofRows
private theorem box10542_5_gram27_run0_eq : (box10542_5_gram25_right.bind (run row10542Orientation.signs 23 0x906260529231903150ba93a860a850a8a697a8b5ba85b08497a3b043b391a3914391ba41a941b184918443818031)) = box10542_5_gram27_run0 := by decide +kernel

private theorem box10542_5_gram27_run : box10542_5_gram25_right.bind (run row10542Orientation.signs 23 0x906260529231903150ba93a860a850a8a697a8b5ba85b08497a3b043b391a3914391ba41a941b184918443818031) = box10542_5_gram27_run0 :=
  box10542_5_gram27_run0_eq

def box10542_5_gram27 : Tree 12 := .close 23 0x906260529231903150ba93a860a850a8a697a8b5ba85b08497a3b043b391a3914391ba41a941b184918443818031
private theorem box10542_5_gram27_checked : box10542_5_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box10542_5_gram27_run (by decide +kernel)

def box10542_5_gram25 : Tree 12 := .split 7 0x85baba8551a485baa391ba41a941 1 8 (191938722118589) box10542_5_gram26 box10542_5_gram27
private theorem box10542_5_gram25_checked : box10542_5_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box10542_5_gram25_run box10542_5_gram25_left_eq box10542_5_gram25_right_eq box10542_5_gram26_checked box10542_5_gram27_checked

private def box10542_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_5_gram24_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_5_gram28_run0 : Option (Grid 12) := box10542_5_gram28_run0Rows.map Grid.ofRows
private theorem box10542_5_gram28_run0_eq : (box10542_5_gram24_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_5_gram28_run0 := by decide +kernel

private theorem box10542_5_gram28_run : box10542_5_gram24_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_5_gram28_run0 :=
  box10542_5_gram28_run0_eq

def box10542_5_gram28 : Tree 12 := .close 1 0xa031
private theorem box10542_5_gram28_checked : box10542_5_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box10542_5_gram28_run (by decide +kernel)

def box10542_5_gram24 : Tree 12 := .split 2 0xb1849184 1 10 (183887978663891) box10542_5_gram25 box10542_5_gram28
private theorem box10542_5_gram24_checked : box10542_5_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram24_run box10542_5_gram24_left_eq box10542_5_gram24_right_eq box10542_5_gram25_checked box10542_5_gram28_checked

def box10542_5_gram22 : Tree 12 := .split 1 0xa041 1 8 (177872945657068) box10542_5_gram23 box10542_5_gram24
private theorem box10542_5_gram22_checked : box10542_5_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram22_run box10542_5_gram22_left_eq box10542_5_gram22_right_eq box10542_5_gram23_checked box10542_5_gram24_checked

def box10542_5_gram12 : Tree 12 := .split 2 0x43919184 1 10 (162892689789986) box10542_5_gram13 box10542_5_gram22
private theorem box10542_5_gram12_checked : box10542_5_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram12_run box10542_5_gram12_left_eq box10542_5_gram12_right_eq box10542_5_gram13_checked box10542_5_gram22_checked

def box10542_5_gram10 : Tree 12 := .split 8 0x814343104031431040314310a0414031 1 8 (149741392734026) box10542_5_gram11 box10542_5_gram12
private theorem box10542_5_gram10_checked : box10542_5_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_5_gram10_run box10542_5_gram10_left_eq box10542_5_gram10_right_eq box10542_5_gram11_checked box10542_5_gram12_checked

def box10542_5_gram0 : Tree 12 := .split 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130 1 10 (119780880999862) box10542_5_gram1 box10542_5_gram10
private theorem box10542_5_gram0_checked : box10542_5_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_5_start = true :=
  Tree.checkToFrom_split_eq box10542_5_gram0_run box10542_5_gram0_left_eq box10542_5_gram0_right_eq box10542_5_gram1_checked box10542_5_gram10_checked

def box10542_5 : CoherenceTree 12 := .box box10542_5_gram0

theorem box10542_5_checked : box10542_5.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10542_5_gram0)
    box10542_5_start_eq box10542_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
