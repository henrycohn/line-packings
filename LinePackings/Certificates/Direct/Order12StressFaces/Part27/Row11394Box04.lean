module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11394_4_start : Option (Grid 12) := box11394_4_startRows.map Grid.ofRows
private theorem box11394_4_start_eq : (some (angleStart row11394Pattern row11394Cuts (205265626766245, 205635062673177))) = box11394_4_start := by decide +kernel

private def box11394_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_start.bind (run row11394Orientation.signs 30 0xb580b4a9b084a4b9b4a9a4b9b4a9a4b9b4a9a4b9b4a9a5714031a4b9b4a951a78143a17243812130a4b9b4a9a2b6b276a384a1738143b07243813270))).map Grid.toRows)
private def box11394_4_gram0_run0 : Option (Grid 12) := box11394_4_gram0_run0Rows.map Grid.ofRows
private theorem box11394_4_gram0_run0_eq : (box11394_4_start.bind (run row11394Orientation.signs 30 0xb580b4a9b084a4b9b4a9a4b9b4a9a4b9b4a9a4b9b4a9a5714031a4b9b4a951a78143a17243812130a4b9b4a9a2b6b276a384a1738143b07243813270)) = box11394_4_gram0_run0 := by decide +kernel

private theorem box11394_4_gram0_run : box11394_4_start.bind (run row11394Orientation.signs 30 0xb580b4a9b084a4b9b4a9a4b9b4a9a4b9b4a9a4b9b4a9a5714031a4b9b4a951a78143a17243812130a4b9b4a9a2b6b276a384a1738143b07243813270) = box11394_4_gram0_run0 :=
  box11394_4_gram0_run0_eq

private def box11394_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram0_run0 0 0 5 11 (-98147507549420) false).map Grid.toRows)
private def box11394_4_gram0_left : Option (Grid 12) := box11394_4_gram0_leftRows.map Grid.ofRows
private theorem box11394_4_gram0_left_eq : splitChild? row11394Orientation.signs box11394_4_gram0_run0 0 0 5 11 (-98147507549420) false = box11394_4_gram0_left := by decide +kernel

private def box11394_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram0_run0 0 0 5 11 (-98147507549420) true).map Grid.toRows)
private def box11394_4_gram0_right : Option (Grid 12) := box11394_4_gram0_rightRows.map Grid.ofRows
private theorem box11394_4_gram0_right_eq : splitChild? row11394Orientation.signs box11394_4_gram0_run0 0 0 5 11 (-98147507549420) true = box11394_4_gram0_right := by decide +kernel

private def box11394_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram0_left.bind (run row11394Orientation.signs 3 0xa5b882b5b154))).map Grid.toRows)
private def box11394_4_gram1_run0 : Option (Grid 12) := box11394_4_gram1_run0Rows.map Grid.ofRows
private theorem box11394_4_gram1_run0_eq : (box11394_4_gram0_left.bind (run row11394Orientation.signs 3 0xa5b882b5b154)) = box11394_4_gram1_run0 := by decide +kernel

private theorem box11394_4_gram1_run : box11394_4_gram0_left.bind (run row11394Orientation.signs 3 0xa5b882b5b154) = box11394_4_gram1_run0 :=
  box11394_4_gram1_run0_eq

private def box11394_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram1_run0 0 0 5 10 (83800197024340) false).map Grid.toRows)
private def box11394_4_gram1_left : Option (Grid 12) := box11394_4_gram1_leftRows.map Grid.ofRows
private theorem box11394_4_gram1_left_eq : splitChild? row11394Orientation.signs box11394_4_gram1_run0 0 0 5 10 (83800197024340) false = box11394_4_gram1_left := by decide +kernel

private def box11394_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram1_run0 0 0 5 10 (83800197024340) true).map Grid.toRows)
private def box11394_4_gram1_right : Option (Grid 12) := box11394_4_gram1_rightRows.map Grid.ofRows
private theorem box11394_4_gram1_right_eq : splitChild? row11394Orientation.signs box11394_4_gram1_run0 0 0 5 10 (83800197024340) true = box11394_4_gram1_right := by decide +kernel

private theorem box11394_4_gram2_run : box11394_4_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_4_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_4_gram1_left

private def box11394_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram1_left 0 0 5 11 (-138268791360175) false).map Grid.toRows)
private def box11394_4_gram2_left : Option (Grid 12) := box11394_4_gram2_leftRows.map Grid.ofRows
private theorem box11394_4_gram2_left_eq : splitChild? row11394Orientation.signs box11394_4_gram1_left 0 0 5 11 (-138268791360175) false = box11394_4_gram2_left := by decide +kernel

private def box11394_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram1_left 0 0 5 11 (-138268791360175) true).map Grid.toRows)
private def box11394_4_gram2_right : Option (Grid 12) := box11394_4_gram2_rightRows.map Grid.ofRows
private theorem box11394_4_gram2_right_eq : splitChild? row11394Orientation.signs box11394_4_gram1_left 0 0 5 11 (-138268791360175) true = box11394_4_gram2_right := by decide +kernel

private def box11394_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485))).map Grid.toRows)
private def box11394_4_gram3_run0 : Option (Grid 12) := box11394_4_gram3_run0Rows.map Grid.ofRows
private theorem box11394_4_gram3_run0_eq : (box11394_4_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485)) = box11394_4_gram3_run0 := by decide +kernel

private theorem box11394_4_gram3_run : box11394_4_gram2_left.bind (run row11394Orientation.signs 7 0x74a2a4b9a2b6b2a674b5a2b5b485) = box11394_4_gram3_run0 :=
  box11394_4_gram3_run0_eq

def box11394_4_gram3 : Tree 12 := .close 7 0x74a2a4b9a2b6b2a674b5a2b5b485
private theorem box11394_4_gram3_checked : box11394_4_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram3_run (by decide +kernel)

private def box11394_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram2_right.bind (run row11394Orientation.signs 3 0x873274b582b5))).map Grid.toRows)
private def box11394_4_gram4_run0 : Option (Grid 12) := box11394_4_gram4_run0Rows.map Grid.ofRows
private theorem box11394_4_gram4_run0_eq : (box11394_4_gram2_right.bind (run row11394Orientation.signs 3 0x873274b582b5)) = box11394_4_gram4_run0 := by decide +kernel

private theorem box11394_4_gram4_run : box11394_4_gram2_right.bind (run row11394Orientation.signs 3 0x873274b582b5) = box11394_4_gram4_run0 :=
  box11394_4_gram4_run0_eq

private def box11394_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram4_run0 0 0 5 10 (50852568476125) false).map Grid.toRows)
private def box11394_4_gram4_left : Option (Grid 12) := box11394_4_gram4_leftRows.map Grid.ofRows
private theorem box11394_4_gram4_left_eq : splitChild? row11394Orientation.signs box11394_4_gram4_run0 0 0 5 10 (50852568476125) false = box11394_4_gram4_left := by decide +kernel

private def box11394_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram4_run0 0 0 5 10 (50852568476125) true).map Grid.toRows)
private def box11394_4_gram4_right : Option (Grid 12) := box11394_4_gram4_rightRows.map Grid.ofRows
private theorem box11394_4_gram4_right_eq : splitChild? row11394Orientation.signs box11394_4_gram4_run0 0 0 5 10 (50852568476125) true = box11394_4_gram4_right := by decide +kernel

private def box11394_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram4_left.bind (run row11394Orientation.signs 13 0x213032707032327070323270703232707084a2b6b27687a576a5))).map Grid.toRows)
private def box11394_4_gram5_run0 : Option (Grid 12) := box11394_4_gram5_run0Rows.map Grid.ofRows
private theorem box11394_4_gram5_run0_eq : (box11394_4_gram4_left.bind (run row11394Orientation.signs 13 0x213032707032327070323270703232707084a2b6b27687a576a5)) = box11394_4_gram5_run0 := by decide +kernel

private theorem box11394_4_gram5_run : box11394_4_gram4_left.bind (run row11394Orientation.signs 13 0x213032707032327070323270703232707084a2b6b27687a576a5) = box11394_4_gram5_run0 :=
  box11394_4_gram5_run0_eq

private def box11394_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram5_run0 0 0 5 11 (-118208149454798) false).map Grid.toRows)
private def box11394_4_gram5_left : Option (Grid 12) := box11394_4_gram5_leftRows.map Grid.ofRows
private theorem box11394_4_gram5_left_eq : splitChild? row11394Orientation.signs box11394_4_gram5_run0 0 0 5 11 (-118208149454798) false = box11394_4_gram5_left := by decide +kernel

private def box11394_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram5_run0 0 0 5 11 (-118208149454798) true).map Grid.toRows)
private def box11394_4_gram5_right : Option (Grid 12) := box11394_4_gram5_rightRows.map Grid.ofRows
private theorem box11394_4_gram5_right_eq : splitChild? row11394Orientation.signs box11394_4_gram5_run0 0 0 5 11 (-118208149454798) true = box11394_4_gram5_right := by decide +kernel

private def box11394_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram5_left.bind (run row11394Orientation.signs 15 0xa54242baa4b9b4a9a2b6b2a6a2544271a4b942a7a2b6b2a674b5a2b5b485))).map Grid.toRows)
private def box11394_4_gram6_run0 : Option (Grid 12) := box11394_4_gram6_run0Rows.map Grid.ofRows
private theorem box11394_4_gram6_run0_eq : (box11394_4_gram5_left.bind (run row11394Orientation.signs 15 0xa54242baa4b9b4a9a2b6b2a6a2544271a4b942a7a2b6b2a674b5a2b5b485)) = box11394_4_gram6_run0 := by decide +kernel

private theorem box11394_4_gram6_run : box11394_4_gram5_left.bind (run row11394Orientation.signs 15 0xa54242baa4b9b4a9a2b6b2a6a2544271a4b942a7a2b6b2a674b5a2b5b485) = box11394_4_gram6_run0 :=
  box11394_4_gram6_run0_eq

def box11394_4_gram6 : Tree 12 := .close 15 0xa54242baa4b9b4a9a2b6b2a6a2544271a4b942a7a2b6b2a674b5a2b5b485
private theorem box11394_4_gram6_checked : box11394_4_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram6_run (by decide +kernel)

private theorem box11394_4_gram7_run : box11394_4_gram5_right.bind (run row11394Orientation.signs 0 0x0) = box11394_4_gram5_right :=
  run_from_zero row11394Orientation.signs 0 box11394_4_gram5_right

private def box11394_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram5_right 0 0 5 10 (34378754202017) false).map Grid.toRows)
private def box11394_4_gram7_left : Option (Grid 12) := box11394_4_gram7_leftRows.map Grid.ofRows
private theorem box11394_4_gram7_left_eq : splitChild? row11394Orientation.signs box11394_4_gram5_right 0 0 5 10 (34378754202017) false = box11394_4_gram7_left := by decide +kernel

private def box11394_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram5_right 0 0 5 10 (34378754202017) true).map Grid.toRows)
private def box11394_4_gram7_right : Option (Grid 12) := box11394_4_gram7_rightRows.map Grid.ofRows
private theorem box11394_4_gram7_right_eq : splitChild? row11394Orientation.signs box11394_4_gram5_right 0 0 5 10 (34378754202017) true = box11394_4_gram7_right := by decide +kernel

private def box11394_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485))).map Grid.toRows)
private def box11394_4_gram8_run0 : Option (Grid 12) := box11394_4_gram8_run0Rows.map Grid.ofRows
private theorem box11394_4_gram8_run0_eq : (box11394_4_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485)) = box11394_4_gram8_run0 := by decide +kernel

private theorem box11394_4_gram8_run : box11394_4_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485) = box11394_4_gram8_run0 :=
  box11394_4_gram8_run0_eq

def box11394_4_gram8 : Tree 12 := .close 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485
private theorem box11394_4_gram8_checked : box11394_4_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram8_run (by decide +kernel)

private def box11394_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram7_right.bind (run row11394Orientation.signs 20 0x74b6b496b476b475647574657694645242a7a49797b574b576a5b4956475a26595ba65baa7b574a5))).map Grid.toRows)
private def box11394_4_gram9_run0 : Option (Grid 12) := box11394_4_gram9_run0Rows.map Grid.ofRows
private theorem box11394_4_gram9_run0_eq : (box11394_4_gram7_right.bind (run row11394Orientation.signs 20 0x74b6b496b476b475647574657694645242a7a49797b574b576a5b4956475a26595ba65baa7b574a5)) = box11394_4_gram9_run0 := by decide +kernel

private theorem box11394_4_gram9_run : box11394_4_gram7_right.bind (run row11394Orientation.signs 20 0x74b6b496b476b475647574657694645242a7a49797b574b576a5b4956475a26595ba65baa7b574a5) = box11394_4_gram9_run0 :=
  box11394_4_gram9_run0_eq

def box11394_4_gram9 : Tree 12 := .close 20 0x74b6b496b476b475647574657694645242a7a49797b574b576a5b4956475a26595ba65baa7b574a5
private theorem box11394_4_gram9_checked : box11394_4_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram9_run (by decide +kernel)

def box11394_4_gram7 : Tree 12 := .split 0 0x0 5 10 (34378754202017) box11394_4_gram8 box11394_4_gram9
private theorem box11394_4_gram7_checked : box11394_4_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram7_run box11394_4_gram7_left_eq box11394_4_gram7_right_eq box11394_4_gram8_checked box11394_4_gram9_checked

def box11394_4_gram5 : Tree 12 := .split 13 0x213032707032327070323270703232707084a2b6b27687a576a5 5 11 (-118208149454798) box11394_4_gram6 box11394_4_gram7
private theorem box11394_4_gram5_checked : box11394_4_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram5_run box11394_4_gram5_left_eq box11394_4_gram5_right_eq box11394_4_gram6_checked box11394_4_gram7_checked

private def box11394_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram4_right.bind (run row11394Orientation.signs 32 0xb4a9b475a47274323241213043204210321021b842a7a2b6b2a674b582a5b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475))).map Grid.toRows)
private def box11394_4_gram10_run0 : Option (Grid 12) := box11394_4_gram10_run0Rows.map Grid.ofRows
private theorem box11394_4_gram10_run0_eq : (box11394_4_gram4_right.bind (run row11394Orientation.signs 32 0xb4a9b475a47274323241213043204210321021b842a7a2b6b2a674b582a5b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475)) = box11394_4_gram10_run0 := by decide +kernel

private def box11394_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram10_run0.bind (run row11394Orientation.signs 14 0xb4a9b475a47274323241213043204210321021b842a7a2b6b2a674b5))).map Grid.toRows)
private def box11394_4_gram10_run32 : Option (Grid 12) := box11394_4_gram10_run32Rows.map Grid.ofRows
private theorem box11394_4_gram10_run32_eq : (box11394_4_gram10_run0.bind (run row11394Orientation.signs 14 0xb4a9b475a47274323241213043204210321021b842a7a2b6b2a674b5)) = box11394_4_gram10_run32 := by decide +kernel

private theorem box11394_4_gram10_run : box11394_4_gram4_right.bind (run row11394Orientation.signs 46 0xb4a9b475a47274323241213043204210321021b842a7a2b6b2a674b582a5b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475) = box11394_4_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 14 0xb4a9b475a47274323241213043204210321021b842a7a2b6b2a674b582a5b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475 box11394_4_gram10_run0_eq (box11394_4_gram10_run32_eq)

def box11394_4_gram10 : Tree 12 := .close 46 0xb4a9b475a47274323241213043204210321021b842a7a2b6b2a674b582a5b154814381b2b1724031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b15440314320a4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475
private theorem box11394_4_gram10_checked : box11394_4_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram10_run (by decide +kernel)

def box11394_4_gram4 : Tree 12 := .split 3 0x873274b582b5 5 10 (50852568476125) box11394_4_gram5 box11394_4_gram10
private theorem box11394_4_gram4_checked : box11394_4_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram4_run box11394_4_gram4_left_eq box11394_4_gram4_right_eq box11394_4_gram5_checked box11394_4_gram10_checked

def box11394_4_gram2 : Tree 12 := .split 0 0x0 5 11 (-138268791360175) box11394_4_gram3 box11394_4_gram4
private theorem box11394_4_gram2_checked : box11394_4_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram2_run box11394_4_gram2_left_eq box11394_4_gram2_right_eq box11394_4_gram3_checked box11394_4_gram4_checked

private def box11394_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram1_right.bind (run row11394Orientation.signs 18 0xa48343a2a372a342324121304320321042baa4b921b8a2b6b2a6a2b5b4a582a5b1a5a285))).map Grid.toRows)
private def box11394_4_gram11_run0 : Option (Grid 12) := box11394_4_gram11_run0Rows.map Grid.ofRows
private theorem box11394_4_gram11_run0_eq : (box11394_4_gram1_right.bind (run row11394Orientation.signs 18 0xa48343a2a372a342324121304320321042baa4b921b8a2b6b2a6a2b5b4a582a5b1a5a285)) = box11394_4_gram11_run0 := by decide +kernel

private theorem box11394_4_gram11_run : box11394_4_gram1_right.bind (run row11394Orientation.signs 18 0xa48343a2a372a342324121304320321042baa4b921b8a2b6b2a6a2b5b4a582a5b1a5a285) = box11394_4_gram11_run0 :=
  box11394_4_gram11_run0_eq

def box11394_4_gram11 : Tree 12 := .close 18 0xa48343a2a372a342324121304320321042baa4b921b8a2b6b2a6a2b5b4a582a5b1a5a285
private theorem box11394_4_gram11_checked : box11394_4_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram11_run (by decide +kernel)

def box11394_4_gram1 : Tree 12 := .split 3 0xa5b882b5b154 5 10 (83800197024340) box11394_4_gram2 box11394_4_gram11
private theorem box11394_4_gram1_checked : box11394_4_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram1_run box11394_4_gram1_left_eq box11394_4_gram1_right_eq box11394_4_gram2_checked box11394_4_gram11_checked

private theorem box11394_4_gram12_run : box11394_4_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_4_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_4_gram0_right

private def box11394_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram0_right 0 0 5 10 (98035899557059) false).map Grid.toRows)
private def box11394_4_gram12_left : Option (Grid 12) := box11394_4_gram12_leftRows.map Grid.ofRows
private theorem box11394_4_gram12_left_eq : splitChild? row11394Orientation.signs box11394_4_gram0_right 0 0 5 10 (98035899557059) false = box11394_4_gram12_left := by decide +kernel

private def box11394_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram0_right 0 0 5 10 (98035899557059) true).map Grid.toRows)
private def box11394_4_gram12_right : Option (Grid 12) := box11394_4_gram12_rightRows.map Grid.ofRows
private theorem box11394_4_gram12_right_eq : splitChild? row11394Orientation.signs box11394_4_gram0_right 0 0 5 10 (98035899557059) true = box11394_4_gram12_right := by decide +kernel

private theorem box11394_4_gram13_run : box11394_4_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_4_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_4_gram12_left

private def box11394_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram12_left 0 0 5 11 (-58026223738665) false).map Grid.toRows)
private def box11394_4_gram13_left : Option (Grid 12) := box11394_4_gram13_leftRows.map Grid.ofRows
private theorem box11394_4_gram13_left_eq : splitChild? row11394Orientation.signs box11394_4_gram12_left 0 0 5 11 (-58026223738665) false = box11394_4_gram13_left := by decide +kernel

private def box11394_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram12_left 0 0 5 11 (-58026223738665) true).map Grid.toRows)
private def box11394_4_gram13_right : Option (Grid 12) := box11394_4_gram13_rightRows.map Grid.ofRows
private theorem box11394_4_gram13_right_eq : splitChild? row11394Orientation.signs box11394_4_gram12_left 0 0 5 11 (-58026223738665) true = box11394_4_gram13_right := by decide +kernel

private theorem box11394_4_gram14_run : box11394_4_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_4_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_4_gram13_left

private def box11394_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram13_left 0 0 5 10 (57970419742484) false).map Grid.toRows)
private def box11394_4_gram14_left : Option (Grid 12) := box11394_4_gram14_leftRows.map Grid.ofRows
private theorem box11394_4_gram14_left_eq : splitChild? row11394Orientation.signs box11394_4_gram13_left 0 0 5 10 (57970419742484) false = box11394_4_gram14_left := by decide +kernel

private def box11394_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram13_left 0 0 5 10 (57970419742484) true).map Grid.toRows)
private def box11394_4_gram14_right : Option (Grid 12) := box11394_4_gram14_rightRows.map Grid.ofRows
private theorem box11394_4_gram14_right_eq : splitChild? row11394Orientation.signs box11394_4_gram13_left 0 0 5 10 (57970419742484) true = box11394_4_gram14_right := by decide +kernel

private theorem box11394_4_gram15_run : box11394_4_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_4_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_4_gram14_left

private def box11394_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram14_left 0 0 5 11 (-78086865644043) false).map Grid.toRows)
private def box11394_4_gram15_left : Option (Grid 12) := box11394_4_gram15_leftRows.map Grid.ofRows
private theorem box11394_4_gram15_left_eq : splitChild? row11394Orientation.signs box11394_4_gram14_left 0 0 5 11 (-78086865644043) false = box11394_4_gram15_left := by decide +kernel

private def box11394_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram14_left 0 0 5 11 (-78086865644043) true).map Grid.toRows)
private def box11394_4_gram15_right : Option (Grid 12) := box11394_4_gram15_rightRows.map Grid.ofRows
private theorem box11394_4_gram15_right_eq : splitChild? row11394Orientation.signs box11394_4_gram14_left 0 0 5 11 (-78086865644043) true = box11394_4_gram15_right := by decide +kernel

private def box11394_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5))).map Grid.toRows)
private def box11394_4_gram16_run0 : Option (Grid 12) := box11394_4_gram16_run0Rows.map Grid.ofRows
private theorem box11394_4_gram16_run0_eq : (box11394_4_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5)) = box11394_4_gram16_run0 := by decide +kernel

private theorem box11394_4_gram16_run : box11394_4_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5) = box11394_4_gram16_run0 :=
  box11394_4_gram16_run0_eq

private def box11394_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram16_run0 0 0 5 10 (37937679835197) false).map Grid.toRows)
private def box11394_4_gram16_left : Option (Grid 12) := box11394_4_gram16_leftRows.map Grid.ofRows
private theorem box11394_4_gram16_left_eq : splitChild? row11394Orientation.signs box11394_4_gram16_run0 0 0 5 10 (37937679835197) false = box11394_4_gram16_left := by decide +kernel

private def box11394_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram16_run0 0 0 5 10 (37937679835197) true).map Grid.toRows)
private def box11394_4_gram16_right : Option (Grid 12) := box11394_4_gram16_rightRows.map Grid.ofRows
private theorem box11394_4_gram16_right_eq : splitChild? row11394Orientation.signs box11394_4_gram16_run0 0 0 5 10 (37937679835197) true = box11394_4_gram16_right := by decide +kernel

private def box11394_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram16_left.bind (run row11394Orientation.signs 15 0xb065659495849864645295ba65ba64baa4b964b9b4a942a7a7b586a5a485))).map Grid.toRows)
private def box11394_4_gram17_run0 : Option (Grid 12) := box11394_4_gram17_run0Rows.map Grid.ofRows
private theorem box11394_4_gram17_run0_eq : (box11394_4_gram16_left.bind (run row11394Orientation.signs 15 0xb065659495849864645295ba65ba64baa4b964b9b4a942a7a7b586a5a485)) = box11394_4_gram17_run0 := by decide +kernel

private theorem box11394_4_gram17_run : box11394_4_gram16_left.bind (run row11394Orientation.signs 15 0xb065659495849864645295ba65ba64baa4b964b9b4a942a7a7b586a5a485) = box11394_4_gram17_run0 :=
  box11394_4_gram17_run0_eq

def box11394_4_gram17 : Tree 12 := .close 15 0xb065659495849864645295ba65ba64baa4b964b9b4a942a7a7b586a5a485
private theorem box11394_4_gram17_checked : box11394_4_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram17_run (by decide +kernel)

private def box11394_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram16_right.bind (run row11394Orientation.signs 21 0x74966475769497647692645292ba42a797b574b576a592a5b4956475a265925495ba65ba42a7a7b574a5))).map Grid.toRows)
private def box11394_4_gram18_run0 : Option (Grid 12) := box11394_4_gram18_run0Rows.map Grid.ofRows
private theorem box11394_4_gram18_run0_eq : (box11394_4_gram16_right.bind (run row11394Orientation.signs 21 0x74966475769497647692645292ba42a797b574b576a592a5b4956475a265925495ba65ba42a7a7b574a5)) = box11394_4_gram18_run0 := by decide +kernel

private theorem box11394_4_gram18_run : box11394_4_gram16_right.bind (run row11394Orientation.signs 21 0x74966475769497647692645292ba42a797b574b576a592a5b4956475a265925495ba65ba42a7a7b574a5) = box11394_4_gram18_run0 :=
  box11394_4_gram18_run0_eq

def box11394_4_gram18 : Tree 12 := .close 21 0x74966475769497647692645292ba42a797b574b576a592a5b4956475a265925495ba65ba42a7a7b574a5
private theorem box11394_4_gram18_checked : box11394_4_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram18_run (by decide +kernel)

def box11394_4_gram16 : Tree 12 := .split 2 0x65ba74b5 5 10 (37937679835197) box11394_4_gram17 box11394_4_gram18
private theorem box11394_4_gram16_checked : box11394_4_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram16_run box11394_4_gram16_left_eq box11394_4_gram16_right_eq box11394_4_gram17_checked box11394_4_gram18_checked

private def box11394_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram15_right.bind (run row11394Orientation.signs 6 0x98546072708195ba65ba87b5))).map Grid.toRows)
private def box11394_4_gram19_run0 : Option (Grid 12) := box11394_4_gram19_run0Rows.map Grid.ofRows
private theorem box11394_4_gram19_run0_eq : (box11394_4_gram15_right.bind (run row11394Orientation.signs 6 0x98546072708195ba65ba87b5)) = box11394_4_gram19_run0 := by decide +kernel

private theorem box11394_4_gram19_run : box11394_4_gram15_right.bind (run row11394Orientation.signs 6 0x98546072708195ba65ba87b5) = box11394_4_gram19_run0 :=
  box11394_4_gram19_run0_eq

private def box11394_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram19_run0 0 0 5 10 (37937679835197) false).map Grid.toRows)
private def box11394_4_gram19_left : Option (Grid 12) := box11394_4_gram19_leftRows.map Grid.ofRows
private theorem box11394_4_gram19_left_eq : splitChild? row11394Orientation.signs box11394_4_gram19_run0 0 0 5 10 (37937679835197) false = box11394_4_gram19_left := by decide +kernel

private def box11394_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram19_run0 0 0 5 10 (37937679835197) true).map Grid.toRows)
private def box11394_4_gram19_right : Option (Grid 12) := box11394_4_gram19_rightRows.map Grid.ofRows
private theorem box11394_4_gram19_right_eq : splitChild? row11394Orientation.signs box11394_4_gram19_run0 0 0 5 10 (37937679835197) true = box11394_4_gram19_right := by decide +kernel

private def box11394_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram19_left.bind (run row11394Orientation.signs 14 0x9864645298ba65ba64baa4b964b942b8b49898a6b276b8a586a576a5))).map Grid.toRows)
private def box11394_4_gram20_run0 : Option (Grid 12) := box11394_4_gram20_run0Rows.map Grid.ofRows
private theorem box11394_4_gram20_run0_eq : (box11394_4_gram19_left.bind (run row11394Orientation.signs 14 0x9864645298ba65ba64baa4b964b942b8b49898a6b276b8a586a576a5)) = box11394_4_gram20_run0 := by decide +kernel

private theorem box11394_4_gram20_run : box11394_4_gram19_left.bind (run row11394Orientation.signs 14 0x9864645298ba65ba64baa4b964b942b8b49898a6b276b8a586a576a5) = box11394_4_gram20_run0 :=
  box11394_4_gram20_run0_eq

def box11394_4_gram20 : Tree 12 := .close 14 0x9864645298ba65ba64baa4b964b942b8b49898a6b276b8a586a576a5
private theorem box11394_4_gram20_checked : box11394_4_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram20_run (by decide +kernel)

private def box11394_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram19_right.bind (run row11394Orientation.signs 28 0x9085986495649054506264524031432064baa4b9609842a798a674b564b586a572a5b4959085a2659054506295ba65baa4b9b49898a686a5))).map Grid.toRows)
private def box11394_4_gram21_run0 : Option (Grid 12) := box11394_4_gram21_run0Rows.map Grid.ofRows
private theorem box11394_4_gram21_run0_eq : (box11394_4_gram19_right.bind (run row11394Orientation.signs 28 0x9085986495649054506264524031432064baa4b9609842a798a674b564b586a572a5b4959085a2659054506295ba65baa4b9b49898a686a5)) = box11394_4_gram21_run0 := by decide +kernel

private theorem box11394_4_gram21_run : box11394_4_gram19_right.bind (run row11394Orientation.signs 28 0x9085986495649054506264524031432064baa4b9609842a798a674b564b586a572a5b4959085a2659054506295ba65baa4b9b49898a686a5) = box11394_4_gram21_run0 :=
  box11394_4_gram21_run0_eq

def box11394_4_gram21 : Tree 12 := .close 28 0x9085986495649054506264524031432064baa4b9609842a798a674b564b586a572a5b4959085a2659054506295ba65baa4b9b49898a686a5
private theorem box11394_4_gram21_checked : box11394_4_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram21_run (by decide +kernel)

def box11394_4_gram19 : Tree 12 := .split 6 0x98546072708195ba65ba87b5 5 10 (37937679835197) box11394_4_gram20 box11394_4_gram21
private theorem box11394_4_gram19_checked : box11394_4_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram19_run box11394_4_gram19_left_eq box11394_4_gram19_right_eq box11394_4_gram20_checked box11394_4_gram21_checked

def box11394_4_gram15 : Tree 12 := .split 0 0x0 5 11 (-78086865644043) box11394_4_gram16 box11394_4_gram19
private theorem box11394_4_gram15_checked : box11394_4_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram15_run box11394_4_gram15_left_eq box11394_4_gram15_right_eq box11394_4_gram16_checked box11394_4_gram19_checked

private theorem box11394_4_gram22_run : box11394_4_gram14_right.bind (run row11394Orientation.signs 0 0x0) = box11394_4_gram14_right :=
  run_from_zero row11394Orientation.signs 0 box11394_4_gram14_right

private def box11394_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram14_right 0 0 5 11 (-78086865644043) false).map Grid.toRows)
private def box11394_4_gram22_left : Option (Grid 12) := box11394_4_gram22_leftRows.map Grid.ofRows
private theorem box11394_4_gram22_left_eq : splitChild? row11394Orientation.signs box11394_4_gram14_right 0 0 5 11 (-78086865644043) false = box11394_4_gram22_left := by decide +kernel

private def box11394_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram14_right 0 0 5 11 (-78086865644043) true).map Grid.toRows)
private def box11394_4_gram22_right : Option (Grid 12) := box11394_4_gram22_rightRows.map Grid.ofRows
private theorem box11394_4_gram22_right_eq : splitChild? row11394Orientation.signs box11394_4_gram14_right 0 0 5 11 (-78086865644043) true = box11394_4_gram22_right := by decide +kernel

private def box11394_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram22_left.bind (run row11394Orientation.signs 8 0xb4a9a47574b5b4a9a47595ba42a774b5))).map Grid.toRows)
private def box11394_4_gram23_run0 : Option (Grid 12) := box11394_4_gram23_run0Rows.map Grid.ofRows
private theorem box11394_4_gram23_run0_eq : (box11394_4_gram22_left.bind (run row11394Orientation.signs 8 0xb4a9a47574b5b4a9a47595ba42a774b5)) = box11394_4_gram23_run0 := by decide +kernel

private theorem box11394_4_gram23_run : box11394_4_gram22_left.bind (run row11394Orientation.signs 8 0xb4a9a47574b5b4a9a47595ba42a774b5) = box11394_4_gram23_run0 :=
  box11394_4_gram23_run0_eq

private def box11394_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram23_run0 0 0 5 10 (78003159649771) false).map Grid.toRows)
private def box11394_4_gram23_left : Option (Grid 12) := box11394_4_gram23_leftRows.map Grid.ofRows
private theorem box11394_4_gram23_left_eq : splitChild? row11394Orientation.signs box11394_4_gram23_run0 0 0 5 10 (78003159649771) false = box11394_4_gram23_left := by decide +kernel

private def box11394_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram23_run0 0 0 5 10 (78003159649771) true).map Grid.toRows)
private def box11394_4_gram23_right : Option (Grid 12) := box11394_4_gram23_rightRows.map Grid.ofRows
private theorem box11394_4_gram23_right_eq : splitChild? row11394Orientation.signs box11394_4_gram23_run0 0 0 5 10 (78003159649771) true = box11394_4_gram23_right := by decide +kernel

private def box11394_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram23_left.bind (run row11394Orientation.signs 32 0xb496b4756475746576946594b4a964b8649797b664757694645242a7a296925442a7a2b692b697b586a576a5b285a475647595ba65baa7b574b5b8a574a582a5))).map Grid.toRows)
private def box11394_4_gram24_run0 : Option (Grid 12) := box11394_4_gram24_run0Rows.map Grid.ofRows
private theorem box11394_4_gram24_run0_eq : (box11394_4_gram23_left.bind (run row11394Orientation.signs 32 0xb496b4756475746576946594b4a964b8649797b664757694645242a7a296925442a7a2b692b697b586a576a5b285a475647595ba65baa7b574b5b8a574a582a5)) = box11394_4_gram24_run0 := by decide +kernel

private theorem box11394_4_gram24_run : box11394_4_gram23_left.bind (run row11394Orientation.signs 32 0xb496b4756475746576946594b4a964b8649797b664757694645242a7a296925442a7a2b692b697b586a576a5b285a475647595ba65baa7b574b5b8a574a582a5) = box11394_4_gram24_run0 :=
  box11394_4_gram24_run0_eq

def box11394_4_gram24 : Tree 12 := .close 32 0xb496b4756475746576946594b4a964b8649797b664757694645242a7a296925442a7a2b692b697b586a576a5b285a475647595ba65baa7b574b5b8a574a582a5
private theorem box11394_4_gram24_checked : box11394_4_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram24_run (by decide +kernel)

private def box11394_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram23_right.bind (run row11394Orientation.signs 32 0x6195916551b46594b19461949564b482b182b172617264529152615282712130321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b5b8a587a5b4a582a5b1a5a4759254b154))).map Grid.toRows)
private def box11394_4_gram25_run0 : Option (Grid 12) := box11394_4_gram25_run0Rows.map Grid.ofRows
private theorem box11394_4_gram25_run0_eq : (box11394_4_gram23_right.bind (run row11394Orientation.signs 32 0x6195916551b46594b19461949564b482b182b172617264529152615282712130321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b5b8a587a5b4a582a5b1a5a4759254b154)) = box11394_4_gram25_run0 := by decide +kernel

private def box11394_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram25_run0.bind (run row11394Orientation.signs 7 0x6195916551b46594b19461949564))).map Grid.toRows)
private def box11394_4_gram25_run32 : Option (Grid 12) := box11394_4_gram25_run32Rows.map Grid.ofRows
private theorem box11394_4_gram25_run32_eq : (box11394_4_gram25_run0.bind (run row11394Orientation.signs 7 0x6195916551b46594b19461949564)) = box11394_4_gram25_run32 := by decide +kernel

private theorem box11394_4_gram25_run : box11394_4_gram23_right.bind (run row11394Orientation.signs 39 0x6195916551b46594b19461949564b482b182b172617264529152615282712130321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b5b8a587a5b4a582a5b1a5a4759254b154) = box11394_4_gram25_run32 :=
  run_from_eq row11394Orientation.signs 32 7 0x6195916551b46594b19461949564b482b182b172617264529152615282712130321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b5b8a587a5b4a582a5b1a5a4759254b154 box11394_4_gram25_run0_eq (box11394_4_gram25_run32_eq)

def box11394_4_gram25 : Tree 12 := .close 39 0x6195916551b46594b19461949564b482b182b172617264529152615282712130321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b5b8a587a5b4a582a5b1a5a4759254b154
private theorem box11394_4_gram25_checked : box11394_4_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram25_run (by decide +kernel)

def box11394_4_gram23 : Tree 12 := .split 8 0xb4a9a47574b5b4a9a47595ba42a774b5 5 10 (78003159649771) box11394_4_gram24 box11394_4_gram25
private theorem box11394_4_gram23_checked : box11394_4_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram23_run box11394_4_gram23_left_eq box11394_4_gram23_right_eq box11394_4_gram24_checked box11394_4_gram25_checked

private def box11394_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram22_right.bind (run row11394Orientation.signs 6 0xa2b6b27676b565ba74b582b5))).map Grid.toRows)
private def box11394_4_gram26_run0 : Option (Grid 12) := box11394_4_gram26_run0Rows.map Grid.ofRows
private theorem box11394_4_gram26_run0_eq : (box11394_4_gram22_right.bind (run row11394Orientation.signs 6 0xa2b6b27676b565ba74b582b5)) = box11394_4_gram26_run0 := by decide +kernel

private theorem box11394_4_gram26_run : box11394_4_gram22_right.bind (run row11394Orientation.signs 6 0xa2b6b27676b565ba74b582b5) = box11394_4_gram26_run0 :=
  box11394_4_gram26_run0_eq

private def box11394_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram26_run0 0 0 5 10 (78003159649771) false).map Grid.toRows)
private def box11394_4_gram26_left : Option (Grid 12) := box11394_4_gram26_leftRows.map Grid.ofRows
private theorem box11394_4_gram26_left_eq : splitChild? row11394Orientation.signs box11394_4_gram26_run0 0 0 5 10 (78003159649771) false = box11394_4_gram26_left := by decide +kernel

private def box11394_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram26_run0 0 0 5 10 (78003159649771) true).map Grid.toRows)
private def box11394_4_gram26_right : Option (Grid 12) := box11394_4_gram26_rightRows.map Grid.ofRows
private theorem box11394_4_gram26_right_eq : splitChild? row11394Orientation.signs box11394_4_gram26_run0 0 0 5 10 (78003159649771) true = box11394_4_gram26_right := by decide +kernel

private def box11394_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram26_left.bind (run row11394Orientation.signs 16 0x965292baa2b9b2a992b8b296a2969285925442b898b582a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_4_gram27_run0 : Option (Grid 12) := box11394_4_gram27_run0Rows.map Grid.ofRows
private theorem box11394_4_gram27_run0_eq : (box11394_4_gram26_left.bind (run row11394Orientation.signs 16 0x965292baa2b9b2a992b8b296a2969285925442b898b582a5b495a26595ba65ba)) = box11394_4_gram27_run0 := by decide +kernel

private theorem box11394_4_gram27_run : box11394_4_gram26_left.bind (run row11394Orientation.signs 16 0x965292baa2b9b2a992b8b296a2969285925442b898b582a5b495a26595ba65ba) = box11394_4_gram27_run0 :=
  box11394_4_gram27_run0_eq

def box11394_4_gram27 : Tree 12 := .close 16 0x965292baa2b9b2a992b8b296a2969285925442b898b582a5b495a26595ba65ba
private theorem box11394_4_gram27_checked : box11394_4_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram27_run (by decide +kernel)

private def box11394_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram26_right.bind (run row11394Orientation.signs 21 0x72a9a29692869285986292b6b28682a5925442b8a2b6b28698b597b586a595ba65bab4a9b8a582a5a475))).map Grid.toRows)
private def box11394_4_gram28_run0 : Option (Grid 12) := box11394_4_gram28_run0Rows.map Grid.ofRows
private theorem box11394_4_gram28_run0_eq : (box11394_4_gram26_right.bind (run row11394Orientation.signs 21 0x72a9a29692869285986292b6b28682a5925442b8a2b6b28698b597b586a595ba65bab4a9b8a582a5a475)) = box11394_4_gram28_run0 := by decide +kernel

private theorem box11394_4_gram28_run : box11394_4_gram26_right.bind (run row11394Orientation.signs 21 0x72a9a29692869285986292b6b28682a5925442b8a2b6b28698b597b586a595ba65bab4a9b8a582a5a475) = box11394_4_gram28_run0 :=
  box11394_4_gram28_run0_eq

def box11394_4_gram28 : Tree 12 := .close 21 0x72a9a29692869285986292b6b28682a5925442b8a2b6b28698b597b586a595ba65bab4a9b8a582a5a475
private theorem box11394_4_gram28_checked : box11394_4_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram28_run (by decide +kernel)

def box11394_4_gram26 : Tree 12 := .split 6 0xa2b6b27676b565ba74b582b5 5 10 (78003159649771) box11394_4_gram27 box11394_4_gram28
private theorem box11394_4_gram26_checked : box11394_4_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram26_run box11394_4_gram26_left_eq box11394_4_gram26_right_eq box11394_4_gram27_checked box11394_4_gram28_checked

def box11394_4_gram22 : Tree 12 := .split 0 0x0 5 11 (-78086865644043) box11394_4_gram23 box11394_4_gram26
private theorem box11394_4_gram22_checked : box11394_4_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram22_run box11394_4_gram22_left_eq box11394_4_gram22_right_eq box11394_4_gram23_checked box11394_4_gram26_checked

def box11394_4_gram14 : Tree 12 := .split 0 0x0 5 10 (57970419742484) box11394_4_gram15 box11394_4_gram22
private theorem box11394_4_gram14_checked : box11394_4_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram14_run box11394_4_gram14_left_eq box11394_4_gram14_right_eq box11394_4_gram15_checked box11394_4_gram22_checked

private def box11394_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram13_right.bind (run row11394Orientation.signs 2 0x74b595b4))).map Grid.toRows)
private def box11394_4_gram29_run0 : Option (Grid 12) := box11394_4_gram29_run0Rows.map Grid.ofRows
private theorem box11394_4_gram29_run0_eq : (box11394_4_gram13_right.bind (run row11394Orientation.signs 2 0x74b595b4)) = box11394_4_gram29_run0 := by decide +kernel

private theorem box11394_4_gram29_run : box11394_4_gram13_right.bind (run row11394Orientation.signs 2 0x74b595b4) = box11394_4_gram29_run0 :=
  box11394_4_gram29_run0_eq

private def box11394_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram29_run0 0 0 5 10 (57970419742484) false).map Grid.toRows)
private def box11394_4_gram29_left : Option (Grid 12) := box11394_4_gram29_leftRows.map Grid.ofRows
private theorem box11394_4_gram29_left_eq : splitChild? row11394Orientation.signs box11394_4_gram29_run0 0 0 5 10 (57970419742484) false = box11394_4_gram29_left := by decide +kernel

private def box11394_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram29_run0 0 0 5 10 (57970419742484) true).map Grid.toRows)
private def box11394_4_gram29_right : Option (Grid 12) := box11394_4_gram29_rightRows.map Grid.ofRows
private theorem box11394_4_gram29_right_eq : splitChild? row11394Orientation.signs box11394_4_gram29_run0 0 0 5 10 (57970419742484) true = box11394_4_gram29_right := by decide +kernel

private def box11394_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram29_left.bind (run row11394Orientation.signs 32 0x64323241213063204320321064ba42bab4a9a4986398609821a7a4b698a6b2a6b4968496a29692769085869493849864925490545062645292bab4a9649842a7a2b698a692a6b276a4b586a5b2a565a264baa4b964b9b4a9a276a4b595b476b9a4b9b49898a698b597b586a576a565a2607295ba65ba))).map Grid.toRows)
private def box11394_4_gram30_run0 : Option (Grid 12) := box11394_4_gram30_run0Rows.map Grid.ofRows
private theorem box11394_4_gram30_run0_eq : (box11394_4_gram29_left.bind (run row11394Orientation.signs 32 0x64323241213063204320321064ba42bab4a9a4986398609821a7a4b698a6b2a6b4968496a29692769085869493849864925490545062645292bab4a9649842a7a2b698a692a6b276a4b586a5b2a565a264baa4b964b9b4a9a276a4b595b476b9a4b9b49898a698b597b586a576a565a2607295ba65ba)) = box11394_4_gram30_run0 := by decide +kernel

private def box11394_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram30_run0.bind (run row11394Orientation.signs 27 0x64323241213063204320321064ba42bab4a9a4986398609821a7a4b698a6b2a6b4968496a29692769085869493849864925490545062))).map Grid.toRows)
private def box11394_4_gram30_run32 : Option (Grid 12) := box11394_4_gram30_run32Rows.map Grid.ofRows
private theorem box11394_4_gram30_run32_eq : (box11394_4_gram30_run0.bind (run row11394Orientation.signs 27 0x64323241213063204320321064ba42bab4a9a4986398609821a7a4b698a6b2a6b4968496a29692769085869493849864925490545062)) = box11394_4_gram30_run32 := by decide +kernel

private theorem box11394_4_gram30_run : box11394_4_gram29_left.bind (run row11394Orientation.signs 59 0x64323241213063204320321064ba42bab4a9a4986398609821a7a4b698a6b2a6b4968496a29692769085869493849864925490545062645292bab4a9649842a7a2b698a692a6b276a4b586a5b2a565a264baa4b964b9b4a9a276a4b595b476b9a4b9b49898a698b597b586a576a565a2607295ba65ba) = box11394_4_gram30_run32 :=
  run_from_eq row11394Orientation.signs 32 27 0x64323241213063204320321064ba42bab4a9a4986398609821a7a4b698a6b2a6b4968496a29692769085869493849864925490545062645292bab4a9649842a7a2b698a692a6b276a4b586a5b2a565a264baa4b964b9b4a9a276a4b595b476b9a4b9b49898a698b597b586a576a565a2607295ba65ba box11394_4_gram30_run0_eq (box11394_4_gram30_run32_eq)

def box11394_4_gram30 : Tree 12 := .close 59 0x64323241213063204320321064ba42bab4a9a4986398609821a7a4b698a6b2a6b4968496a29692769085869493849864925490545062645292bab4a9649842a7a2b698a692a6b276a4b586a5b2a565a264baa4b964b9b4a9a276a4b595b476b9a4b9b49898a698b597b586a576a565a2607295ba65ba
private theorem box11394_4_gram30_checked : box11394_4_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram30_run (by decide +kernel)

private def box11394_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram29_right.bind (run row11394Orientation.signs 7 0x51a7b27676b997b5765295ba65ba))).map Grid.toRows)
private def box11394_4_gram31_run0 : Option (Grid 12) := box11394_4_gram31_run0Rows.map Grid.ofRows
private theorem box11394_4_gram31_run0_eq : (box11394_4_gram29_right.bind (run row11394Orientation.signs 7 0x51a7b27676b997b5765295ba65ba)) = box11394_4_gram31_run0 := by decide +kernel

private theorem box11394_4_gram31_run : box11394_4_gram29_right.bind (run row11394Orientation.signs 7 0x51a7b27676b997b5765295ba65ba) = box11394_4_gram31_run0 :=
  box11394_4_gram31_run0_eq

private def box11394_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram31_run0 0 0 5 11 (-37965581833288) false).map Grid.toRows)
private def box11394_4_gram31_left : Option (Grid 12) := box11394_4_gram31_leftRows.map Grid.ofRows
private theorem box11394_4_gram31_left_eq : splitChild? row11394Orientation.signs box11394_4_gram31_run0 0 0 5 11 (-37965581833288) false = box11394_4_gram31_left := by decide +kernel

private def box11394_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram31_run0 0 0 5 11 (-37965581833288) true).map Grid.toRows)
private def box11394_4_gram31_right : Option (Grid 12) := box11394_4_gram31_rightRows.map Grid.ofRows
private theorem box11394_4_gram31_right_eq : splitChild? row11394Orientation.signs box11394_4_gram31_run0 0 0 5 11 (-37965581833288) true = box11394_4_gram31_right := by decide +kernel

private def box11394_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram31_left.bind (run row11394Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box11394_4_gram32_run0 : Option (Grid 12) := box11394_4_gram32_run0Rows.map Grid.ofRows
private theorem box11394_4_gram32_run0_eq : (box11394_4_gram31_left.bind (run row11394Orientation.signs 1 0xa2b6)) = box11394_4_gram32_run0 := by decide +kernel

private theorem box11394_4_gram32_run : box11394_4_gram31_left.bind (run row11394Orientation.signs 1 0xa2b6) = box11394_4_gram32_run0 :=
  box11394_4_gram32_run0_eq

private def box11394_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram32_run0 0 0 5 10 (78003159649771) false).map Grid.toRows)
private def box11394_4_gram32_left : Option (Grid 12) := box11394_4_gram32_leftRows.map Grid.ofRows
private theorem box11394_4_gram32_left_eq : splitChild? row11394Orientation.signs box11394_4_gram32_run0 0 0 5 10 (78003159649771) false = box11394_4_gram32_left := by decide +kernel

private def box11394_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram32_run0 0 0 5 10 (78003159649771) true).map Grid.toRows)
private def box11394_4_gram32_right : Option (Grid 12) := box11394_4_gram32_rightRows.map Grid.ofRows
private theorem box11394_4_gram32_right_eq : splitChild? row11394Orientation.signs box11394_4_gram32_run0 0 0 5 10 (78003159649771) true = box11394_4_gram32_right := by decide +kernel

private def box11394_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram32_left.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba76b9a4b942b897b584b574b564b5b4959285a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_4_gram33_run0 : Option (Grid 12) := box11394_4_gram33_run0Rows.map Grid.ofRows
private theorem box11394_4_gram33_run0_eq : (box11394_4_gram32_left.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba76b9a4b942b897b584b574b564b5b4959285a265925495ba65ba42b8b8a582a5)) = box11394_4_gram33_run0 := by decide +kernel

private theorem box11394_4_gram33_run : box11394_4_gram32_left.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba76b9a4b942b897b584b574b564b5b4959285a265925495ba65ba42b8b8a582a5) = box11394_4_gram33_run0 :=
  box11394_4_gram33_run0_eq

def box11394_4_gram33 : Tree 12 := .close 23 0x7065769497647692645264ba92ba76b9a4b942b897b584b574b564b5b4959285a265925495ba65ba42b8b8a582a5
private theorem box11394_4_gram33_checked : box11394_4_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram33_run (by decide +kernel)

private def box11394_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram32_right.bind (run row11394Orientation.signs 19 0x706576926592976292ba76b992b8b29698b597b582a59285a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_4_gram34_run0 : Option (Grid 12) := box11394_4_gram34_run0Rows.map Grid.ofRows
private theorem box11394_4_gram34_run0_eq : (box11394_4_gram32_right.bind (run row11394Orientation.signs 19 0x706576926592976292ba76b992b8b29698b597b582a59285a265925495ba65ba42b8b8a582a5)) = box11394_4_gram34_run0 := by decide +kernel

private theorem box11394_4_gram34_run : box11394_4_gram32_right.bind (run row11394Orientation.signs 19 0x706576926592976292ba76b992b8b29698b597b582a59285a265925495ba65ba42b8b8a582a5) = box11394_4_gram34_run0 :=
  box11394_4_gram34_run0_eq

def box11394_4_gram34 : Tree 12 := .close 19 0x706576926592976292ba76b992b8b29698b597b582a59285a265925495ba65ba42b8b8a582a5
private theorem box11394_4_gram34_checked : box11394_4_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram34_run (by decide +kernel)

def box11394_4_gram32 : Tree 12 := .split 1 0xa2b6 5 10 (78003159649771) box11394_4_gram33 box11394_4_gram34
private theorem box11394_4_gram32_checked : box11394_4_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram32_run box11394_4_gram32_left_eq box11394_4_gram32_right_eq box11394_4_gram33_checked box11394_4_gram34_checked

private def box11394_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram31_right.bind (run row11394Orientation.signs 32 0x6175769297626152728187212130321092ba76b921b851a7a2b6b2a697b592a582a5b1a59254a172817282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175))).map Grid.toRows)
private def box11394_4_gram35_run0 : Option (Grid 12) := box11394_4_gram35_run0Rows.map Grid.ofRows
private theorem box11394_4_gram35_run0_eq : (box11394_4_gram31_right.bind (run row11394Orientation.signs 32 0x6175769297626152728187212130321092ba76b921b851a7a2b6b2a697b592a582a5b1a59254a172817282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175)) = box11394_4_gram35_run0 := by decide +kernel

private def box11394_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram35_run0.bind (run row11394Orientation.signs 3 0x617576929762))).map Grid.toRows)
private def box11394_4_gram35_run32 : Option (Grid 12) := box11394_4_gram35_run32Rows.map Grid.ofRows
private theorem box11394_4_gram35_run32_eq : (box11394_4_gram35_run0.bind (run row11394Orientation.signs 3 0x617576929762)) = box11394_4_gram35_run32 := by decide +kernel

private theorem box11394_4_gram35_run : box11394_4_gram31_right.bind (run row11394Orientation.signs 35 0x6175769297626152728187212130321092ba76b921b851a7a2b6b2a697b592a582a5b1a59254a172817282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175) = box11394_4_gram35_run32 :=
  run_from_eq row11394Orientation.signs 32 3 0x6175769297626152728187212130321092ba76b921b851a7a2b6b2a697b592a582a5b1a59254a172817282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175 box11394_4_gram35_run0_eq (box11394_4_gram35_run32_eq)

def box11394_4_gram35 : Tree 12 := .close 35 0x6175769297626152728187212130321092ba76b921b851a7a2b6b2a697b592a582a5b1a59254a172817282712130321095ba65ba42b821a7a2b6b27687b576b582b5b275b175
private theorem box11394_4_gram35_checked : box11394_4_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram35_run (by decide +kernel)

def box11394_4_gram31 : Tree 12 := .split 7 0x51a7b27676b997b5765295ba65ba 5 11 (-37965581833288) box11394_4_gram32 box11394_4_gram35
private theorem box11394_4_gram31_checked : box11394_4_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram31_run box11394_4_gram31_left_eq box11394_4_gram31_right_eq box11394_4_gram32_checked box11394_4_gram35_checked

def box11394_4_gram29 : Tree 12 := .split 2 0x74b595b4 5 10 (57970419742484) box11394_4_gram30 box11394_4_gram31
private theorem box11394_4_gram29_checked : box11394_4_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram29_run box11394_4_gram29_left_eq box11394_4_gram29_right_eq box11394_4_gram30_checked box11394_4_gram31_checked

def box11394_4_gram13 : Tree 12 := .split 0 0x0 5 11 (-58026223738665) box11394_4_gram14 box11394_4_gram29
private theorem box11394_4_gram13_checked : box11394_4_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram13_run box11394_4_gram13_left_eq box11394_4_gram13_right_eq box11394_4_gram14_checked box11394_4_gram29_checked

private def box11394_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram12_right.bind (run row11394Orientation.signs 5 0x875353a853a774a582a5))).map Grid.toRows)
private def box11394_4_gram36_run0 : Option (Grid 12) := box11394_4_gram36_run0Rows.map Grid.ofRows
private theorem box11394_4_gram36_run0_eq : (box11394_4_gram12_right.bind (run row11394Orientation.signs 5 0x875353a853a774a582a5)) = box11394_4_gram36_run0 := by decide +kernel

private theorem box11394_4_gram36_run : box11394_4_gram12_right.bind (run row11394Orientation.signs 5 0x875353a853a774a582a5) = box11394_4_gram36_run0 :=
  box11394_4_gram36_run0_eq

private def box11394_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram36_run0 0 0 5 11 (-58026223738665) false).map Grid.toRows)
private def box11394_4_gram36_left : Option (Grid 12) := box11394_4_gram36_leftRows.map Grid.ofRows
private theorem box11394_4_gram36_left_eq : splitChild? row11394Orientation.signs box11394_4_gram36_run0 0 0 5 11 (-58026223738665) false = box11394_4_gram36_left := by decide +kernel

private def box11394_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram36_run0 0 0 5 11 (-58026223738665) true).map Grid.toRows)
private def box11394_4_gram36_right : Option (Grid 12) := box11394_4_gram36_rightRows.map Grid.ofRows
private theorem box11394_4_gram36_right_eq : splitChild? row11394Orientation.signs box11394_4_gram36_run0 0 0 5 11 (-58026223738665) true = box11394_4_gram36_right := by decide +kernel

private def box11394_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram36_left.bind (run row11394Orientation.signs 32 0x4031402121304320321021b8b2a642b582a5a5b4b1948143b172b452403121304320b4a942a7a2b6b2a674b5b1a491a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_4_gram37_run0 : Option (Grid 12) := box11394_4_gram37_run0Rows.map Grid.ofRows
private theorem box11394_4_gram37_run0_eq : (box11394_4_gram36_left.bind (run row11394Orientation.signs 32 0x4031402121304320321021b8b2a642b582a5a5b4b1948143b172b452403121304320b4a942a7a2b6b2a674b5b1a491a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5)) = box11394_4_gram37_run0 := by decide +kernel

private def box11394_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram37_run0.bind (run row11394Orientation.signs 5 0x40314021213043203210))).map Grid.toRows)
private def box11394_4_gram37_run32 : Option (Grid 12) := box11394_4_gram37_run32Rows.map Grid.ofRows
private theorem box11394_4_gram37_run32_eq : (box11394_4_gram37_run0.bind (run row11394Orientation.signs 5 0x40314021213043203210)) = box11394_4_gram37_run32 := by decide +kernel

private theorem box11394_4_gram37_run : box11394_4_gram36_left.bind (run row11394Orientation.signs 37 0x4031402121304320321021b8b2a642b582a5a5b4b1948143b172b452403121304320b4a942a7a2b6b2a674b5b1a491a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5) = box11394_4_gram37_run32 :=
  run_from_eq row11394Orientation.signs 32 5 0x4031402121304320321021b8b2a642b582a5a5b4b1948143b172b452403121304320b4a942a7a2b6b2a674b5b1a491a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5 box11394_4_gram37_run0_eq (box11394_4_gram37_run32_eq)

def box11394_4_gram37 : Tree 12 := .close 37 0x4031402121304320321021b8b2a642b582a5a5b4b1948143b172b452403121304320b4a942a7a2b6b2a674b5b1a491a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5
private theorem box11394_4_gram37_checked : box11394_4_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram37_run (by decide +kernel)

private theorem box11394_4_gram38_run : box11394_4_gram36_right.bind (run row11394Orientation.signs 0 0x0) = box11394_4_gram36_right :=
  run_from_zero row11394Orientation.signs 0 box11394_4_gram36_right

private def box11394_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram36_right 0 0 5 10 (138081941271887) false).map Grid.toRows)
private def box11394_4_gram38_left : Option (Grid 12) := box11394_4_gram38_leftRows.map Grid.ofRows
private theorem box11394_4_gram38_left_eq : splitChild? row11394Orientation.signs box11394_4_gram36_right 0 0 5 10 (138081941271887) false = box11394_4_gram38_left := by decide +kernel

private def box11394_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram36_right 0 0 5 10 (138081941271887) true).map Grid.toRows)
private def box11394_4_gram38_right : Option (Grid 12) := box11394_4_gram38_rightRows.map Grid.ofRows
private theorem box11394_4_gram38_right_eq : splitChild? row11394Orientation.signs box11394_4_gram36_right 0 0 5 10 (138081941271887) true = box11394_4_gram38_right := by decide +kernel

private def box11394_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram38_left.bind (run row11394Orientation.signs 9 0x213040313270708181434381817265ba82a5))).map Grid.toRows)
private def box11394_4_gram39_run0 : Option (Grid 12) := box11394_4_gram39_run0Rows.map Grid.ofRows
private theorem box11394_4_gram39_run0_eq : (box11394_4_gram38_left.bind (run row11394Orientation.signs 9 0x213040313270708181434381817265ba82a5)) = box11394_4_gram39_run0 := by decide +kernel

private theorem box11394_4_gram39_run : box11394_4_gram38_left.bind (run row11394Orientation.signs 9 0x213040313270708181434381817265ba82a5) = box11394_4_gram39_run0 :=
  box11394_4_gram39_run0_eq

private def box11394_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram39_run0 0 0 5 11 (-37965581833288) false).map Grid.toRows)
private def box11394_4_gram39_left : Option (Grid 12) := box11394_4_gram39_leftRows.map Grid.ofRows
private theorem box11394_4_gram39_left_eq : splitChild? row11394Orientation.signs box11394_4_gram39_run0 0 0 5 11 (-37965581833288) false = box11394_4_gram39_left := by decide +kernel

private def box11394_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_4_gram39_run0 0 0 5 11 (-37965581833288) true).map Grid.toRows)
private def box11394_4_gram39_right : Option (Grid 12) := box11394_4_gram39_rightRows.map Grid.ofRows
private theorem box11394_4_gram39_right_eq : splitChild? row11394Orientation.signs box11394_4_gram39_run0 0 0 5 11 (-37965581833288) true = box11394_4_gram39_right := by decide +kernel

private def box11394_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram39_left.bind (run row11394Orientation.signs 32 0xa2b6b2a6b285a285827187212130321021b8a2b6b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a2858271b4a9a2b6b27687b576b5a4b5))).map Grid.toRows)
private def box11394_4_gram40_run0 : Option (Grid 12) := box11394_4_gram40_run0Rows.map Grid.ofRows
private theorem box11394_4_gram40_run0_eq : (box11394_4_gram39_left.bind (run row11394Orientation.signs 32 0xa2b6b2a6b285a285827187212130321021b8a2b6b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a2858271b4a9a2b6b27687b576b5a4b5)) = box11394_4_gram40_run0 := by decide +kernel

private def box11394_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram40_run0.bind (run row11394Orientation.signs 4 0xa2b6b2a6b285a285))).map Grid.toRows)
private def box11394_4_gram40_run32 : Option (Grid 12) := box11394_4_gram40_run32Rows.map Grid.ofRows
private theorem box11394_4_gram40_run32_eq : (box11394_4_gram40_run0.bind (run row11394Orientation.signs 4 0xa2b6b2a6b285a285)) = box11394_4_gram40_run32 := by decide +kernel

private theorem box11394_4_gram40_run : box11394_4_gram39_left.bind (run row11394Orientation.signs 36 0xa2b6b2a6b285a285827187212130321021b8a2b6b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a2858271b4a9a2b6b27687b576b5a4b5) = box11394_4_gram40_run32 :=
  run_from_eq row11394Orientation.signs 32 4 0xa2b6b2a6b285a285827187212130321021b8a2b6b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a2858271b4a9a2b6b27687b576b5a4b5 box11394_4_gram40_run0_eq (box11394_4_gram40_run32_eq)

def box11394_4_gram40 : Tree 12 := .close 36 0xa2b6b2a6b285a285827187212130321021b8a2b6b2a682a5b1a5a285b1758143a1728172827121304320321042b851a72187a2b6b2a682a5a2858271b4a9a2b6b27687b576b5a4b5
private theorem box11394_4_gram40_checked : box11394_4_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box11394_4_gram40_run (by decide +kernel)

private def box11394_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram39_right.bind (run row11394Orientation.signs 10 0xb2a6a28582718721213032102187a2b687b5b275))).map Grid.toRows)
private def box11394_4_gram41_run0 : Option (Grid 12) := box11394_4_gram41_run0Rows.map Grid.ofRows
private theorem box11394_4_gram41_run0_eq : (box11394_4_gram39_right.bind (run row11394Orientation.signs 10 0xb2a6a28582718721213032102187a2b687b5b275)) = box11394_4_gram41_run0 := by decide +kernel

private theorem box11394_4_gram41_run : box11394_4_gram39_right.bind (run row11394Orientation.signs 10 0xb2a6a28582718721213032102187a2b687b5b275) = box11394_4_gram41_run0 :=
  box11394_4_gram41_run0_eq

def box11394_4_gram41 : Tree 12 := .close 10 0xb2a6a28582718721213032102187a2b687b5b275
private theorem box11394_4_gram41_checked : box11394_4_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram41_run (by decide +kernel)

def box11394_4_gram39 : Tree 12 := .split 9 0x213040313270708181434381817265ba82a5 5 11 (-37965581833288) box11394_4_gram40 box11394_4_gram41
private theorem box11394_4_gram39_checked : box11394_4_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box11394_4_gram39_run box11394_4_gram39_left_eq box11394_4_gram39_right_eq box11394_4_gram40_checked box11394_4_gram41_checked

private def box11394_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_4_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_4_gram42_run0 : Option (Grid 12) := box11394_4_gram42_run0Rows.map Grid.ofRows
private theorem box11394_4_gram42_run0_eq : (box11394_4_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_4_gram42_run0 := by decide +kernel

private theorem box11394_4_gram42_run : box11394_4_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_4_gram42_run0 :=
  box11394_4_gram42_run0_eq

def box11394_4_gram42 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_4_gram42_checked : box11394_4_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_4_gram42_run (by decide +kernel)

def box11394_4_gram38 : Tree 12 := .split 0 0x0 5 10 (138081941271887) box11394_4_gram39 box11394_4_gram42
private theorem box11394_4_gram38_checked : box11394_4_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram38_run box11394_4_gram38_left_eq box11394_4_gram38_right_eq box11394_4_gram39_checked box11394_4_gram42_checked

def box11394_4_gram36 : Tree 12 := .split 5 0x875353a853a774a582a5 5 11 (-58026223738665) box11394_4_gram37 box11394_4_gram38
private theorem box11394_4_gram36_checked : box11394_4_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram36_run box11394_4_gram36_left_eq box11394_4_gram36_right_eq box11394_4_gram37_checked box11394_4_gram38_checked

def box11394_4_gram12 : Tree 12 := .split 0 0x0 5 10 (98035899557059) box11394_4_gram13 box11394_4_gram36
private theorem box11394_4_gram12_checked : box11394_4_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_4_gram12_run box11394_4_gram12_left_eq box11394_4_gram12_right_eq box11394_4_gram13_checked box11394_4_gram36_checked

def box11394_4_gram0 : Tree 12 := .split 30 0xb580b4a9b084a4b9b4a9a4b9b4a9a4b9b4a9a4b9b4a9a5714031a4b9b4a951a78143a17243812130a4b9b4a9a2b6b276a384a1738143b07243813270 5 11 (-98147507549420) box11394_4_gram1 box11394_4_gram12
private theorem box11394_4_gram0_checked : box11394_4_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_4_start = true :=
  Tree.checkToFrom_split_eq box11394_4_gram0_run box11394_4_gram0_left_eq box11394_4_gram0_right_eq box11394_4_gram1_checked box11394_4_gram12_checked

def box11394_4 : CoherenceTree 12 := .box box11394_4_gram0

theorem box11394_4_checked : box11394_4.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11394_4_gram0)
    box11394_4_start_eq box11394_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
