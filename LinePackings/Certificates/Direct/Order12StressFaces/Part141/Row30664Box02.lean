module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30664_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30664_2_start : Option (Grid 12) := box30664_2_startRows.map Grid.ofRows
private theorem box30664_2_start_eq : (some (angleStart row30664Pattern row30664Cuts (205635062673177, 206004498580110))) = box30664_2_start := by decide +kernel

private def box30664_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_start.bind (run row30664Orientation.signs 32 0x91209210421021944092974271429042912092104210b386219486b3b86340929042409191209210421063a92194a653409253b8b5a8b9a653a6b386a8b586b3b863a6534091219091209210421063a953b8b5a853a6b386a8b5219486b3b863a65390424091219091209210421063a953b8b5a853a6b386a8b5219486b3b8639853a653409290424091219091209210a6b8a5b863b853b8b5a853a82194))).map Grid.toRows)
private def box30664_2_gram0_run0 : Option (Grid 12) := box30664_2_gram0_run0Rows.map Grid.ofRows
private theorem box30664_2_gram0_run0_eq : (box30664_2_start.bind (run row30664Orientation.signs 32 0x91209210421021944092974271429042912092104210b386219486b3b86340929042409191209210421063a92194a653409253b8b5a8b9a653a6b386a8b586b3b863a6534091219091209210421063a953b8b5a853a6b386a8b5219486b3b863a65390424091219091209210421063a953b8b5a853a6b386a8b5219486b3b8639853a653409290424091219091209210a6b8a5b863b853b8b5a853a82194)) = box30664_2_gram0_run0 := by decide +kernel

private def box30664_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram0_run0.bind (run row30664Orientation.signs 32 0x91209210421021944092974271429042912092104210b386219486b3b86340929042409191209210421063a92194a653409253b8b5a8b9a653a6b386a8b586b3b863a6534091219091209210421063a953b8b5a853a6b386a8b5219486b3))).map Grid.toRows)
private def box30664_2_gram0_run32 : Option (Grid 12) := box30664_2_gram0_run32Rows.map Grid.ofRows
private theorem box30664_2_gram0_run32_eq : (box30664_2_gram0_run0.bind (run row30664Orientation.signs 32 0x91209210421021944092974271429042912092104210b386219486b3b86340929042409191209210421063a92194a653409253b8b5a8b9a653a6b386a8b586b3b863a6534091219091209210421063a953b8b5a853a6b386a8b5219486b3)) = box30664_2_gram0_run32 := by decide +kernel

private def box30664_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram0_run32.bind (run row30664Orientation.signs 15 0x91209210421021944092974271429042912092104210b386219486b3b863))).map Grid.toRows)
private def box30664_2_gram0_run64 : Option (Grid 12) := box30664_2_gram0_run64Rows.map Grid.ofRows
private theorem box30664_2_gram0_run64_eq : (box30664_2_gram0_run32.bind (run row30664Orientation.signs 15 0x91209210421021944092974271429042912092104210b386219486b3b863)) = box30664_2_gram0_run64 := by decide +kernel

private theorem box30664_2_gram0_run : box30664_2_start.bind (run row30664Orientation.signs 79 0x91209210421021944092974271429042912092104210b386219486b3b86340929042409191209210421063a92194a653409253b8b5a8b9a653a6b386a8b586b3b863a6534091219091209210421063a953b8b5a853a6b386a8b5219486b3b863a65390424091219091209210421063a953b8b5a853a6b386a8b5219486b3b8639853a653409290424091219091209210a6b8a5b863b853b8b5a853a82194) = box30664_2_gram0_run64 :=
  run_from_eq row30664Orientation.signs 32 47 0x91209210421021944092974271429042912092104210b386219486b3b86340929042409191209210421063a92194a653409253b8b5a8b9a653a6b386a8b586b3b863a6534091219091209210421063a953b8b5a853a6b386a8b5219486b3b863a65390424091219091209210421063a953b8b5a853a6b386a8b5219486b3b8639853a653409290424091219091209210a6b8a5b863b853b8b5a853a82194 box30664_2_gram0_run0_eq (run_from_eq row30664Orientation.signs 32 15 0x91209210421021944092974271429042912092104210b386219486b3b86340929042409191209210421063a92194a653409253b8b5a8b9a653a6b386a8b586b3b863a6534091219091209210421063a953b8b5a853a6b386a8b5219486b3 box30664_2_gram0_run32_eq (box30664_2_gram0_run64_eq))

private def box30664_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_2_gram0_run64 0 0 6 7 (112494026408898) false).map Grid.toRows)
private def box30664_2_gram0_left : Option (Grid 12) := box30664_2_gram0_leftRows.map Grid.ofRows
private theorem box30664_2_gram0_left_eq : splitChild? row30664Orientation.signs box30664_2_gram0_run64 0 0 6 7 (112494026408898) false = box30664_2_gram0_left := by decide +kernel

private def box30664_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_2_gram0_run64 0 0 6 7 (112494026408898) true).map Grid.toRows)
private def box30664_2_gram0_right : Option (Grid 12) := box30664_2_gram0_rightRows.map Grid.ofRows
private theorem box30664_2_gram0_right_eq : splitChild? row30664Orientation.signs box30664_2_gram0_run64 0 0 6 7 (112494026408898) true = box30664_2_gram0_right := by decide +kernel

private def box30664_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram0_left.bind (run row30664Orientation.signs 9 0x50a3b163a0414310b1a5a193312032b6b276))).map Grid.toRows)
private def box30664_2_gram1_run0 : Option (Grid 12) := box30664_2_gram1_run0Rows.map Grid.ofRows
private theorem box30664_2_gram1_run0_eq : (box30664_2_gram0_left.bind (run row30664Orientation.signs 9 0x50a3b163a0414310b1a5a193312032b6b276)) = box30664_2_gram1_run0 := by decide +kernel

private theorem box30664_2_gram1_run : box30664_2_gram0_left.bind (run row30664Orientation.signs 9 0x50a3b163a0414310b1a5a193312032b6b276) = box30664_2_gram1_run0 :=
  box30664_2_gram1_run0_eq

private def box30664_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_2_gram1_run0 0 0 6 7 (65738790323292) false).map Grid.toRows)
private def box30664_2_gram1_left : Option (Grid 12) := box30664_2_gram1_leftRows.map Grid.ofRows
private theorem box30664_2_gram1_left_eq : splitChild? row30664Orientation.signs box30664_2_gram1_run0 0 0 6 7 (65738790323292) false = box30664_2_gram1_left := by decide +kernel

private def box30664_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_2_gram1_run0 0 0 6 7 (65738790323292) true).map Grid.toRows)
private def box30664_2_gram1_right : Option (Grid 12) := box30664_2_gram1_rightRows.map Grid.ofRows
private theorem box30664_2_gram1_right_eq : splitChild? row30664Orientation.signs box30664_2_gram1_run0 0 0 6 7 (65738790323292) true = box30664_2_gram1_right := by decide +kernel

private def box30664_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram1_left.bind (run row30664Orientation.signs 5 0x91747193973173869762))).map Grid.toRows)
private def box30664_2_gram2_run0 : Option (Grid 12) := box30664_2_gram2_run0Rows.map Grid.ofRows
private theorem box30664_2_gram2_run0_eq : (box30664_2_gram1_left.bind (run row30664Orientation.signs 5 0x91747193973173869762)) = box30664_2_gram2_run0 := by decide +kernel

private theorem box30664_2_gram2_run : box30664_2_gram1_left.bind (run row30664Orientation.signs 5 0x91747193973173869762) = box30664_2_gram2_run0 :=
  box30664_2_gram2_run0_eq

def box30664_2_gram2 : Tree 12 := .close 5 0x91747193973173869762
private theorem box30664_2_gram2_checked : box30664_2_gram2.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30664_2_gram2_run (by decide +kernel)

private def box30664_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram1_right.bind (run row30664Orientation.signs 2 0x32b6b276))).map Grid.toRows)
private def box30664_2_gram3_run0 : Option (Grid 12) := box30664_2_gram3_run0Rows.map Grid.ofRows
private theorem box30664_2_gram3_run0_eq : (box30664_2_gram1_right.bind (run row30664Orientation.signs 2 0x32b6b276)) = box30664_2_gram3_run0 := by decide +kernel

private theorem box30664_2_gram3_run : box30664_2_gram1_right.bind (run row30664Orientation.signs 2 0x32b6b276) = box30664_2_gram3_run0 :=
  box30664_2_gram3_run0_eq

private def box30664_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_2_gram3_run0 0 0 9 11 (-160513206587270) false).map Grid.toRows)
private def box30664_2_gram3_left : Option (Grid 12) := box30664_2_gram3_leftRows.map Grid.ofRows
private theorem box30664_2_gram3_left_eq : splitChild? row30664Orientation.signs box30664_2_gram3_run0 0 0 9 11 (-160513206587270) false = box30664_2_gram3_left := by decide +kernel

private def box30664_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_2_gram3_run0 0 0 9 11 (-160513206587270) true).map Grid.toRows)
private def box30664_2_gram3_right : Option (Grid 12) := box30664_2_gram3_rightRows.map Grid.ofRows
private theorem box30664_2_gram3_right_eq : splitChild? row30664Orientation.signs box30664_2_gram3_run0 0 0 9 11 (-160513206587270) true = box30664_2_gram3_right := by decide +kernel

private def box30664_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram3_left.bind (run row30664Orientation.signs 32 0xa093a0539052524150415320321054ba32b663953165a593b430532061205410609550b3b052529052b6b0435041521054bab0a55041b43154bab143b431b185b1748193b431b17498a3a8b57194719297b6b596b093))).map Grid.toRows)
private def box30664_2_gram4_run0 : Option (Grid 12) := box30664_2_gram4_run0Rows.map Grid.ofRows
private theorem box30664_2_gram4_run0_eq : (box30664_2_gram3_left.bind (run row30664Orientation.signs 32 0xa093a0539052524150415320321054ba32b663953165a593b430532061205410609550b3b052529052b6b0435041521054bab0a55041b43154bab143b431b185b1748193b431b17498a3a8b57194719297b6b596b093)) = box30664_2_gram4_run0 := by decide +kernel

private def box30664_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram4_run0.bind (run row30664Orientation.signs 11 0xa093a0539052524150415320321054ba32b663953165))).map Grid.toRows)
private def box30664_2_gram4_run32 : Option (Grid 12) := box30664_2_gram4_run32Rows.map Grid.ofRows
private theorem box30664_2_gram4_run32_eq : (box30664_2_gram4_run0.bind (run row30664Orientation.signs 11 0xa093a0539052524150415320321054ba32b663953165)) = box30664_2_gram4_run32 := by decide +kernel

private theorem box30664_2_gram4_run : box30664_2_gram3_left.bind (run row30664Orientation.signs 43 0xa093a0539052524150415320321054ba32b663953165a593b430532061205410609550b3b052529052b6b0435041521054bab0a55041b43154bab143b431b185b1748193b431b17498a3a8b57194719297b6b596b093) = box30664_2_gram4_run32 :=
  run_from_eq row30664Orientation.signs 32 11 0xa093a0539052524150415320321054ba32b663953165a593b430532061205410609550b3b052529052b6b0435041521054bab0a55041b43154bab143b431b185b1748193b431b17498a3a8b57194719297b6b596b093 box30664_2_gram4_run0_eq (box30664_2_gram4_run32_eq)

def box30664_2_gram4 : Tree 12 := .close 43 0xa093a0539052524150415320321054ba32b663953165a593b430532061205410609550b3b052529052b6b0435041521054bab0a55041b43154bab143b431b185b1748193b431b17498a3a8b57194719297b6b596b093
private theorem box30664_2_gram4_checked : box30664_2_gram4.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30664_2_gram4_run (by decide +kernel)

private def box30664_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram3_right.bind (run row30664Orientation.signs 5 0x9421219094ba92b6b492))).map Grid.toRows)
private def box30664_2_gram5_run0 : Option (Grid 12) := box30664_2_gram5_run0Rows.map Grid.ofRows
private theorem box30664_2_gram5_run0_eq : (box30664_2_gram3_right.bind (run row30664Orientation.signs 5 0x9421219094ba92b6b492)) = box30664_2_gram5_run0 := by decide +kernel

private theorem box30664_2_gram5_run : box30664_2_gram3_right.bind (run row30664Orientation.signs 5 0x9421219094ba92b6b492) = box30664_2_gram5_run0 :=
  box30664_2_gram5_run0_eq

def box30664_2_gram5 : Tree 12 := .close 5 0x9421219094ba92b6b492
private theorem box30664_2_gram5_checked : box30664_2_gram5.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box30664_2_gram5_run (by decide +kernel)

def box30664_2_gram3 : Tree 12 := .split 2 0x32b6b276 9 11 (-160513206587270) box30664_2_gram4 box30664_2_gram5
private theorem box30664_2_gram3_checked : box30664_2_gram3.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30664_2_gram3_run box30664_2_gram3_left_eq box30664_2_gram3_right_eq box30664_2_gram4_checked box30664_2_gram5_checked

def box30664_2_gram1 : Tree 12 := .split 9 0x50a3b163a0414310b1a5a193312032b6b276 6 7 (65738790323292) box30664_2_gram2 box30664_2_gram3
private theorem box30664_2_gram1_checked : box30664_2_gram1.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30664_2_gram1_run box30664_2_gram1_left_eq box30664_2_gram1_right_eq box30664_2_gram2_checked box30664_2_gram3_checked

private def box30664_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram0_right.bind (run row30664Orientation.signs 5 0x64bab47397b675b673b6))).map Grid.toRows)
private def box30664_2_gram6_run0 : Option (Grid 12) := box30664_2_gram6_run0Rows.map Grid.ofRows
private theorem box30664_2_gram6_run0_eq : (box30664_2_gram0_right.bind (run row30664Orientation.signs 5 0x64bab47397b675b673b6)) = box30664_2_gram6_run0 := by decide +kernel

private theorem box30664_2_gram6_run : box30664_2_gram0_right.bind (run row30664Orientation.signs 5 0x64bab47397b675b673b6) = box30664_2_gram6_run0 :=
  box30664_2_gram6_run0_eq

private def box30664_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_2_gram6_run0 0 0 6 7 (159249262494504) false).map Grid.toRows)
private def box30664_2_gram6_left : Option (Grid 12) := box30664_2_gram6_leftRows.map Grid.ofRows
private theorem box30664_2_gram6_left_eq : splitChild? row30664Orientation.signs box30664_2_gram6_run0 0 0 6 7 (159249262494504) false = box30664_2_gram6_left := by decide +kernel

private def box30664_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_2_gram6_run0 0 0 6 7 (159249262494504) true).map Grid.toRows)
private def box30664_2_gram6_right : Option (Grid 12) := box30664_2_gram6_rightRows.map Grid.ofRows
private theorem box30664_2_gram6_right_eq : splitChild? row30664Orientation.signs box30664_2_gram6_run0 0 0 6 7 (159249262494504) true = box30664_2_gram6_right := by decide +kernel

private def box30664_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram6_left.bind (run row30664Orientation.signs 32 0x50747062542175905290219075805260541092b6b9a68095609580b350b3a6536072b06253b1b291504154bab0a8a0b560957094b17480b350b3b1926072b06271909750b430b0a8b076a0b5b0a571947094976480b38073b163b063b0726072706261206497609570949764a0415041431054ba64b76497b1a59764a193b4739742312064b7b4a76497a7b697b673b632b6b276))).map Grid.toRows)
private def box30664_2_gram7_run0 : Option (Grid 12) := box30664_2_gram7_run0Rows.map Grid.ofRows
private theorem box30664_2_gram7_run0_eq : (box30664_2_gram6_left.bind (run row30664Orientation.signs 32 0x50747062542175905290219075805260541092b6b9a68095609580b350b3a6536072b06253b1b291504154bab0a8a0b560957094b17480b350b3b1926072b06271909750b430b0a8b076a0b5b0a571947094976480b38073b163b063b0726072706261206497609570949764a0415041431054ba64b76497b1a59764a193b4739742312064b7b4a76497a7b697b673b632b6b276)) = box30664_2_gram7_run0 := by decide +kernel

private def box30664_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram7_run0.bind (run row30664Orientation.signs 32 0x50747062542175905290219075805260541092b6b9a68095609580b350b3a6536072b06253b1b291504154bab0a8a0b560957094b17480b350b3b1926072b06271909750b430b0a8b076a0b5b0a5719470949764))).map Grid.toRows)
private def box30664_2_gram7_run32 : Option (Grid 12) := box30664_2_gram7_run32Rows.map Grid.ofRows
private theorem box30664_2_gram7_run32_eq : (box30664_2_gram7_run0.bind (run row30664Orientation.signs 32 0x50747062542175905290219075805260541092b6b9a68095609580b350b3a6536072b06253b1b291504154bab0a8a0b560957094b17480b350b3b1926072b06271909750b430b0a8b076a0b5b0a5719470949764)) = box30664_2_gram7_run32 := by decide +kernel

private def box30664_2_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram7_run32.bind (run row30664Orientation.signs 10 0x50747062542175905290219075805260541092b6))).map Grid.toRows)
private def box30664_2_gram7_run64 : Option (Grid 12) := box30664_2_gram7_run64Rows.map Grid.ofRows
private theorem box30664_2_gram7_run64_eq : (box30664_2_gram7_run32.bind (run row30664Orientation.signs 10 0x50747062542175905290219075805260541092b6)) = box30664_2_gram7_run64 := by decide +kernel

private theorem box30664_2_gram7_run : box30664_2_gram6_left.bind (run row30664Orientation.signs 74 0x50747062542175905290219075805260541092b6b9a68095609580b350b3a6536072b06253b1b291504154bab0a8a0b560957094b17480b350b3b1926072b06271909750b430b0a8b076a0b5b0a571947094976480b38073b163b063b0726072706261206497609570949764a0415041431054ba64b76497b1a59764a193b4739742312064b7b4a76497a7b697b673b632b6b276) = box30664_2_gram7_run64 :=
  run_from_eq row30664Orientation.signs 32 42 0x50747062542175905290219075805260541092b6b9a68095609580b350b3a6536072b06253b1b291504154bab0a8a0b560957094b17480b350b3b1926072b06271909750b430b0a8b076a0b5b0a571947094976480b38073b163b063b0726072706261206497609570949764a0415041431054ba64b76497b1a59764a193b4739742312064b7b4a76497a7b697b673b632b6b276 box30664_2_gram7_run0_eq (run_from_eq row30664Orientation.signs 32 10 0x50747062542175905290219075805260541092b6b9a68095609580b350b3a6536072b06253b1b291504154bab0a8a0b560957094b17480b350b3b1926072b06271909750b430b0a8b076a0b5b0a5719470949764 box30664_2_gram7_run32_eq (box30664_2_gram7_run64_eq))

def box30664_2_gram7 : Tree 12 := .close 74 0x50747062542175905290219075805260541092b6b9a68095609580b350b3a6536072b06253b1b291504154bab0a8a0b560957094b17480b350b3b1926072b06271909750b430b0a8b076a0b5b0a571947094976480b38073b163b063b0726072706261206497609570949764a0415041431054ba64b76497b1a59764a193b4739742312064b7b4a76497a7b697b673b632b6b276
private theorem box30664_2_gram7_checked : box30664_2_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box30664_2_gram7_run (by decide +kernel)

private def box30664_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_2_gram6_right.bind (run row30664Orientation.signs 11 0x5096609560727062504154bab4967094609497646473))).map Grid.toRows)
private def box30664_2_gram8_run0 : Option (Grid 12) := box30664_2_gram8_run0Rows.map Grid.ofRows
private theorem box30664_2_gram8_run0_eq : (box30664_2_gram6_right.bind (run row30664Orientation.signs 11 0x5096609560727062504154bab4967094609497646473)) = box30664_2_gram8_run0 := by decide +kernel

private theorem box30664_2_gram8_run : box30664_2_gram6_right.bind (run row30664Orientation.signs 11 0x5096609560727062504154bab4967094609497646473) = box30664_2_gram8_run0 :=
  box30664_2_gram8_run0_eq

def box30664_2_gram8 : Tree 12 := .close 11 0x5096609560727062504154bab4967094609497646473
private theorem box30664_2_gram8_checked : box30664_2_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box30664_2_gram8_run (by decide +kernel)

def box30664_2_gram6 : Tree 12 := .split 5 0x64bab47397b675b673b6 6 7 (159249262494504) box30664_2_gram7 box30664_2_gram8
private theorem box30664_2_gram6_checked : box30664_2_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_2_gram6_run box30664_2_gram6_left_eq box30664_2_gram6_right_eq box30664_2_gram7_checked box30664_2_gram8_checked

def box30664_2_gram0 : Tree 12 := .split 79 0x91209210421021944092974271429042912092104210b386219486b3b86340929042409191209210421063a92194a653409253b8b5a8b9a653a6b386a8b586b3b863a6534091219091209210421063a953b8b5a853a6b386a8b5219486b3b863a65390424091219091209210421063a953b8b5a853a6b386a8b5219486b3b8639853a653409290424091219091209210a6b8a5b863b853b8b5a853a82194 6 7 (112494026408898) box30664_2_gram1 box30664_2_gram6
private theorem box30664_2_gram0_checked : box30664_2_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_2_start = true :=
  Tree.checkToFrom_split_eq box30664_2_gram0_run box30664_2_gram0_left_eq box30664_2_gram0_right_eq box30664_2_gram1_checked box30664_2_gram6_checked

def box30664_2 : CoherenceTree 12 := .box box30664_2_gram0

theorem box30664_2_checked : box30664_2.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30664_2_gram0)
    box30664_2_start_eq box30664_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
