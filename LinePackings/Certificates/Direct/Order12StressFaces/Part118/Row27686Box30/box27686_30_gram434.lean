module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram434_run : box27686_30_gram433_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram433_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram433_left

private def box27686_30_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram433_left 0 0 1 7 (-97240534856991) false).map Grid.toRows)
private def box27686_30_gram434_left : Option (Grid 12) := box27686_30_gram434_leftRows.map Grid.ofRows
private theorem box27686_30_gram434_left_eq : splitChild? row27686Orientation.signs box27686_30_gram433_left 0 0 1 7 (-97240534856991) false = box27686_30_gram434_left := by decide +kernel

private def box27686_30_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram433_left 0 0 1 7 (-97240534856991) true).map Grid.toRows)
private def box27686_30_gram434_right : Option (Grid 12) := box27686_30_gram434_rightRows.map Grid.ofRows
private theorem box27686_30_gram434_right_eq : splitChild? row27686Orientation.signs box27686_30_gram433_left 0 0 1 7 (-97240534856991) true = box27686_30_gram434_right := by decide +kernel

private def box27686_30_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram434_left.bind (run row27686Orientation.signs 32 0x918771949174819397839873917387a19731819098109174978380919810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram435_run0 : Option (Grid 12) := box27686_30_gram435_run0Rows.map Grid.ofRows
private theorem box27686_30_gram435_run0_eq : (box27686_30_gram434_left.bind (run row27686Orientation.signs 32 0x918771949174819397839873917387a19731819098109174978380919810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031)) = box27686_30_gram435_run0 := by decide +kernel

private def box27686_30_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram435_run0.bind (run row27686Orientation.signs 1 0x9187))).map Grid.toRows)
private def box27686_30_gram435_run32 : Option (Grid 12) := box27686_30_gram435_run32Rows.map Grid.ofRows
private theorem box27686_30_gram435_run32_eq : (box27686_30_gram435_run0.bind (run row27686Orientation.signs 1 0x9187)) = box27686_30_gram435_run32 := by decide +kernel

private theorem box27686_30_gram435_run : box27686_30_gram434_left.bind (run row27686Orientation.signs 33 0x918771949174819397839873917387a19731819098109174978380919810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031) = box27686_30_gram435_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x918771949174819397839873917387a19731819098109174978380919810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031 box27686_30_gram435_run0_eq (box27686_30_gram435_run32_eq)

def box27686_30_gram435 : Tree 12 := .close 33 0x918771949174819397839873917387a19731819098109174978380919810917497839840983084a7807387a187a3a341403184934371437575a154a1a471a3717031
private theorem box27686_30_gram435_checked : box27686_30_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram434_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram435_run (by decide +kernel)

private def box27686_30_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram434_right.bind (run row27686Orientation.signs 26 0x9174978398408471817387a184a7817387a198308173807387a1817387a14031817387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram436_run0 : Option (Grid 12) := box27686_30_gram436_run0Rows.map Grid.ofRows
private theorem box27686_30_gram436_run0_eq : (box27686_30_gram434_right.bind (run row27686Orientation.signs 26 0x9174978398408471817387a184a7817387a198308173807387a1817387a14031817387a14371437587a375a154a1a471a3717031)) = box27686_30_gram436_run0 := by decide +kernel

private theorem box27686_30_gram436_run : box27686_30_gram434_right.bind (run row27686Orientation.signs 26 0x9174978398408471817387a184a7817387a198308173807387a1817387a14031817387a14371437587a375a154a1a471a3717031) = box27686_30_gram436_run0 :=
  box27686_30_gram436_run0_eq

private def box27686_30_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram436_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram436_left : Option (Grid 12) := box27686_30_gram436_leftRows.map Grid.ofRows
private theorem box27686_30_gram436_left_eq : splitChild? row27686Orientation.signs box27686_30_gram436_run0 0 0 3 7 (10076956707081) false = box27686_30_gram436_left := by decide +kernel

private def box27686_30_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram436_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram436_right : Option (Grid 12) := box27686_30_gram436_rightRows.map Grid.ofRows
private theorem box27686_30_gram436_right_eq : splitChild? row27686Orientation.signs box27686_30_gram436_run0 0 0 3 7 (10076956707081) true = box27686_30_gram436_right := by decide +kernel

private def box27686_30_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram436_left.bind (run row27686Orientation.signs 26 0x7193978387a181909810719491749783807387a19031703171949174819397839873917387a1973191749783817387a180918173))).map Grid.toRows)
private def box27686_30_gram437_run0 : Option (Grid 12) := box27686_30_gram437_run0Rows.map Grid.ofRows
private theorem box27686_30_gram437_run0_eq : (box27686_30_gram436_left.bind (run row27686Orientation.signs 26 0x7193978387a181909810719491749783807387a19031703171949174819397839873917387a1973191749783817387a180918173)) = box27686_30_gram437_run0 := by decide +kernel

private theorem box27686_30_gram437_run : box27686_30_gram436_left.bind (run row27686Orientation.signs 26 0x7193978387a181909810719491749783807387a19031703171949174819397839873917387a1973191749783817387a180918173) = box27686_30_gram437_run0 :=
  box27686_30_gram437_run0_eq

def box27686_30_gram437 : Tree 12 := .close 26 0x7193978387a181909810719491749783807387a19031703171949174819397839873917387a1973191749783817387a180918173
private theorem box27686_30_gram437_checked : box27686_30_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram437_run (by decide +kernel)

private def box27686_30_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram436_right.bind (run row27686Orientation.signs 19 0x7193978387a1819098107194917497839173807387a190319174819397839873917397317031))).map Grid.toRows)
private def box27686_30_gram438_run0 : Option (Grid 12) := box27686_30_gram438_run0Rows.map Grid.ofRows
private theorem box27686_30_gram438_run0_eq : (box27686_30_gram436_right.bind (run row27686Orientation.signs 19 0x7193978387a1819098107194917497839173807387a190319174819397839873917397317031)) = box27686_30_gram438_run0 := by decide +kernel

private theorem box27686_30_gram438_run : box27686_30_gram436_right.bind (run row27686Orientation.signs 19 0x7193978387a1819098107194917497839173807387a190319174819397839873917397317031) = box27686_30_gram438_run0 :=
  box27686_30_gram438_run0_eq

def box27686_30_gram438 : Tree 12 := .close 19 0x7193978387a1819098107194917497839173807387a190319174819397839873917397317031
private theorem box27686_30_gram438_checked : box27686_30_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram436_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram438_run (by decide +kernel)

def box27686_30_gram436 : Tree 12 := .split 26 0x9174978398408471817387a184a7817387a198308173807387a1817387a14031817387a14371437587a375a154a1a471a3717031 3 7 (10076956707081) box27686_30_gram437 box27686_30_gram438
private theorem box27686_30_gram436_checked : box27686_30_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram434_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram436_run box27686_30_gram436_left_eq box27686_30_gram436_right_eq box27686_30_gram437_checked box27686_30_gram438_checked

def box27686_30_gram434 : Tree 12 := .split 0 0x0 1 7 (-97240534856991) box27686_30_gram435 box27686_30_gram436
theorem box27686_30_gram434_checked : box27686_30_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram434_run box27686_30_gram434_left_eq box27686_30_gram434_right_eq box27686_30_gram435_checked box27686_30_gram436_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
