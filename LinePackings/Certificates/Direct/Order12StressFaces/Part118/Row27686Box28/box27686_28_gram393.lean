module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram393_run : box27686_28_gram392_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram392_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram392_left

private def box27686_28_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram392_left 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram393_left : Option (Grid 12) := box27686_28_gram393_leftRows.map Grid.ofRows
private theorem box27686_28_gram393_left_eq : splitChild? row27686Orientation.signs box27686_28_gram392_left 0 0 1 10 (96415740332583) false = box27686_28_gram393_left := by decide +kernel

private def box27686_28_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram392_left 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram393_right : Option (Grid 12) := box27686_28_gram393_rightRows.map Grid.ofRows
private theorem box27686_28_gram393_right_eq : splitChild? row27686Orientation.signs box27686_28_gram392_left 0 0 1 10 (96415740332583) true = box27686_28_gram393_right := by decide +kernel

private def box27686_28_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram393_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471))).map Grid.toRows)
private def box27686_28_gram394_run0 : Option (Grid 12) := box27686_28_gram394_run0Rows.map Grid.ofRows
private theorem box27686_28_gram394_run0_eq : (box27686_28_gram393_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471)) = box27686_28_gram394_run0 := by decide +kernel

private theorem box27686_28_gram394_run : box27686_28_gram393_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471) = box27686_28_gram394_run0 :=
  box27686_28_gram394_run0_eq

private def box27686_28_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram394_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram394_left : Option (Grid 12) := box27686_28_gram394_leftRows.map Grid.ofRows
private theorem box27686_28_gram394_left_eq : splitChild? row27686Orientation.signs box27686_28_gram394_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram394_left := by decide +kernel

private def box27686_28_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram394_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram394_right : Option (Grid 12) := box27686_28_gram394_rightRows.map Grid.ofRows
private theorem box27686_28_gram394_right_eq : splitChild? row27686Orientation.signs box27686_28_gram394_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram394_right := by decide +kernel

private def box27686_28_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram394_left.bind (run row27686Orientation.signs 17 0x987387a19731917481748493978387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_28_gram395_run0 : Option (Grid 12) := box27686_28_gram395_run0Rows.map Grid.ofRows
private theorem box27686_28_gram395_run0_eq : (box27686_28_gram394_left.bind (run row27686Orientation.signs 17 0x987387a19731917481748493978387a198108173807387a187a39143a37143717031)) = box27686_28_gram395_run0 := by decide +kernel

private theorem box27686_28_gram395_run : box27686_28_gram394_left.bind (run row27686Orientation.signs 17 0x987387a19731917481748493978387a198108173807387a187a39143a37143717031) = box27686_28_gram395_run0 :=
  box27686_28_gram395_run0_eq

def box27686_28_gram395 : Tree 12 := .close 17 0x987387a19731917481748493978387a198108173807387a187a39143a37143717031
private theorem box27686_28_gram395_checked : box27686_28_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram394_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram395_run (by decide +kernel)

private def box27686_28_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram394_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram396_run0 : Option (Grid 12) := box27686_28_gram396_run0Rows.map Grid.ofRows
private theorem box27686_28_gram396_run0_eq : (box27686_28_gram394_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031)) = box27686_28_gram396_run0 := by decide +kernel

private theorem box27686_28_gram396_run : box27686_28_gram394_right.bind (run row27686Orientation.signs 11 0x97319174978387a198108173807387a187a3a3717031) = box27686_28_gram396_run0 :=
  box27686_28_gram396_run0_eq

def box27686_28_gram396 : Tree 12 := .close 11 0x97319174978387a198108173807387a187a3a3717031
private theorem box27686_28_gram396_checked : box27686_28_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram394_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram396_run (by decide +kernel)

def box27686_28_gram394 : Tree 12 := .split 6 0x91434371437575a154a1a471 3 7 (-14329785043531) box27686_28_gram395 box27686_28_gram396
private theorem box27686_28_gram394_checked : box27686_28_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram393_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram394_run box27686_28_gram394_left_eq box27686_28_gram394_right_eq box27686_28_gram395_checked box27686_28_gram396_checked

private def box27686_28_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram393_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_28_gram397_run0 : Option (Grid 12) := box27686_28_gram397_run0Rows.map Grid.ofRows
private theorem box27686_28_gram397_run0_eq : (box27686_28_gram393_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471)) = box27686_28_gram397_run0 := by decide +kernel

private theorem box27686_28_gram397_run : box27686_28_gram393_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471) = box27686_28_gram397_run0 :=
  box27686_28_gram397_run0_eq

private def box27686_28_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram397_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram397_left : Option (Grid 12) := box27686_28_gram397_leftRows.map Grid.ofRows
private theorem box27686_28_gram397_left_eq : splitChild? row27686Orientation.signs box27686_28_gram397_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram397_left := by decide +kernel

private def box27686_28_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram397_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram397_right : Option (Grid 12) := box27686_28_gram397_rightRows.map Grid.ofRows
private theorem box27686_28_gram397_right_eq : splitChild? row27686Orientation.signs box27686_28_gram397_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram397_right := by decide +kernel

private def box27686_28_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram397_left.bind (run row27686Orientation.signs 3 0x914091434371))).map Grid.toRows)
private def box27686_28_gram398_run0 : Option (Grid 12) := box27686_28_gram398_run0Rows.map Grid.ofRows
private theorem box27686_28_gram398_run0_eq : (box27686_28_gram397_left.bind (run row27686Orientation.signs 3 0x914091434371)) = box27686_28_gram398_run0 := by decide +kernel

private theorem box27686_28_gram398_run : box27686_28_gram397_left.bind (run row27686Orientation.signs 3 0x914091434371) = box27686_28_gram398_run0 :=
  box27686_28_gram398_run0_eq

private def box27686_28_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram398_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram398_left : Option (Grid 12) := box27686_28_gram398_leftRows.map Grid.ofRows
private theorem box27686_28_gram398_left_eq : splitChild? row27686Orientation.signs box27686_28_gram398_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram398_left := by decide +kernel

private def box27686_28_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram398_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram398_right : Option (Grid 12) := box27686_28_gram398_rightRows.map Grid.ofRows
private theorem box27686_28_gram398_right_eq : splitChild? row27686Orientation.signs box27686_28_gram398_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram398_right := by decide +kernel

private def box27686_28_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram398_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031))).map Grid.toRows)
private def box27686_28_gram399_run0 : Option (Grid 12) := box27686_28_gram399_run0Rows.map Grid.ofRows
private theorem box27686_28_gram399_run0_eq : (box27686_28_gram398_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031)) = box27686_28_gram399_run0 := by decide +kernel

private theorem box27686_28_gram399_run : box27686_28_gram398_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37197417031) = box27686_28_gram399_run0 :=
  box27686_28_gram399_run0_eq

def box27686_28_gram399 : Tree 12 := .close 8 0x73a887939871974087a3a37197417031
private theorem box27686_28_gram399_checked : box27686_28_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram398_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram399_run (by decide +kernel)

private def box27686_28_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram398_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1817387a1b7818741b198b794817387a184718741817387a184a18793b1938173847197409140b398879384939783908398735273807380919871537140313270974087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram400_run0 : Option (Grid 12) := box27686_28_gram400_run0Rows.map Grid.ofRows
private theorem box27686_28_gram400_run0_eq : (box27686_28_gram398_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1817387a1b7818741b198b794817387a184718741817387a184a18793b1938173847197409140b398879384939783908398735273807380919871537140313270974087a3914375a1a471a371437197417031)) = box27686_28_gram400_run0 := by decide +kernel

private def box27686_28_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram400_run0.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1817387a1b7818741b198b794817387a18471))).map Grid.toRows)
private def box27686_28_gram400_run32 : Option (Grid 12) := box27686_28_gram400_run32Rows.map Grid.ofRows
private theorem box27686_28_gram400_run32_eq : (box27686_28_gram400_run0.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1817387a1b7818741b198b794817387a18471)) = box27686_28_gram400_run32 := by decide +kernel

private theorem box27686_28_gram400_run : box27686_28_gram398_right.bind (run row27686Orientation.signs 57 0x52b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1817387a1b7818741b198b794817387a184718741817387a184a18793b1938173847197409140b398879384939783908398735273807380919871537140313270974087a3914375a1a471a371437197417031) = box27686_28_gram400_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1817387a1b7818741b198b794817387a184718741817387a184a18793b1938173847197409140b398879384939783908398735273807380919871537140313270974087a3914375a1a471a371437197417031 box27686_28_gram400_run0_eq (box27686_28_gram400_run32_eq)

def box27686_28_gram400 : Tree 12 := .close 57 0x52b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1817387a1b7818741b198b794817387a184718741817387a184a18793b1938173847197409140b398879384939783908398735273807380919871537140313270974087a3914375a1a471a371437197417031
private theorem box27686_28_gram400_checked : box27686_28_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram398_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram400_run (by decide +kernel)

def box27686_28_gram398 : Tree 12 := .split 3 0x914091434371 1 7 (-107688636678230) box27686_28_gram399 box27686_28_gram400
private theorem box27686_28_gram398_checked : box27686_28_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram398_run box27686_28_gram398_left_eq box27686_28_gram398_right_eq box27686_28_gram399_checked box27686_28_gram400_checked

private theorem box27686_28_gram401_run : box27686_28_gram397_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram397_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram397_right

private def box27686_28_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram397_right 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram401_left : Option (Grid 12) := box27686_28_gram401_leftRows.map Grid.ofRows
private theorem box27686_28_gram401_left_eq : splitChild? row27686Orientation.signs box27686_28_gram397_right 0 0 1 7 (-107688636678230) false = box27686_28_gram401_left := by decide +kernel

private def box27686_28_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram397_right 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram401_right : Option (Grid 12) := box27686_28_gram401_rightRows.map Grid.ofRows
private theorem box27686_28_gram401_right_eq : splitChild? row27686Orientation.signs box27686_28_gram397_right 0 0 1 7 (-107688636678230) true = box27686_28_gram401_right := by decide +kernel

private def box27686_28_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram401_left.bind (run row27686Orientation.signs 22 0xa094a0848493a983a0738073437173a880a7a387a0948793a98398739871974087a3a073a471a37197417031))).map Grid.toRows)
private def box27686_28_gram402_run0 : Option (Grid 12) := box27686_28_gram402_run0Rows.map Grid.ofRows
private theorem box27686_28_gram402_run0_eq : (box27686_28_gram401_left.bind (run row27686Orientation.signs 22 0xa094a0848493a983a0738073437173a880a7a387a0948793a98398739871974087a3a073a471a37197417031)) = box27686_28_gram402_run0 := by decide +kernel

private theorem box27686_28_gram402_run : box27686_28_gram401_left.bind (run row27686Orientation.signs 22 0xa094a0848493a983a0738073437173a880a7a387a0948793a98398739871974087a3a073a471a37197417031) = box27686_28_gram402_run0 :=
  box27686_28_gram402_run0_eq

def box27686_28_gram402 : Tree 12 := .close 22 0xa094a0848493a983a0738073437173a880a7a387a0948793a98398739871974087a3a073a471a37197417031
private theorem box27686_28_gram402_checked : box27686_28_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram401_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram402_run (by decide +kernel)

private def box27686_28_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram401_right.bind (run row27686Orientation.signs 32 0x71a881a7879381939873917387a1973191749783817387a18741817387a18741817387a184a187418173879384939840974084938471973140318430981087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram403_run0 : Option (Grid 12) := box27686_28_gram403_run0Rows.map Grid.ofRows
private theorem box27686_28_gram403_run0_eq : (box27686_28_gram401_right.bind (run row27686Orientation.signs 32 0x71a881a7879381939873917387a1973191749783817387a18741817387a18741817387a184a187418173879384939840974084938471973140318430981087a380a3a0739143a471a37143717031)) = box27686_28_gram403_run0 := by decide +kernel

private def box27686_28_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram403_run0.bind (run row27686Orientation.signs 7 0x71a881a7879381939873917387a1))).map Grid.toRows)
private def box27686_28_gram403_run32 : Option (Grid 12) := box27686_28_gram403_run32Rows.map Grid.ofRows
private theorem box27686_28_gram403_run32_eq : (box27686_28_gram403_run0.bind (run row27686Orientation.signs 7 0x71a881a7879381939873917387a1)) = box27686_28_gram403_run32 := by decide +kernel

private theorem box27686_28_gram403_run : box27686_28_gram401_right.bind (run row27686Orientation.signs 39 0x71a881a7879381939873917387a1973191749783817387a18741817387a18741817387a184a187418173879384939840974084938471973140318430981087a380a3a0739143a471a37143717031) = box27686_28_gram403_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x71a881a7879381939873917387a1973191749783817387a18741817387a18741817387a184a187418173879384939840974084938471973140318430981087a380a3a0739143a471a37143717031 box27686_28_gram403_run0_eq (box27686_28_gram403_run32_eq)

def box27686_28_gram403 : Tree 12 := .close 39 0x71a881a7879381939873917387a1973191749783817387a18741817387a18741817387a184a187418173879384939840974084938471973140318430981087a380a3a0739143a471a37143717031
private theorem box27686_28_gram403_checked : box27686_28_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram401_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram403_run (by decide +kernel)

def box27686_28_gram401 : Tree 12 := .split 0 0x0 1 7 (-107688636678230) box27686_28_gram402 box27686_28_gram403
private theorem box27686_28_gram401_checked : box27686_28_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram397_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram401_run box27686_28_gram401_left_eq box27686_28_gram401_right_eq box27686_28_gram402_checked box27686_28_gram403_checked

def box27686_28_gram397 : Tree 12 := .split 7 0x403191434371437575a154a1a471 3 7 (-14329785043531) box27686_28_gram398 box27686_28_gram401
private theorem box27686_28_gram397_checked : box27686_28_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram393_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram397_run box27686_28_gram397_left_eq box27686_28_gram397_right_eq box27686_28_gram398_checked box27686_28_gram401_checked

def box27686_28_gram393 : Tree 12 := .split 0 0x0 1 10 (96415740332583) box27686_28_gram394 box27686_28_gram397
theorem box27686_28_gram393_checked : box27686_28_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram392_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram393_run box27686_28_gram393_left_eq box27686_28_gram393_right_eq box27686_28_gram394_checked box27686_28_gram397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
