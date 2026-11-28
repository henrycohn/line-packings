module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram893_run : box27686_24_gram892_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram892_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram892_left

private def box27686_24_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram892_left 0 0 3 7 (42905690736319) false).map Grid.toRows)
private def box27686_24_gram893_left : Option (Grid 12) := box27686_24_gram893_leftRows.map Grid.ofRows
private theorem box27686_24_gram893_left_eq : splitChild? row27686Orientation.signs box27686_24_gram892_left 0 0 3 7 (42905690736319) false = box27686_24_gram893_left := by decide +kernel

private def box27686_24_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram892_left 0 0 3 7 (42905690736319) true).map Grid.toRows)
private def box27686_24_gram893_right : Option (Grid 12) := box27686_24_gram893_rightRows.map Grid.ofRows
private theorem box27686_24_gram893_right_eq : splitChild? row27686Orientation.signs box27686_24_gram892_left 0 0 3 7 (42905690736319) true = box27686_24_gram893_right := by decide +kernel

private theorem box27686_24_gram894_run : box27686_24_gram893_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram893_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram893_left

private def box27686_24_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram893_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram894_left : Option (Grid 12) := box27686_24_gram894_leftRows.map Grid.ofRows
private theorem box27686_24_gram894_left_eq : splitChild? row27686Orientation.signs box27686_24_gram893_left 0 0 1 7 (-94769787918477) false = box27686_24_gram894_left := by decide +kernel

private def box27686_24_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram893_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram894_right : Option (Grid 12) := box27686_24_gram894_rightRows.map Grid.ofRows
private theorem box27686_24_gram894_right_eq : splitChild? row27686Orientation.signs box27686_24_gram893_left 0 0 1 7 (-94769787918477) true = box27686_24_gram894_right := by decide +kernel

private def box27686_24_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram894_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_24_gram895_run0 : Option (Grid 12) := box27686_24_gram895_run0Rows.map Grid.ofRows
private theorem box27686_24_gram895_run0_eq : (box27686_24_gram894_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_24_gram895_run0 := by decide +kernel

private theorem box27686_24_gram895_run : box27686_24_gram894_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_24_gram895_run0 :=
  box27686_24_gram895_run0_eq

private def box27686_24_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram895_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram895_left : Option (Grid 12) := box27686_24_gram895_leftRows.map Grid.ofRows
private theorem box27686_24_gram895_left_eq : splitChild? row27686Orientation.signs box27686_24_gram895_run0 0 0 1 10 (49315370295797) false = box27686_24_gram895_left := by decide +kernel

private def box27686_24_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram895_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram895_right : Option (Grid 12) := box27686_24_gram895_rightRows.map Grid.ofRows
private theorem box27686_24_gram895_right_eq : splitChild? row27686Orientation.signs box27686_24_gram895_run0 0 0 1 10 (49315370295797) true = box27686_24_gram895_right := by decide +kernel

private def box27686_24_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram895_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_24_gram896_run0 : Option (Grid 12) := box27686_24_gram896_run0Rows.map Grid.ofRows
private theorem box27686_24_gram896_run0_eq : (box27686_24_gram895_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram896_run0 := by decide +kernel

private theorem box27686_24_gram896_run : box27686_24_gram895_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram896_run0 :=
  box27686_24_gram896_run0_eq

private def box27686_24_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram896_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram896_left : Option (Grid 12) := box27686_24_gram896_leftRows.map Grid.ofRows
private theorem box27686_24_gram896_left_eq : splitChild? row27686Orientation.signs box27686_24_gram896_run0 0 0 3 7 (31084252076401) false = box27686_24_gram896_left := by decide +kernel

private def box27686_24_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram896_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram896_right : Option (Grid 12) := box27686_24_gram896_rightRows.map Grid.ofRows
private theorem box27686_24_gram896_right_eq : splitChild? row27686Orientation.signs box27686_24_gram896_run0 0 0 3 7 (31084252076401) true = box27686_24_gram896_right := by decide +kernel

private def box27686_24_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram896_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram897_run0 : Option (Grid 12) := box27686_24_gram897_run0Rows.map Grid.ofRows
private theorem box27686_24_gram897_run0_eq : (box27686_24_gram896_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_24_gram897_run0 := by decide +kernel

private theorem box27686_24_gram897_run : box27686_24_gram896_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_24_gram897_run0 :=
  box27686_24_gram897_run0_eq

def box27686_24_gram897 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_24_gram897_checked : box27686_24_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram896_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram897_run (by decide +kernel)

private def box27686_24_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram896_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_24_gram898_run0 : Option (Grid 12) := box27686_24_gram898_run0Rows.map Grid.ofRows
private theorem box27686_24_gram898_run0_eq : (box27686_24_gram896_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_24_gram898_run0 := by decide +kernel

private theorem box27686_24_gram898_run : box27686_24_gram896_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_24_gram898_run0 :=
  box27686_24_gram898_run0_eq

private def box27686_24_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram898_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram898_left : Option (Grid 12) := box27686_24_gram898_leftRows.map Grid.ofRows
private theorem box27686_24_gram898_left_eq : splitChild? row27686Orientation.signs box27686_24_gram898_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram898_left := by decide +kernel

private def box27686_24_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram898_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram898_right : Option (Grid 12) := box27686_24_gram898_rightRows.map Grid.ofRows
private theorem box27686_24_gram898_right_eq : splitChild? row27686Orientation.signs box27686_24_gram898_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram898_right := by decide +kernel

private def box27686_24_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram898_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_24_gram899_run0 : Option (Grid 12) := box27686_24_gram899_run0Rows.map Grid.ofRows
private theorem box27686_24_gram899_run0_eq : (box27686_24_gram898_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_24_gram899_run0 := by decide +kernel

private theorem box27686_24_gram899_run : box27686_24_gram898_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_24_gram899_run0 :=
  box27686_24_gram899_run0_eq

def box27686_24_gram899 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_24_gram899_checked : box27686_24_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram898_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram899_run (by decide +kernel)

private def box27686_24_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram898_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031))).map Grid.toRows)
private def box27686_24_gram900_run0 : Option (Grid 12) := box27686_24_gram900_run0Rows.map Grid.ofRows
private theorem box27686_24_gram900_run0_eq : (box27686_24_gram898_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031)) = box27686_24_gram900_run0 := by decide +kernel

private theorem box27686_24_gram900_run : box27686_24_gram898_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031) = box27686_24_gram900_run0 :=
  box27686_24_gram900_run0_eq

def box27686_24_gram900 : Tree 12 := .close 8 0x8741849098108073914387a143717031
private theorem box27686_24_gram900_checked : box27686_24_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram898_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram900_run (by decide +kernel)

def box27686_24_gram898 : Tree 12 := .split 2 0x87a3a371 1 7 (-106133392324147) box27686_24_gram899 box27686_24_gram900
private theorem box27686_24_gram898_checked : box27686_24_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram896_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram898_run box27686_24_gram898_left_eq box27686_24_gram898_right_eq box27686_24_gram899_checked box27686_24_gram900_checked

def box27686_24_gram896 : Tree 12 := .split 1 0xa471 3 7 (31084252076401) box27686_24_gram897 box27686_24_gram898
private theorem box27686_24_gram896_checked : box27686_24_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram895_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram896_run box27686_24_gram896_left_eq box27686_24_gram896_right_eq box27686_24_gram897_checked box27686_24_gram898_checked

private def box27686_24_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram895_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_24_gram901_run0 : Option (Grid 12) := box27686_24_gram901_run0Rows.map Grid.ofRows
private theorem box27686_24_gram901_run0_eq : (box27686_24_gram895_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram901_run0 := by decide +kernel

private theorem box27686_24_gram901_run : box27686_24_gram895_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram901_run0 :=
  box27686_24_gram901_run0_eq

private def box27686_24_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram901_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram901_left : Option (Grid 12) := box27686_24_gram901_leftRows.map Grid.ofRows
private theorem box27686_24_gram901_left_eq : splitChild? row27686Orientation.signs box27686_24_gram901_run0 0 0 3 7 (31084252076401) false = box27686_24_gram901_left := by decide +kernel

private def box27686_24_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram901_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram901_right : Option (Grid 12) := box27686_24_gram901_rightRows.map Grid.ofRows
private theorem box27686_24_gram901_right_eq : splitChild? row27686Orientation.signs box27686_24_gram901_run0 0 0 3 7 (31084252076401) true = box27686_24_gram901_right := by decide +kernel

private def box27686_24_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram901_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram902_run0 : Option (Grid 12) := box27686_24_gram902_run0Rows.map Grid.ofRows
private theorem box27686_24_gram902_run0_eq : (box27686_24_gram901_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_24_gram902_run0 := by decide +kernel

private theorem box27686_24_gram902_run : box27686_24_gram901_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_24_gram902_run0 :=
  box27686_24_gram902_run0_eq

def box27686_24_gram902 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_24_gram902_checked : box27686_24_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram901_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram902_run (by decide +kernel)

private def box27686_24_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram901_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram903_run0 : Option (Grid 12) := box27686_24_gram903_run0Rows.map Grid.ofRows
private theorem box27686_24_gram903_run0_eq : (box27686_24_gram901_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_24_gram903_run0 := by decide +kernel

private theorem box27686_24_gram903_run : box27686_24_gram901_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_24_gram903_run0 :=
  box27686_24_gram903_run0_eq

def box27686_24_gram903 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_24_gram903_checked : box27686_24_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram901_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram903_run (by decide +kernel)

def box27686_24_gram901 : Tree 12 := .split 1 0xa471 3 7 (31084252076401) box27686_24_gram902 box27686_24_gram903
private theorem box27686_24_gram901_checked : box27686_24_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram895_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram901_run box27686_24_gram901_left_eq box27686_24_gram901_right_eq box27686_24_gram902_checked box27686_24_gram903_checked

def box27686_24_gram895 : Tree 12 := .split 1 0x8471 1 10 (49315370295797) box27686_24_gram896 box27686_24_gram901
private theorem box27686_24_gram895_checked : box27686_24_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram894_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram895_run box27686_24_gram895_left_eq box27686_24_gram895_right_eq box27686_24_gram896_checked box27686_24_gram901_checked

private def box27686_24_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram894_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_24_gram904_run0 : Option (Grid 12) := box27686_24_gram904_run0Rows.map Grid.ofRows
private theorem box27686_24_gram904_run0_eq : (box27686_24_gram894_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_24_gram904_run0 := by decide +kernel

private theorem box27686_24_gram904_run : box27686_24_gram894_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_24_gram904_run0 :=
  box27686_24_gram904_run0_eq

private def box27686_24_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram904_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram904_left : Option (Grid 12) := box27686_24_gram904_leftRows.map Grid.ofRows
private theorem box27686_24_gram904_left_eq : splitChild? row27686Orientation.signs box27686_24_gram904_run0 0 0 1 10 (49315370295797) false = box27686_24_gram904_left := by decide +kernel

private def box27686_24_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram904_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram904_right : Option (Grid 12) := box27686_24_gram904_rightRows.map Grid.ofRows
private theorem box27686_24_gram904_right_eq : splitChild? row27686Orientation.signs box27686_24_gram904_run0 0 0 1 10 (49315370295797) true = box27686_24_gram904_right := by decide +kernel

private def box27686_24_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram904_left.bind (run row27686Orientation.signs 9 0x817487a18490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_24_gram905_run0 : Option (Grid 12) := box27686_24_gram905_run0Rows.map Grid.ofRows
private theorem box27686_24_gram905_run0_eq : (box27686_24_gram904_left.bind (run row27686Orientation.signs 9 0x817487a18490984084a78173807387a1a471)) = box27686_24_gram905_run0 := by decide +kernel

private theorem box27686_24_gram905_run : box27686_24_gram904_left.bind (run row27686Orientation.signs 9 0x817487a18490984084a78173807387a1a471) = box27686_24_gram905_run0 :=
  box27686_24_gram905_run0_eq

def box27686_24_gram905 : Tree 12 := .close 9 0x817487a18490984084a78173807387a1a471
private theorem box27686_24_gram905_checked : box27686_24_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram904_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram905_run (by decide +kernel)

private def box27686_24_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram904_right.bind (run row27686Orientation.signs 12 0x97319174978387a1984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_24_gram906_run0 : Option (Grid 12) := box27686_24_gram906_run0Rows.map Grid.ofRows
private theorem box27686_24_gram906_run0_eq : (box27686_24_gram904_right.bind (run row27686Orientation.signs 12 0x97319174978387a1984084a78173807387a187a3a471a371)) = box27686_24_gram906_run0 := by decide +kernel

private theorem box27686_24_gram906_run : box27686_24_gram904_right.bind (run row27686Orientation.signs 12 0x97319174978387a1984084a78173807387a187a3a471a371) = box27686_24_gram906_run0 :=
  box27686_24_gram906_run0_eq

def box27686_24_gram906 : Tree 12 := .close 12 0x97319174978387a1984084a78173807387a187a3a471a371
private theorem box27686_24_gram906_checked : box27686_24_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram904_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram906_run (by decide +kernel)

def box27686_24_gram904 : Tree 12 := .split 2 0x84717031 1 10 (49315370295797) box27686_24_gram905 box27686_24_gram906
private theorem box27686_24_gram904_checked : box27686_24_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram894_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram904_run box27686_24_gram904_left_eq box27686_24_gram904_right_eq box27686_24_gram905_checked box27686_24_gram906_checked

def box27686_24_gram894 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram895 box27686_24_gram904
private theorem box27686_24_gram894_checked : box27686_24_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram893_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram894_run box27686_24_gram894_left_eq box27686_24_gram894_right_eq box27686_24_gram895_checked box27686_24_gram904_checked

private theorem box27686_24_gram907_run : box27686_24_gram893_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram893_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram893_right

private def box27686_24_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram893_right 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram907_left : Option (Grid 12) := box27686_24_gram907_leftRows.map Grid.ofRows
private theorem box27686_24_gram907_left_eq : splitChild? row27686Orientation.signs box27686_24_gram893_right 0 0 1 7 (-94769787918477) false = box27686_24_gram907_left := by decide +kernel

private def box27686_24_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram893_right 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram907_right : Option (Grid 12) := box27686_24_gram907_rightRows.map Grid.ofRows
private theorem box27686_24_gram907_right_eq : splitChild? row27686Orientation.signs box27686_24_gram893_right 0 0 1 7 (-94769787918477) true = box27686_24_gram907_right := by decide +kernel

private theorem box27686_24_gram908_run : box27686_24_gram907_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram907_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram907_left

private def box27686_24_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram907_left 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram908_left : Option (Grid 12) := box27686_24_gram908_leftRows.map Grid.ofRows
private theorem box27686_24_gram908_left_eq : splitChild? row27686Orientation.signs box27686_24_gram907_left 0 0 1 10 (49315370295797) false = box27686_24_gram908_left := by decide +kernel

private def box27686_24_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram907_left 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram908_right : Option (Grid 12) := box27686_24_gram908_rightRows.map Grid.ofRows
private theorem box27686_24_gram908_right_eq : splitChild? row27686Orientation.signs box27686_24_gram907_left 0 0 1 10 (49315370295797) true = box27686_24_gram908_right := by decide +kernel

private def box27686_24_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram908_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_24_gram909_run0 : Option (Grid 12) := box27686_24_gram909_run0Rows.map Grid.ofRows
private theorem box27686_24_gram909_run0_eq : (box27686_24_gram908_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_24_gram909_run0 := by decide +kernel

private theorem box27686_24_gram909_run : box27686_24_gram908_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_24_gram909_run0 :=
  box27686_24_gram909_run0_eq

private def box27686_24_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram909_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram909_left : Option (Grid 12) := box27686_24_gram909_leftRows.map Grid.ofRows
private theorem box27686_24_gram909_left_eq : splitChild? row27686Orientation.signs box27686_24_gram909_run0 0 0 3 7 (54727129396237) false = box27686_24_gram909_left := by decide +kernel

private def box27686_24_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram909_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram909_right : Option (Grid 12) := box27686_24_gram909_rightRows.map Grid.ofRows
private theorem box27686_24_gram909_right_eq : splitChild? row27686Orientation.signs box27686_24_gram909_run0 0 0 3 7 (54727129396237) true = box27686_24_gram909_right := by decide +kernel

private theorem box27686_24_gram910_run : box27686_24_gram909_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram909_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram909_left

private def box27686_24_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram909_left 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram910_left : Option (Grid 12) := box27686_24_gram910_leftRows.map Grid.ofRows
private theorem box27686_24_gram910_left_eq : splitChild? row27686Orientation.signs box27686_24_gram909_left 0 0 1 7 (-106133392324147) false = box27686_24_gram910_left := by decide +kernel

private def box27686_24_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram909_left 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram910_right : Option (Grid 12) := box27686_24_gram910_rightRows.map Grid.ofRows
private theorem box27686_24_gram910_right_eq : splitChild? row27686Orientation.signs box27686_24_gram909_left 0 0 1 7 (-106133392324147) true = box27686_24_gram910_right := by decide +kernel

private def box27686_24_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram910_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_24_gram911_run0 : Option (Grid 12) := box27686_24_gram911_run0Rows.map Grid.ofRows
private theorem box27686_24_gram911_run0_eq : (box27686_24_gram910_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_24_gram911_run0 := by decide +kernel

private theorem box27686_24_gram911_run : box27686_24_gram910_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_24_gram911_run0 :=
  box27686_24_gram911_run0_eq

def box27686_24_gram911 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_24_gram911_checked : box27686_24_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram911_run (by decide +kernel)

private def box27686_24_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram910_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371))).map Grid.toRows)
private def box27686_24_gram912_run0 : Option (Grid 12) := box27686_24_gram912_run0Rows.map Grid.ofRows
private theorem box27686_24_gram912_run0_eq : (box27686_24_gram910_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371)) = box27686_24_gram912_run0 := by decide +kernel

private theorem box27686_24_gram912_run : box27686_24_gram910_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371) = box27686_24_gram912_run0 :=
  box27686_24_gram912_run0_eq

def box27686_24_gram912 : Tree 12 := .close 10 0x849384a19871974184a787a39143a471a3714371
private theorem box27686_24_gram912_checked : box27686_24_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram912_run (by decide +kernel)

def box27686_24_gram910 : Tree 12 := .split 0 0x0 1 7 (-106133392324147) box27686_24_gram911 box27686_24_gram912
private theorem box27686_24_gram910_checked : box27686_24_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram909_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram910_run box27686_24_gram910_left_eq box27686_24_gram910_right_eq box27686_24_gram911_checked box27686_24_gram912_checked

private def box27686_24_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram909_right.bind (run row27686Orientation.signs 8 0xa32121303210a2512130321091733271))).map Grid.toRows)
private def box27686_24_gram913_run0 : Option (Grid 12) := box27686_24_gram913_run0Rows.map Grid.ofRows
private theorem box27686_24_gram913_run0_eq : (box27686_24_gram909_right.bind (run row27686Orientation.signs 8 0xa32121303210a2512130321091733271)) = box27686_24_gram913_run0 := by decide +kernel

private theorem box27686_24_gram913_run : box27686_24_gram909_right.bind (run row27686Orientation.signs 8 0xa32121303210a2512130321091733271) = box27686_24_gram913_run0 :=
  box27686_24_gram913_run0_eq

private def box27686_24_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram913_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram913_left : Option (Grid 12) := box27686_24_gram913_leftRows.map Grid.ofRows
private theorem box27686_24_gram913_left_eq : splitChild? row27686Orientation.signs box27686_24_gram913_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram913_left := by decide +kernel

private def box27686_24_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram913_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram913_right : Option (Grid 12) := box27686_24_gram913_rightRows.map Grid.ofRows
private theorem box27686_24_gram913_right_eq : splitChild? row27686Orientation.signs box27686_24_gram913_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram913_right := by decide +kernel

private def box27686_24_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram913_left.bind (run row27686Orientation.signs 18 0x987387a19841843184a09870974084a787a3a083a0738073a471a3714371974187317031))).map Grid.toRows)
private def box27686_24_gram914_run0 : Option (Grid 12) := box27686_24_gram914_run0Rows.map Grid.ofRows
private theorem box27686_24_gram914_run0_eq : (box27686_24_gram913_left.bind (run row27686Orientation.signs 18 0x987387a19841843184a09870974084a787a3a083a0738073a471a3714371974187317031)) = box27686_24_gram914_run0 := by decide +kernel

private theorem box27686_24_gram914_run : box27686_24_gram913_left.bind (run row27686Orientation.signs 18 0x987387a19841843184a09870974084a787a3a083a0738073a471a3714371974187317031) = box27686_24_gram914_run0 :=
  box27686_24_gram914_run0_eq

def box27686_24_gram914 : Tree 12 := .close 18 0x987387a19841843184a09870974084a787a3a083a0738073a471a3714371974187317031
private theorem box27686_24_gram914_checked : box27686_24_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram913_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram914_run (by decide +kernel)

private def box27686_24_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram913_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371))).map Grid.toRows)
private def box27686_24_gram915_run0 : Option (Grid 12) := box27686_24_gram915_run0Rows.map Grid.ofRows
private theorem box27686_24_gram915_run0_eq : (box27686_24_gram913_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371)) = box27686_24_gram915_run0 := by decide +kernel

private theorem box27686_24_gram915_run : box27686_24_gram913_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371) = box27686_24_gram915_run0 :=
  box27686_24_gram915_run0_eq

def box27686_24_gram915 : Tree 12 := .close 10 0xa9839871a9419741a34187a39143a471a3714371
private theorem box27686_24_gram915_checked : box27686_24_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram913_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram915_run (by decide +kernel)

def box27686_24_gram913 : Tree 12 := .split 8 0xa32121303210a2512130321091733271 1 7 (-106133392324147) box27686_24_gram914 box27686_24_gram915
private theorem box27686_24_gram913_checked : box27686_24_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram909_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram913_run box27686_24_gram913_left_eq box27686_24_gram913_right_eq box27686_24_gram914_checked box27686_24_gram915_checked

def box27686_24_gram909 : Tree 12 := .split 2 0xa341a471 3 7 (54727129396237) box27686_24_gram910 box27686_24_gram913
private theorem box27686_24_gram909_checked : box27686_24_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram908_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram909_run box27686_24_gram909_left_eq box27686_24_gram909_right_eq box27686_24_gram910_checked box27686_24_gram913_checked

private def box27686_24_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram908_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_24_gram916_run0 : Option (Grid 12) := box27686_24_gram916_run0Rows.map Grid.ofRows
private theorem box27686_24_gram916_run0_eq : (box27686_24_gram908_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_24_gram916_run0 := by decide +kernel

private theorem box27686_24_gram916_run : box27686_24_gram908_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_24_gram916_run0 :=
  box27686_24_gram916_run0_eq

private def box27686_24_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram916_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram916_left : Option (Grid 12) := box27686_24_gram916_leftRows.map Grid.ofRows
private theorem box27686_24_gram916_left_eq : splitChild? row27686Orientation.signs box27686_24_gram916_run0 0 0 3 7 (54727129396237) false = box27686_24_gram916_left := by decide +kernel

private def box27686_24_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram916_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram916_right : Option (Grid 12) := box27686_24_gram916_rightRows.map Grid.ofRows
private theorem box27686_24_gram916_right_eq : splitChild? row27686Orientation.signs box27686_24_gram916_run0 0 0 3 7 (54727129396237) true = box27686_24_gram916_right := by decide +kernel

private def box27686_24_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram916_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_24_gram917_run0 : Option (Grid 12) := box27686_24_gram917_run0Rows.map Grid.ofRows
private theorem box27686_24_gram917_run0_eq : (box27686_24_gram916_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_24_gram917_run0 := by decide +kernel

private theorem box27686_24_gram917_run : box27686_24_gram916_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_24_gram917_run0 :=
  box27686_24_gram917_run0_eq

private def box27686_24_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram917_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram917_left : Option (Grid 12) := box27686_24_gram917_leftRows.map Grid.ofRows
private theorem box27686_24_gram917_left_eq : splitChild? row27686Orientation.signs box27686_24_gram917_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram917_left := by decide +kernel

private def box27686_24_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram917_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram917_right : Option (Grid 12) := box27686_24_gram917_rightRows.map Grid.ofRows
private theorem box27686_24_gram917_right_eq : splitChild? row27686Orientation.signs box27686_24_gram917_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram917_right := by decide +kernel

private def box27686_24_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram917_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_24_gram918_run0 : Option (Grid 12) := box27686_24_gram918_run0Rows.map Grid.ofRows
private theorem box27686_24_gram918_run0_eq : (box27686_24_gram917_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_24_gram918_run0 := by decide +kernel

private theorem box27686_24_gram918_run : box27686_24_gram917_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_24_gram918_run0 :=
  box27686_24_gram918_run0_eq

def box27686_24_gram918 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_24_gram918_checked : box27686_24_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram917_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram918_run (by decide +kernel)

private def box27686_24_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram917_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371))).map Grid.toRows)
private def box27686_24_gram919_run0 : Option (Grid 12) := box27686_24_gram919_run0Rows.map Grid.ofRows
private theorem box27686_24_gram919_run0_eq : (box27686_24_gram917_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371)) = box27686_24_gram919_run0 := by decide +kernel

private theorem box27686_24_gram919_run : box27686_24_gram917_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371) = box27686_24_gram919_run0 :=
  box27686_24_gram919_run0_eq

def box27686_24_gram919 : Tree 12 := .close 11 0x419391839873817387a19871974187a39143a3714371
private theorem box27686_24_gram919_checked : box27686_24_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram917_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram919_run (by decide +kernel)

def box27686_24_gram917 : Tree 12 := .split 1 0x9173 1 7 (-106133392324147) box27686_24_gram918 box27686_24_gram919
private theorem box27686_24_gram917_checked : box27686_24_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram916_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram917_run box27686_24_gram917_left_eq box27686_24_gram917_right_eq box27686_24_gram918_checked box27686_24_gram919_checked

private def box27686_24_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram916_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_24_gram920_run0 : Option (Grid 12) := box27686_24_gram920_run0Rows.map Grid.ofRows
private theorem box27686_24_gram920_run0_eq : (box27686_24_gram916_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_24_gram920_run0 := by decide +kernel

private theorem box27686_24_gram920_run : box27686_24_gram916_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_24_gram920_run0 :=
  box27686_24_gram920_run0_eq

private def box27686_24_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram920_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram920_left : Option (Grid 12) := box27686_24_gram920_leftRows.map Grid.ofRows
private theorem box27686_24_gram920_left_eq : splitChild? row27686Orientation.signs box27686_24_gram920_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram920_left := by decide +kernel

private def box27686_24_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram920_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram920_right : Option (Grid 12) := box27686_24_gram920_rightRows.map Grid.ofRows
private theorem box27686_24_gram920_right_eq : splitChild? row27686Orientation.signs box27686_24_gram920_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram920_right := by decide +kernel

private def box27686_24_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram920_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_24_gram921_run0 : Option (Grid 12) := box27686_24_gram921_run0Rows.map Grid.ofRows
private theorem box27686_24_gram921_run0_eq : (box27686_24_gram920_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_24_gram921_run0 := by decide +kernel

private theorem box27686_24_gram921_run : box27686_24_gram920_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_24_gram921_run0 :=
  box27686_24_gram921_run0_eq

def box27686_24_gram921 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_24_gram921_checked : box27686_24_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram920_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram921_run (by decide +kernel)

private def box27686_24_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram920_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371))).map Grid.toRows)
private def box27686_24_gram922_run0 : Option (Grid 12) := box27686_24_gram922_run0Rows.map Grid.ofRows
private theorem box27686_24_gram922_run0_eq : (box27686_24_gram920_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371)) = box27686_24_gram922_run0 := by decide +kernel

private theorem box27686_24_gram922_run : box27686_24_gram920_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371) = box27686_24_gram922_run0 :=
  box27686_24_gram922_run0_eq

def box27686_24_gram922 : Tree 12 := .close 11 0x419391839873817387a19871974187a39143a3714371
private theorem box27686_24_gram922_checked : box27686_24_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram920_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram922_run (by decide +kernel)

def box27686_24_gram920 : Tree 12 := .split 1 0x9173 1 7 (-106133392324147) box27686_24_gram921 box27686_24_gram922
private theorem box27686_24_gram920_checked : box27686_24_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram916_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram920_run box27686_24_gram920_left_eq box27686_24_gram920_right_eq box27686_24_gram921_checked box27686_24_gram922_checked

def box27686_24_gram916 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (54727129396237) box27686_24_gram917 box27686_24_gram920
private theorem box27686_24_gram916_checked : box27686_24_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram916_run box27686_24_gram916_left_eq box27686_24_gram916_right_eq box27686_24_gram917_checked box27686_24_gram920_checked

def box27686_24_gram908 : Tree 12 := .split 0 0x0 1 10 (49315370295797) box27686_24_gram909 box27686_24_gram916
private theorem box27686_24_gram908_checked : box27686_24_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram907_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram908_run box27686_24_gram908_left_eq box27686_24_gram908_right_eq box27686_24_gram909_checked box27686_24_gram916_checked

private def box27686_24_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram907_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_24_gram923_run0 : Option (Grid 12) := box27686_24_gram923_run0Rows.map Grid.ofRows
private theorem box27686_24_gram923_run0_eq : (box27686_24_gram907_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_24_gram923_run0 := by decide +kernel

private theorem box27686_24_gram923_run : box27686_24_gram907_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_24_gram923_run0 :=
  box27686_24_gram923_run0_eq

private def box27686_24_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram923_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram923_left : Option (Grid 12) := box27686_24_gram923_leftRows.map Grid.ofRows
private theorem box27686_24_gram923_left_eq : splitChild? row27686Orientation.signs box27686_24_gram923_run0 0 0 1 10 (49315370295797) false = box27686_24_gram923_left := by decide +kernel

private def box27686_24_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram923_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram923_right : Option (Grid 12) := box27686_24_gram923_rightRows.map Grid.ofRows
private theorem box27686_24_gram923_right_eq : splitChild? row27686Orientation.signs box27686_24_gram923_run0 0 0 1 10 (49315370295797) true = box27686_24_gram923_right := by decide +kernel

private def box27686_24_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram923_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_24_gram924_run0 : Option (Grid 12) := box27686_24_gram924_run0Rows.map Grid.ofRows
private theorem box27686_24_gram924_run0_eq : (box27686_24_gram923_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_24_gram924_run0 := by decide +kernel

private theorem box27686_24_gram924_run : box27686_24_gram923_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_24_gram924_run0 :=
  box27686_24_gram924_run0_eq

def box27686_24_gram924 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_24_gram924_checked : box27686_24_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram923_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram924_run (by decide +kernel)

private def box27686_24_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram923_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_24_gram925_run0 : Option (Grid 12) := box27686_24_gram925_run0Rows.map Grid.ofRows
private theorem box27686_24_gram925_run0_eq : (box27686_24_gram923_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram925_run0 := by decide +kernel

private theorem box27686_24_gram925_run : box27686_24_gram923_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram925_run0 :=
  box27686_24_gram925_run0_eq

private def box27686_24_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram925_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram925_left : Option (Grid 12) := box27686_24_gram925_leftRows.map Grid.ofRows
private theorem box27686_24_gram925_left_eq : splitChild? row27686Orientation.signs box27686_24_gram925_run0 0 0 3 7 (54727129396237) false = box27686_24_gram925_left := by decide +kernel

private def box27686_24_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram925_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram925_right : Option (Grid 12) := box27686_24_gram925_rightRows.map Grid.ofRows
private theorem box27686_24_gram925_right_eq : splitChild? row27686Orientation.signs box27686_24_gram925_run0 0 0 3 7 (54727129396237) true = box27686_24_gram925_right := by decide +kernel

private def box27686_24_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram925_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram926_run0 : Option (Grid 12) := box27686_24_gram926_run0Rows.map Grid.ofRows
private theorem box27686_24_gram926_run0_eq : (box27686_24_gram925_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031)) = box27686_24_gram926_run0 := by decide +kernel

private theorem box27686_24_gram926_run : box27686_24_gram925_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031) = box27686_24_gram926_run0 :=
  box27686_24_gram926_run0_eq

def box27686_24_gram926 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a3717031
private theorem box27686_24_gram926_checked : box27686_24_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram925_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram926_run (by decide +kernel)

private def box27686_24_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram925_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_24_gram927_run0 : Option (Grid 12) := box27686_24_gram927_run0Rows.map Grid.ofRows
private theorem box27686_24_gram927_run0_eq : (box27686_24_gram925_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371)) = box27686_24_gram927_run0 := by decide +kernel

private theorem box27686_24_gram927_run : box27686_24_gram925_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371) = box27686_24_gram927_run0 :=
  box27686_24_gram927_run0_eq

def box27686_24_gram927 : Tree 12 := .close 8 0x81748490983084a7807387a187a3a371
private theorem box27686_24_gram927_checked : box27686_24_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram925_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram927_run (by decide +kernel)

def box27686_24_gram925 : Tree 12 := .split 1 0xa471 3 7 (54727129396237) box27686_24_gram926 box27686_24_gram927
private theorem box27686_24_gram925_checked : box27686_24_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram923_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram925_run box27686_24_gram925_left_eq box27686_24_gram925_right_eq box27686_24_gram926_checked box27686_24_gram927_checked

def box27686_24_gram923 : Tree 12 := .split 2 0x84717031 1 10 (49315370295797) box27686_24_gram924 box27686_24_gram925
private theorem box27686_24_gram923_checked : box27686_24_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram907_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram923_run box27686_24_gram923_left_eq box27686_24_gram923_right_eq box27686_24_gram924_checked box27686_24_gram925_checked

def box27686_24_gram907 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram908 box27686_24_gram923
private theorem box27686_24_gram907_checked : box27686_24_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram893_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram907_run box27686_24_gram907_left_eq box27686_24_gram907_right_eq box27686_24_gram908_checked box27686_24_gram923_checked

def box27686_24_gram893 : Tree 12 := .split 0 0x0 3 7 (42905690736319) box27686_24_gram894 box27686_24_gram907
theorem box27686_24_gram893_checked : box27686_24_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram892_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram893_run box27686_24_gram893_left_eq box27686_24_gram893_right_eq box27686_24_gram894_checked box27686_24_gram907_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
