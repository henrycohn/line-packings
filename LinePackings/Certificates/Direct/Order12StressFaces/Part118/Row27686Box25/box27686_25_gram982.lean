module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram982_run : box27686_25_gram946_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram946_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram946_right

private def box27686_25_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram946_right 0 0 3 7 (43297677224781) false).map Grid.toRows)
private def box27686_25_gram982_left : Option (Grid 12) := box27686_25_gram982_leftRows.map Grid.ofRows
private theorem box27686_25_gram982_left_eq : splitChild? row27686Orientation.signs box27686_25_gram946_right 0 0 3 7 (43297677224781) false = box27686_25_gram982_left := by decide +kernel

private def box27686_25_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram946_right 0 0 3 7 (43297677224781) true).map Grid.toRows)
private def box27686_25_gram982_right : Option (Grid 12) := box27686_25_gram982_rightRows.map Grid.ofRows
private theorem box27686_25_gram982_right_eq : splitChild? row27686Orientation.signs box27686_25_gram946_right 0 0 3 7 (43297677224781) true = box27686_25_gram982_right := by decide +kernel

private theorem box27686_25_gram983_run : box27686_25_gram982_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram982_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram982_left

private def box27686_25_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram982_left 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram983_left : Option (Grid 12) := box27686_25_gram983_leftRows.map Grid.ofRows
private theorem box27686_25_gram983_left_eq : splitChild? row27686Orientation.signs box27686_25_gram982_left 0 0 1 10 (95180821442663) false = box27686_25_gram983_left := by decide +kernel

private def box27686_25_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram982_left 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram983_right : Option (Grid 12) := box27686_25_gram983_rightRows.map Grid.ofRows
private theorem box27686_25_gram983_right_eq : splitChild? row27686Orientation.signs box27686_25_gram982_left 0 0 1 10 (95180821442663) true = box27686_25_gram983_right := by decide +kernel

private theorem box27686_25_gram984_run : box27686_25_gram983_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram983_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram983_left

private def box27686_25_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram983_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram984_left : Option (Grid 12) := box27686_25_gram984_leftRows.map Grid.ofRows
private theorem box27686_25_gram984_left_eq : splitChild? row27686Orientation.signs box27686_25_gram983_left 0 0 1 7 (-95180821442664) false = box27686_25_gram984_left := by decide +kernel

private def box27686_25_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram983_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram984_right : Option (Grid 12) := box27686_25_gram984_rightRows.map Grid.ofRows
private theorem box27686_25_gram984_right_eq : splitChild? row27686Orientation.signs box27686_25_gram983_left 0 0 1 7 (-95180821442664) true = box27686_25_gram984_right := by decide +kernel

private def box27686_25_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram984_left.bind (run row27686Orientation.signs 16 0x917497839180984084a7807387a187a3a341403184934371435154a1a4717031))).map Grid.toRows)
private def box27686_25_gram985_run0 : Option (Grid 12) := box27686_25_gram985_run0Rows.map Grid.ofRows
private theorem box27686_25_gram985_run0_eq : (box27686_25_gram984_left.bind (run row27686Orientation.signs 16 0x917497839180984084a7807387a187a3a341403184934371435154a1a4717031)) = box27686_25_gram985_run0 := by decide +kernel

private theorem box27686_25_gram985_run : box27686_25_gram984_left.bind (run row27686Orientation.signs 16 0x917497839180984084a7807387a187a3a341403184934371435154a1a4717031) = box27686_25_gram985_run0 :=
  box27686_25_gram985_run0_eq

def box27686_25_gram985 : Tree 12 := .close 16 0x917497839180984084a7807387a187a3a341403184934371435154a1a4717031
private theorem box27686_25_gram985_checked : box27686_25_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram984_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram985_run (by decide +kernel)

private def box27686_25_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram984_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram986_run0 : Option (Grid 12) := box27686_25_gram986_run0Rows.map Grid.ofRows
private theorem box27686_25_gram986_run0_eq : (box27686_25_gram984_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_25_gram986_run0 := by decide +kernel

private theorem box27686_25_gram986_run : box27686_25_gram984_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_25_gram986_run0 :=
  box27686_25_gram986_run0_eq

private def box27686_25_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram986_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram986_left : Option (Grid 12) := box27686_25_gram986_leftRows.map Grid.ofRows
private theorem box27686_25_gram986_left_eq : splitChild? row27686Orientation.signs box27686_25_gram986_run0 0 0 3 7 (31491043460220) false = box27686_25_gram986_left := by decide +kernel

private def box27686_25_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram986_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram986_right : Option (Grid 12) := box27686_25_gram986_rightRows.map Grid.ofRows
private theorem box27686_25_gram986_right_eq : splitChild? row27686Orientation.signs box27686_25_gram986_run0 0 0 3 7 (31491043460220) true = box27686_25_gram986_right := by decide +kernel

private def box27686_25_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram986_left.bind (run row27686Orientation.signs 26 0xa981a97197318190918098107194917497839173807387a18091981091749783817398108073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_25_gram987_run0 : Option (Grid 12) := box27686_25_gram987_run0Rows.map Grid.ofRows
private theorem box27686_25_gram987_run0_eq : (box27686_25_gram986_left.bind (run row27686Orientation.signs 26 0xa981a97197318190918098107194917497839173807387a18091981091749783817398108073914387a14371437587a3a3717031)) = box27686_25_gram987_run0 := by decide +kernel

private theorem box27686_25_gram987_run : box27686_25_gram986_left.bind (run row27686Orientation.signs 26 0xa981a97197318190918098107194917497839173807387a18091981091749783817398108073914387a14371437587a3a3717031) = box27686_25_gram987_run0 :=
  box27686_25_gram987_run0_eq

def box27686_25_gram987 : Tree 12 := .close 26 0xa981a97197318190918098107194917497839173807387a18091981091749783817398108073914387a14371437587a3a3717031
private theorem box27686_25_gram987_checked : box27686_25_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram986_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram987_run (by decide +kernel)

private def box27686_25_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram986_right.bind (run row27686Orientation.signs 19 0x7193978387a1819098109174978387a1984084738173807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_25_gram988_run0 : Option (Grid 12) := box27686_25_gram988_run0Rows.map Grid.ofRows
private theorem box27686_25_gram988_run0_eq : (box27686_25_gram986_right.bind (run row27686Orientation.signs 19 0x7193978387a1819098109174978387a1984084738173807387a1403187a38493a37143717031)) = box27686_25_gram988_run0 := by decide +kernel

private theorem box27686_25_gram988_run : box27686_25_gram986_right.bind (run row27686Orientation.signs 19 0x7193978387a1819098109174978387a1984084738173807387a1403187a38493a37143717031) = box27686_25_gram988_run0 :=
  box27686_25_gram988_run0_eq

def box27686_25_gram988 : Tree 12 := .close 19 0x7193978387a1819098109174978387a1984084738173807387a1403187a38493a37143717031
private theorem box27686_25_gram988_checked : box27686_25_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram986_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram988_run (by decide +kernel)

def box27686_25_gram986 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (31491043460220) box27686_25_gram987 box27686_25_gram988
private theorem box27686_25_gram986_checked : box27686_25_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram984_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram986_run box27686_25_gram986_left_eq box27686_25_gram986_right_eq box27686_25_gram987_checked box27686_25_gram988_checked

def box27686_25_gram984 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram985 box27686_25_gram986
private theorem box27686_25_gram984_checked : box27686_25_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram983_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram984_run box27686_25_gram984_left_eq box27686_25_gram984_right_eq box27686_25_gram985_checked box27686_25_gram986_checked

private def box27686_25_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram983_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_25_gram989_run0 : Option (Grid 12) := box27686_25_gram989_run0Rows.map Grid.ofRows
private theorem box27686_25_gram989_run0_eq : (box27686_25_gram983_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_25_gram989_run0 := by decide +kernel

private theorem box27686_25_gram989_run : box27686_25_gram983_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_25_gram989_run0 :=
  box27686_25_gram989_run0_eq

private def box27686_25_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram989_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram989_left : Option (Grid 12) := box27686_25_gram989_leftRows.map Grid.ofRows
private theorem box27686_25_gram989_left_eq : splitChild? row27686Orientation.signs box27686_25_gram989_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram989_left := by decide +kernel

private def box27686_25_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram989_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram989_right : Option (Grid 12) := box27686_25_gram989_rightRows.map Grid.ofRows
private theorem box27686_25_gram989_right_eq : splitChild? row27686Orientation.signs box27686_25_gram989_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram989_right := by decide +kernel

private def box27686_25_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram989_left.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471))).map Grid.toRows)
private def box27686_25_gram990_run0 : Option (Grid 12) := box27686_25_gram990_run0Rows.map Grid.ofRows
private theorem box27686_25_gram990_run0_eq : (box27686_25_gram989_left.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471)) = box27686_25_gram990_run0 := by decide +kernel

private theorem box27686_25_gram990_run : box27686_25_gram989_left.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471) = box27686_25_gram990_run0 :=
  box27686_25_gram990_run0_eq

private def box27686_25_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram990_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram990_left : Option (Grid 12) := box27686_25_gram990_leftRows.map Grid.ofRows
private theorem box27686_25_gram990_left_eq : splitChild? row27686Orientation.signs box27686_25_gram990_run0 0 0 3 7 (31491043460220) false = box27686_25_gram990_left := by decide +kernel

private def box27686_25_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram990_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram990_right : Option (Grid 12) := box27686_25_gram990_rightRows.map Grid.ofRows
private theorem box27686_25_gram990_right_eq : splitChild? row27686Orientation.signs box27686_25_gram990_run0 0 0 3 7 (31491043460220) true = box27686_25_gram990_right := by decide +kernel

private def box27686_25_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram990_left.bind (run row27686Orientation.signs 15 0x98408430849380739871974087a39741a341403191735073914343717031))).map Grid.toRows)
private def box27686_25_gram991_run0 : Option (Grid 12) := box27686_25_gram991_run0Rows.map Grid.ofRows
private theorem box27686_25_gram991_run0_eq : (box27686_25_gram990_left.bind (run row27686Orientation.signs 15 0x98408430849380739871974087a39741a341403191735073914343717031)) = box27686_25_gram991_run0 := by decide +kernel

private theorem box27686_25_gram991_run : box27686_25_gram990_left.bind (run row27686Orientation.signs 15 0x98408430849380739871974087a39741a341403191735073914343717031) = box27686_25_gram991_run0 :=
  box27686_25_gram991_run0_eq

private def box27686_25_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram991_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram991_left : Option (Grid 12) := box27686_25_gram991_leftRows.map Grid.ofRows
private theorem box27686_25_gram991_left_eq : splitChild? row27686Orientation.signs box27686_25_gram991_run0 0 0 1 10 (106521794291261) false = box27686_25_gram991_left := by decide +kernel

private def box27686_25_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram991_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram991_right : Option (Grid 12) := box27686_25_gram991_rightRows.map Grid.ofRows
private theorem box27686_25_gram991_right_eq : splitChild? row27686Orientation.signs box27686_25_gram991_run0 0 0 1 10 (106521794291261) true = box27686_25_gram991_right := by decide +kernel

private def box27686_25_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram991_left.bind (run row27686Orientation.signs 16 0xa094a9839873a0738741a3418490981084a5917497838573807387a154a1a471))).map Grid.toRows)
private def box27686_25_gram992_run0 : Option (Grid 12) := box27686_25_gram992_run0Rows.map Grid.ofRows
private theorem box27686_25_gram992_run0_eq : (box27686_25_gram991_left.bind (run row27686Orientation.signs 16 0xa094a9839873a0738741a3418490981084a5917497838573807387a154a1a471)) = box27686_25_gram992_run0 := by decide +kernel

private theorem box27686_25_gram992_run : box27686_25_gram991_left.bind (run row27686Orientation.signs 16 0xa094a9839873a0738741a3418490981084a5917497838573807387a154a1a471) = box27686_25_gram992_run0 :=
  box27686_25_gram992_run0_eq

def box27686_25_gram992 : Tree 12 := .close 16 0xa094a9839873a0738741a3418490981084a5917497838573807387a154a1a471
private theorem box27686_25_gram992_checked : box27686_25_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram991_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram992_run (by decide +kernel)

private def box27686_25_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram991_right.bind (run row27686Orientation.signs 25 0xa194a9839873917397a1a3419731a490918091a49174a98397838073a34198a0a940984084a787a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram993_run0 : Option (Grid 12) := box27686_25_gram993_run0Rows.map Grid.ofRows
private theorem box27686_25_gram993_run0_eq : (box27686_25_gram991_right.bind (run row27686Orientation.signs 25 0xa194a9839873917397a1a3419731a490918091a49174a98397838073a34198a0a940984084a787a3a983a073a471a051a341)) = box27686_25_gram993_run0 := by decide +kernel

private theorem box27686_25_gram993_run : box27686_25_gram991_right.bind (run row27686Orientation.signs 25 0xa194a9839873917397a1a3419731a490918091a49174a98397838073a34198a0a940984084a787a3a983a073a471a051a341) = box27686_25_gram993_run0 :=
  box27686_25_gram993_run0_eq

def box27686_25_gram993 : Tree 12 := .close 25 0xa194a9839873917397a1a3419731a490918091a49174a98397838073a34198a0a940984084a787a3a983a073a471a051a341
private theorem box27686_25_gram993_checked : box27686_25_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram991_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram993_run (by decide +kernel)

def box27686_25_gram991 : Tree 12 := .split 15 0x98408430849380739871974087a39741a341403191735073914343717031 1 10 (106521794291261) box27686_25_gram992 box27686_25_gram993
private theorem box27686_25_gram991_checked : box27686_25_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram990_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram991_run box27686_25_gram991_left_eq box27686_25_gram991_right_eq box27686_25_gram992_checked box27686_25_gram993_checked

private def box27686_25_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram990_right.bind (run row27686Orientation.signs 24 0x91749783917387a18193978398739180981091749783807387a19870974087a38073a3419731403187a3914343717031))).map Grid.toRows)
private def box27686_25_gram994_run0 : Option (Grid 12) := box27686_25_gram994_run0Rows.map Grid.ofRows
private theorem box27686_25_gram994_run0_eq : (box27686_25_gram990_right.bind (run row27686Orientation.signs 24 0x91749783917387a18193978398739180981091749783807387a19870974087a38073a3419731403187a3914343717031)) = box27686_25_gram994_run0 := by decide +kernel

private theorem box27686_25_gram994_run : box27686_25_gram990_right.bind (run row27686Orientation.signs 24 0x91749783917387a18193978398739180981091749783807387a19870974087a38073a3419731403187a3914343717031) = box27686_25_gram994_run0 :=
  box27686_25_gram994_run0_eq

def box27686_25_gram994 : Tree 12 := .close 24 0x91749783917387a18193978398739180981091749783807387a19870974087a38073a3419731403187a3914343717031
private theorem box27686_25_gram994_checked : box27686_25_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram990_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram994_run (by decide +kernel)

def box27686_25_gram990 : Tree 12 := .split 6 0xa3414371435175a154a1a471 3 7 (31491043460220) box27686_25_gram991 box27686_25_gram994
private theorem box27686_25_gram990_checked : box27686_25_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram989_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram990_run box27686_25_gram990_left_eq box27686_25_gram990_right_eq box27686_25_gram991_checked box27686_25_gram994_checked

private def box27686_25_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram989_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram995_run0 : Option (Grid 12) := box27686_25_gram995_run0Rows.map Grid.ofRows
private theorem box27686_25_gram995_run0_eq : (box27686_25_gram989_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_25_gram995_run0 := by decide +kernel

private theorem box27686_25_gram995_run : box27686_25_gram989_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_25_gram995_run0 :=
  box27686_25_gram995_run0_eq

private def box27686_25_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram995_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram995_left : Option (Grid 12) := box27686_25_gram995_leftRows.map Grid.ofRows
private theorem box27686_25_gram995_left_eq : splitChild? row27686Orientation.signs box27686_25_gram995_run0 0 0 3 7 (31491043460220) false = box27686_25_gram995_left := by decide +kernel

private def box27686_25_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram995_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram995_right : Option (Grid 12) := box27686_25_gram995_rightRows.map Grid.ofRows
private theorem box27686_25_gram995_right_eq : splitChild? row27686Orientation.signs box27686_25_gram995_run0 0 0 3 7 (31491043460220) true = box27686_25_gram995_right := by decide +kernel

private def box27686_25_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram995_left.bind (run row27686Orientation.signs 6 0x403187a39143a37143717031))).map Grid.toRows)
private def box27686_25_gram996_run0 : Option (Grid 12) := box27686_25_gram996_run0Rows.map Grid.ofRows
private theorem box27686_25_gram996_run0_eq : (box27686_25_gram995_left.bind (run row27686Orientation.signs 6 0x403187a39143a37143717031)) = box27686_25_gram996_run0 := by decide +kernel

private theorem box27686_25_gram996_run : box27686_25_gram995_left.bind (run row27686Orientation.signs 6 0x403187a39143a37143717031) = box27686_25_gram996_run0 :=
  box27686_25_gram996_run0_eq

private def box27686_25_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram996_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram996_left : Option (Grid 12) := box27686_25_gram996_leftRows.map Grid.ofRows
private theorem box27686_25_gram996_left_eq : splitChild? row27686Orientation.signs box27686_25_gram996_run0 0 0 1 10 (106521794291261) false = box27686_25_gram996_left := by decide +kernel

private def box27686_25_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram996_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram996_right : Option (Grid 12) := box27686_25_gram996_rightRows.map Grid.ofRows
private theorem box27686_25_gram996_right_eq : splitChild? row27686Orientation.signs box27686_25_gram996_run0 0 0 1 10 (106521794291261) true = box27686_25_gram996_right := by decide +kernel

private def box27686_25_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram996_left.bind (run row27686Orientation.signs 23 0x981091749783807387a1809181939173981091749783807387a19810917497838173807387a198108173807387a1))).map Grid.toRows)
private def box27686_25_gram997_run0 : Option (Grid 12) := box27686_25_gram997_run0Rows.map Grid.ofRows
private theorem box27686_25_gram997_run0_eq : (box27686_25_gram996_left.bind (run row27686Orientation.signs 23 0x981091749783807387a1809181939173981091749783807387a19810917497838173807387a198108173807387a1)) = box27686_25_gram997_run0 := by decide +kernel

private theorem box27686_25_gram997_run : box27686_25_gram996_left.bind (run row27686Orientation.signs 23 0x981091749783807387a1809181939173981091749783807387a19810917497838173807387a198108173807387a1) = box27686_25_gram997_run0 :=
  box27686_25_gram997_run0_eq

def box27686_25_gram997 : Tree 12 := .close 23 0x981091749783807387a1809181939173981091749783807387a19810917497838173807387a198108173807387a1
private theorem box27686_25_gram997_checked : box27686_25_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram996_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram997_run (by decide +kernel)

private def box27686_25_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram996_right.bind (run row27686Orientation.signs 12 0x98408493984084939840849398108473807387a185a175a1))).map Grid.toRows)
private def box27686_25_gram998_run0 : Option (Grid 12) := box27686_25_gram998_run0Rows.map Grid.ofRows
private theorem box27686_25_gram998_run0_eq : (box27686_25_gram996_right.bind (run row27686Orientation.signs 12 0x98408493984084939840849398108473807387a185a175a1)) = box27686_25_gram998_run0 := by decide +kernel

private theorem box27686_25_gram998_run : box27686_25_gram996_right.bind (run row27686Orientation.signs 12 0x98408493984084939840849398108473807387a185a175a1) = box27686_25_gram998_run0 :=
  box27686_25_gram998_run0_eq

private def box27686_25_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram998_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram998_left : Option (Grid 12) := box27686_25_gram998_leftRows.map Grid.ofRows
private theorem box27686_25_gram998_left_eq : splitChild? row27686Orientation.signs box27686_25_gram998_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram998_left := by decide +kernel

private def box27686_25_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram998_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram998_right : Option (Grid 12) := box27686_25_gram998_rightRows.map Grid.ofRows
private theorem box27686_25_gram998_right_eq : splitChild? row27686Orientation.signs box27686_25_gram998_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram998_right := by decide +kernel

private def box27686_25_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram998_left.bind (run row27686Orientation.signs 19 0xa094a983a0737051a34150415031403198a0a940a073807375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram999_run0 : Option (Grid 12) := box27686_25_gram999_run0Rows.map Grid.ofRows
private theorem box27686_25_gram999_run0_eq : (box27686_25_gram998_left.bind (run row27686Orientation.signs 19 0xa094a983a0737051a34150415031403198a0a940a073807375a1a4715471a371537143717031)) = box27686_25_gram999_run0 := by decide +kernel

private theorem box27686_25_gram999_run : box27686_25_gram998_left.bind (run row27686Orientation.signs 19 0xa094a983a0737051a34150415031403198a0a940a073807375a1a4715471a371537143717031) = box27686_25_gram999_run0 :=
  box27686_25_gram999_run0_eq

def box27686_25_gram999 : Tree 12 := .close 19 0xa094a983a0737051a34150415031403198a0a940a073807375a1a4715471a371537143717031
private theorem box27686_25_gram999_checked : box27686_25_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram998_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram999_run (by decide +kernel)

private def box27686_25_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram998_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b7818741b398b198b785b794917498a39783b57385735273817387a1b781857187413270a940b1838173a073a0517051874150415031b398b79498a387a390a38493a98381739843847154715371a3414031a940984084a587a384938573a073807387a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1000_run0 : Option (Grid 12) := box27686_25_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1000_run0_eq : (box27686_25_gram998_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b7818741b398b198b785b794917498a39783b57385735273817387a1b781857187413270a940b1838173a073a0517051874150415031b398b79498a387a390a38493a98381739843847154715371a3414031a940984084a587a384938573a073807387a175a154a1a471a371537143717031)) = box27686_25_gram1000_run0 := by decide +kernel

private def box27686_25_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1000_run0.bind (run row27686Orientation.signs 29 0x52b6b573b273b753b7818741b398b198b785b794917498a39783b57385735273817387a1b781857187413270a940b1838173a073a05170518741))).map Grid.toRows)
private def box27686_25_gram1000_run32 : Option (Grid 12) := box27686_25_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1000_run32_eq : (box27686_25_gram1000_run0.bind (run row27686Orientation.signs 29 0x52b6b573b273b753b7818741b398b198b785b794917498a39783b57385735273817387a1b781857187413270a940b1838173a073a05170518741)) = box27686_25_gram1000_run32 := by decide +kernel

private theorem box27686_25_gram1000_run : box27686_25_gram998_right.bind (run row27686Orientation.signs 61 0x52b6b573b273b753b7818741b398b198b785b794917498a39783b57385735273817387a1b781857187413270a940b1838173a073a0517051874150415031b398b79498a387a390a38493a98381739843847154715371a3414031a940984084a587a384938573a073807387a175a154a1a471a371537143717031) = box27686_25_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52b6b573b273b753b7818741b398b198b785b794917498a39783b57385735273817387a1b781857187413270a940b1838173a073a0517051874150415031b398b79498a387a390a38493a98381739843847154715371a3414031a940984084a587a384938573a073807387a175a154a1a471a371537143717031 box27686_25_gram1000_run0_eq (box27686_25_gram1000_run32_eq)

def box27686_25_gram1000 : Tree 12 := .close 61 0x52b6b573b273b753b7818741b398b198b785b794917498a39783b57385735273817387a1b781857187413270a940b1838173a073a0517051874150415031b398b79498a387a390a38493a98381739843847154715371a3414031a940984084a587a384938573a073807387a175a154a1a471a371537143717031
private theorem box27686_25_gram1000_checked : box27686_25_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram998_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1000_run (by decide +kernel)

def box27686_25_gram998 : Tree 12 := .split 12 0x98408493984084939840849398108473807387a185a175a1 1 7 (-83839848594067) box27686_25_gram999 box27686_25_gram1000
private theorem box27686_25_gram998_checked : box27686_25_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram996_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram998_run box27686_25_gram998_left_eq box27686_25_gram998_right_eq box27686_25_gram999_checked box27686_25_gram1000_checked

def box27686_25_gram996 : Tree 12 := .split 6 0x403187a39143a37143717031 1 10 (106521794291261) box27686_25_gram997 box27686_25_gram998
private theorem box27686_25_gram996_checked : box27686_25_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram995_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram996_run box27686_25_gram996_left_eq box27686_25_gram996_right_eq box27686_25_gram997_checked box27686_25_gram998_checked

private def box27686_25_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram995_right.bind (run row27686Orientation.signs 5 0x403187a3a37143717031))).map Grid.toRows)
private def box27686_25_gram1001_run0 : Option (Grid 12) := box27686_25_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1001_run0_eq : (box27686_25_gram995_right.bind (run row27686Orientation.signs 5 0x403187a3a37143717031)) = box27686_25_gram1001_run0 := by decide +kernel

private theorem box27686_25_gram1001_run : box27686_25_gram995_right.bind (run row27686Orientation.signs 5 0x403187a3a37143717031) = box27686_25_gram1001_run0 :=
  box27686_25_gram1001_run0_eq

private def box27686_25_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1001_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1001_left : Option (Grid 12) := box27686_25_gram1001_leftRows.map Grid.ofRows
private theorem box27686_25_gram1001_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1001_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1001_left := by decide +kernel

private def box27686_25_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1001_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1001_right : Option (Grid 12) := box27686_25_gram1001_rightRows.map Grid.ofRows
private theorem box27686_25_gram1001_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1001_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1001_right := by decide +kernel

private def box27686_25_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1001_left.bind (run row27686Orientation.signs 31 0x87318190981091749783807387a1809190319174819397839173984091748493978384a1847198a084a0a940983084a5a9838573a073807387a1a471a371))).map Grid.toRows)
private def box27686_25_gram1002_run0 : Option (Grid 12) := box27686_25_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1002_run0_eq : (box27686_25_gram1001_left.bind (run row27686Orientation.signs 31 0x87318190981091749783807387a1809190319174819397839173984091748493978384a1847198a084a0a940983084a5a9838573a073807387a1a471a371)) = box27686_25_gram1002_run0 := by decide +kernel

private theorem box27686_25_gram1002_run : box27686_25_gram1001_left.bind (run row27686Orientation.signs 31 0x87318190981091749783807387a1809190319174819397839173984091748493978384a1847198a084a0a940983084a5a9838573a073807387a1a471a371) = box27686_25_gram1002_run0 :=
  box27686_25_gram1002_run0_eq

def box27686_25_gram1002 : Tree 12 := .close 31 0x87318190981091749783807387a1809190319174819397839173984091748493978384a1847198a084a0a940983084a5a9838573a073807387a1a471a371
private theorem box27686_25_gram1002_checked : box27686_25_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1001_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1002_run (by decide +kernel)

private def box27686_25_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1001_right.bind (run row27686Orientation.signs 15 0x9840849384a0a94098408493a073a051a341983084738073507387a175a1))).map Grid.toRows)
private def box27686_25_gram1003_run0 : Option (Grid 12) := box27686_25_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1003_run0_eq : (box27686_25_gram1001_right.bind (run row27686Orientation.signs 15 0x9840849384a0a94098408493a073a051a341983084738073507387a175a1)) = box27686_25_gram1003_run0 := by decide +kernel

private theorem box27686_25_gram1003_run : box27686_25_gram1001_right.bind (run row27686Orientation.signs 15 0x9840849384a0a94098408493a073a051a341983084738073507387a175a1) = box27686_25_gram1003_run0 :=
  box27686_25_gram1003_run0_eq

private def box27686_25_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1003_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1003_left : Option (Grid 12) := box27686_25_gram1003_leftRows.map Grid.ofRows
private theorem box27686_25_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1003_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1003_left := by decide +kernel

private def box27686_25_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1003_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1003_right : Option (Grid 12) := box27686_25_gram1003_rightRows.map Grid.ofRows
private theorem box27686_25_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1003_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1003_right := by decide +kernel

private def box27686_25_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1003_left.bind (run row27686Orientation.signs 25 0xa084a4938493a983a083987380738091a97184717051a341973191a4917487a3a98397838473914387a175a1a471a3714371))).map Grid.toRows)
private def box27686_25_gram1004_run0 : Option (Grid 12) := box27686_25_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1004_run0_eq : (box27686_25_gram1003_left.bind (run row27686Orientation.signs 25 0xa084a4938493a983a083987380738091a97184717051a341973191a4917487a3a98397838473914387a175a1a471a3714371)) = box27686_25_gram1004_run0 := by decide +kernel

private theorem box27686_25_gram1004_run : box27686_25_gram1003_left.bind (run row27686Orientation.signs 25 0xa084a4938493a983a083987380738091a97184717051a341973191a4917487a3a98397838473914387a175a1a471a3714371) = box27686_25_gram1004_run0 :=
  box27686_25_gram1004_run0_eq

def box27686_25_gram1004 : Tree 12 := .close 25 0xa084a4938493a983a083987380738091a97184717051a341973191a4917487a3a98397838473914387a175a1a471a3714371
private theorem box27686_25_gram1004_checked : box27686_25_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1003_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1004_run (by decide +kernel)

private def box27686_25_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1003_right.bind (run row27686Orientation.signs 32 0xb753b562b732b281819032709810b2a8b398b198b2657094b18491749783b573a27382732173807387a184a1ba81b78187419031b198917498a3b793b19381939783527391733270a940b398917498a387a38493a9839783a0739843847153717051a3415041403184a0a940984087a384938473a07375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1005_run0 : Option (Grid 12) := box27686_25_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1005_run0_eq : (box27686_25_gram1003_right.bind (run row27686Orientation.signs 32 0xb753b562b732b281819032709810b2a8b398b198b2657094b18491749783b573a27382732173807387a184a1ba81b78187419031b198917498a3b793b19381939783527391733270a940b398917498a387a38493a9839783a0739843847153717051a3415041403184a0a940984087a384938473a07375a154a1a471a37143717031)) = box27686_25_gram1005_run0 := by decide +kernel

private def box27686_25_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1005_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b281819032709810b2a8b398b198b2657094b18491749783b573a27382732173807387a184a1ba81b78187419031b198917498a3b793b19381939783))).map Grid.toRows)
private def box27686_25_gram1005_run32 : Option (Grid 12) := box27686_25_gram1005_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1005_run32_eq : (box27686_25_gram1005_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b281819032709810b2a8b398b198b2657094b18491749783b573a27382732173807387a184a1ba81b78187419031b198917498a3b793b19381939783)) = box27686_25_gram1005_run32 := by decide +kernel

private def box27686_25_gram1005_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1005_run32.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_25_gram1005_run64 : Option (Grid 12) := box27686_25_gram1005_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1005_run64_eq : (box27686_25_gram1005_run32.bind (run row27686Orientation.signs 1 0xb753)) = box27686_25_gram1005_run64 := by decide +kernel

private theorem box27686_25_gram1005_run : box27686_25_gram1003_right.bind (run row27686Orientation.signs 65 0xb753b562b732b281819032709810b2a8b398b198b2657094b18491749783b573a27382732173807387a184a1ba81b78187419031b198917498a3b793b19381939783527391733270a940b398917498a387a38493a9839783a0739843847153717051a3415041403184a0a940984087a384938473a07375a154a1a471a37143717031) = box27686_25_gram1005_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb753b562b732b281819032709810b2a8b398b198b2657094b18491749783b573a27382732173807387a184a1ba81b78187419031b198917498a3b793b19381939783527391733270a940b398917498a387a38493a9839783a0739843847153717051a3415041403184a0a940984087a384938473a07375a154a1a471a37143717031 box27686_25_gram1005_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb753b562b732b281819032709810b2a8b398b198b2657094b18491749783b573a27382732173807387a184a1ba81b78187419031b198917498a3b793b19381939783 box27686_25_gram1005_run32_eq (box27686_25_gram1005_run64_eq))

def box27686_25_gram1005 : Tree 12 := .close 65 0xb753b562b732b281819032709810b2a8b398b198b2657094b18491749783b573a27382732173807387a184a1ba81b78187419031b198917498a3b793b19381939783527391733270a940b398917498a387a38493a9839783a0739843847153717051a3415041403184a0a940984087a384938473a07375a154a1a471a37143717031
private theorem box27686_25_gram1005_checked : box27686_25_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1003_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1005_run (by decide +kernel)

def box27686_25_gram1003 : Tree 12 := .split 15 0x9840849384a0a94098408493a073a051a341983084738073507387a175a1 1 7 (-83839848594067) box27686_25_gram1004 box27686_25_gram1005
private theorem box27686_25_gram1003_checked : box27686_25_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1001_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1003_run box27686_25_gram1003_left_eq box27686_25_gram1003_right_eq box27686_25_gram1004_checked box27686_25_gram1005_checked

def box27686_25_gram1001 : Tree 12 := .split 5 0x403187a3a37143717031 1 10 (106521794291261) box27686_25_gram1002 box27686_25_gram1003
private theorem box27686_25_gram1001_checked : box27686_25_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram995_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1001_run box27686_25_gram1001_left_eq box27686_25_gram1001_right_eq box27686_25_gram1002_checked box27686_25_gram1003_checked

def box27686_25_gram995 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (31491043460220) box27686_25_gram996 box27686_25_gram1001
private theorem box27686_25_gram995_checked : box27686_25_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram989_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram995_run box27686_25_gram995_left_eq box27686_25_gram995_right_eq box27686_25_gram996_checked box27686_25_gram1001_checked

def box27686_25_gram989 : Tree 12 := .split 2 0xa941a471 1 7 (-95180821442664) box27686_25_gram990 box27686_25_gram995
private theorem box27686_25_gram989_checked : box27686_25_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram983_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram989_run box27686_25_gram989_left_eq box27686_25_gram989_right_eq box27686_25_gram990_checked box27686_25_gram995_checked

def box27686_25_gram983 : Tree 12 := .split 0 0x0 1 10 (95180821442663) box27686_25_gram984 box27686_25_gram989
private theorem box27686_25_gram983_checked : box27686_25_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram982_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram983_run box27686_25_gram983_left_eq box27686_25_gram983_right_eq box27686_25_gram984_checked box27686_25_gram989_checked

private theorem box27686_25_gram1006_run : box27686_25_gram982_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram982_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram982_right

private def box27686_25_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram982_right 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram1006_left : Option (Grid 12) := box27686_25_gram1006_leftRows.map Grid.ofRows
private theorem box27686_25_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_25_gram982_right 0 0 1 10 (95180821442663) false = box27686_25_gram1006_left := by decide +kernel

private def box27686_25_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram982_right 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram1006_right : Option (Grid 12) := box27686_25_gram1006_rightRows.map Grid.ofRows
private theorem box27686_25_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_25_gram982_right 0 0 1 10 (95180821442663) true = box27686_25_gram1006_right := by decide +kernel

private theorem box27686_25_gram1007_run : box27686_25_gram1006_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1006_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1006_left

private def box27686_25_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1006_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram1007_left : Option (Grid 12) := box27686_25_gram1007_leftRows.map Grid.ofRows
private theorem box27686_25_gram1007_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1006_left 0 0 1 7 (-95180821442664) false = box27686_25_gram1007_left := by decide +kernel

private def box27686_25_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1006_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram1007_right : Option (Grid 12) := box27686_25_gram1007_rightRows.map Grid.ofRows
private theorem box27686_25_gram1007_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1006_left 0 0 1 7 (-95180821442664) true = box27686_25_gram1007_right := by decide +kernel

private def box27686_25_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1007_left.bind (run row27686Orientation.signs 7 0xa341437143519741917354a1a471))).map Grid.toRows)
private def box27686_25_gram1008_run0 : Option (Grid 12) := box27686_25_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1008_run0_eq : (box27686_25_gram1007_left.bind (run row27686Orientation.signs 7 0xa341437143519741917354a1a471)) = box27686_25_gram1008_run0 := by decide +kernel

private theorem box27686_25_gram1008_run : box27686_25_gram1007_left.bind (run row27686Orientation.signs 7 0xa341437143519741917354a1a471) = box27686_25_gram1008_run0 :=
  box27686_25_gram1008_run0_eq

private def box27686_25_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1008_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram1008_left : Option (Grid 12) := box27686_25_gram1008_leftRows.map Grid.ofRows
private theorem box27686_25_gram1008_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1008_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1008_left := by decide +kernel

private def box27686_25_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1008_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram1008_right : Option (Grid 12) := box27686_25_gram1008_rightRows.map Grid.ofRows
private theorem box27686_25_gram1008_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1008_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1008_right := by decide +kernel

private def box27686_25_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1008_left.bind (run row27686Orientation.signs 15 0x981091749783807387a19870974087a38073a341403187a3a37143717031))).map Grid.toRows)
private def box27686_25_gram1009_run0 : Option (Grid 12) := box27686_25_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1009_run0_eq : (box27686_25_gram1008_left.bind (run row27686Orientation.signs 15 0x981091749783807387a19870974087a38073a341403187a3a37143717031)) = box27686_25_gram1009_run0 := by decide +kernel

private theorem box27686_25_gram1009_run : box27686_25_gram1008_left.bind (run row27686Orientation.signs 15 0x981091749783807387a19870974087a38073a341403187a3a37143717031) = box27686_25_gram1009_run0 :=
  box27686_25_gram1009_run0_eq

def box27686_25_gram1009 : Tree 12 := .close 15 0x981091749783807387a19870974087a38073a341403187a3a37143717031
private theorem box27686_25_gram1009_checked : box27686_25_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1008_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1009_run (by decide +kernel)

private def box27686_25_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1008_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_25_gram1010_run0 : Option (Grid 12) := box27686_25_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1010_run0_eq : (box27686_25_gram1008_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_25_gram1010_run0 := by decide +kernel

private theorem box27686_25_gram1010_run : box27686_25_gram1008_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_25_gram1010_run0 :=
  box27686_25_gram1010_run0_eq

private def box27686_25_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1010_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1010_left : Option (Grid 12) := box27686_25_gram1010_leftRows.map Grid.ofRows
private theorem box27686_25_gram1010_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1010_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1010_left := by decide +kernel

private def box27686_25_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1010_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1010_right : Option (Grid 12) := box27686_25_gram1010_rightRows.map Grid.ofRows
private theorem box27686_25_gram1010_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1010_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1010_right := by decide +kernel

private def box27686_25_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1010_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a39173a3717031))).map Grid.toRows)
private def box27686_25_gram1011_run0 : Option (Grid 12) := box27686_25_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1011_run0_eq : (box27686_25_gram1010_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a39173a3717031)) = box27686_25_gram1011_run0 := by decide +kernel

private theorem box27686_25_gram1011_run : box27686_25_gram1010_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a39173a3717031) = box27686_25_gram1011_run0 :=
  box27686_25_gram1011_run0_eq

def box27686_25_gram1011 : Tree 12 := .close 8 0x987387a19871974087a39173a3717031
private theorem box27686_25_gram1011_checked : box27686_25_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1010_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1011_run (by decide +kernel)

private def box27686_25_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1010_right.bind (run row27686Orientation.signs 10 0x9074978387a198714031974087a3a37143717031))).map Grid.toRows)
private def box27686_25_gram1012_run0 : Option (Grid 12) := box27686_25_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1012_run0_eq : (box27686_25_gram1010_right.bind (run row27686Orientation.signs 10 0x9074978387a198714031974087a3a37143717031)) = box27686_25_gram1012_run0 := by decide +kernel

private theorem box27686_25_gram1012_run : box27686_25_gram1010_right.bind (run row27686Orientation.signs 10 0x9074978387a198714031974087a3a37143717031) = box27686_25_gram1012_run0 :=
  box27686_25_gram1012_run0_eq

def box27686_25_gram1012 : Tree 12 := .close 10 0x9074978387a198714031974087a3a37143717031
private theorem box27686_25_gram1012_checked : box27686_25_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1010_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1012_run (by decide +kernel)

def box27686_25_gram1010 : Tree 12 := .split 2 0x40314371 1 7 (-106521794291262) box27686_25_gram1011 box27686_25_gram1012
private theorem box27686_25_gram1010_checked : box27686_25_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1008_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1010_run box27686_25_gram1010_left_eq box27686_25_gram1010_right_eq box27686_25_gram1011_checked box27686_25_gram1012_checked

def box27686_25_gram1008 : Tree 12 := .split 7 0xa341437143519741917354a1a471 3 7 (55104310989342) box27686_25_gram1009 box27686_25_gram1010
private theorem box27686_25_gram1008_checked : box27686_25_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1007_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1008_run box27686_25_gram1008_left_eq box27686_25_gram1008_right_eq box27686_25_gram1009_checked box27686_25_gram1010_checked

private def box27686_25_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1007_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_25_gram1013_run0 : Option (Grid 12) := box27686_25_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1013_run0_eq : (box27686_25_gram1007_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_25_gram1013_run0 := by decide +kernel

private theorem box27686_25_gram1013_run : box27686_25_gram1007_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_25_gram1013_run0 :=
  box27686_25_gram1013_run0_eq

private def box27686_25_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1013_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram1013_left : Option (Grid 12) := box27686_25_gram1013_leftRows.map Grid.ofRows
private theorem box27686_25_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1013_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1013_left := by decide +kernel

private def box27686_25_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1013_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram1013_right : Option (Grid 12) := box27686_25_gram1013_rightRows.map Grid.ofRows
private theorem box27686_25_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1013_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1013_right := by decide +kernel

private def box27686_25_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1013_left.bind (run row27686Orientation.signs 26 0xa981a971a94197318190918098107194917481749783874184a0849091809830a073807387a1403184a787a38493a37143717031))).map Grid.toRows)
private def box27686_25_gram1014_run0 : Option (Grid 12) := box27686_25_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1014_run0_eq : (box27686_25_gram1013_left.bind (run row27686Orientation.signs 26 0xa981a971a94197318190918098107194917481749783874184a0849091809830a073807387a1403184a787a38493a37143717031)) = box27686_25_gram1014_run0 := by decide +kernel

private theorem box27686_25_gram1014_run : box27686_25_gram1013_left.bind (run row27686Orientation.signs 26 0xa981a971a94197318190918098107194917481749783874184a0849091809830a073807387a1403184a787a38493a37143717031) = box27686_25_gram1014_run0 :=
  box27686_25_gram1014_run0_eq

def box27686_25_gram1014 : Tree 12 := .close 26 0xa981a971a94197318190918098107194917481749783874184a0849091809830a073807387a1403184a787a38493a37143717031
private theorem box27686_25_gram1014_checked : box27686_25_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1013_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1014_run (by decide +kernel)

private def box27686_25_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1013_right.bind (run row27686Orientation.signs 19 0x981081a4917481749783a481847184a084909830a073807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_25_gram1015_run0 : Option (Grid 12) := box27686_25_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1015_run0_eq : (box27686_25_gram1013_right.bind (run row27686Orientation.signs 19 0x981081a4917481749783a481847184a084909830a073807387a1403187a38493a37143717031)) = box27686_25_gram1015_run0 := by decide +kernel

private theorem box27686_25_gram1015_run : box27686_25_gram1013_right.bind (run row27686Orientation.signs 19 0x981081a4917481749783a481847184a084909830a073807387a1403187a38493a37143717031) = box27686_25_gram1015_run0 :=
  box27686_25_gram1015_run0_eq

def box27686_25_gram1015 : Tree 12 := .close 19 0x981081a4917481749783a481847184a084909830a073807387a1403187a38493a37143717031
private theorem box27686_25_gram1015_checked : box27686_25_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1013_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1015_run (by decide +kernel)

def box27686_25_gram1013 : Tree 12 := .split 3 0x435154a1a471 3 7 (55104310989342) box27686_25_gram1014 box27686_25_gram1015
private theorem box27686_25_gram1013_checked : box27686_25_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1007_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1013_run box27686_25_gram1013_left_eq box27686_25_gram1013_right_eq box27686_25_gram1014_checked box27686_25_gram1015_checked

def box27686_25_gram1007 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram1008 box27686_25_gram1013
private theorem box27686_25_gram1007_checked : box27686_25_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1006_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1007_run box27686_25_gram1007_left_eq box27686_25_gram1007_right_eq box27686_25_gram1008_checked box27686_25_gram1013_checked

private def box27686_25_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1006_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_25_gram1016_run0 : Option (Grid 12) := box27686_25_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1016_run0_eq : (box27686_25_gram1006_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_25_gram1016_run0 := by decide +kernel

private theorem box27686_25_gram1016_run : box27686_25_gram1006_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_25_gram1016_run0 :=
  box27686_25_gram1016_run0_eq

private def box27686_25_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1016_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram1016_left : Option (Grid 12) := box27686_25_gram1016_leftRows.map Grid.ofRows
private theorem box27686_25_gram1016_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1016_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram1016_left := by decide +kernel

private def box27686_25_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1016_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram1016_right : Option (Grid 12) := box27686_25_gram1016_rightRows.map Grid.ofRows
private theorem box27686_25_gram1016_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1016_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram1016_right := by decide +kernel

private def box27686_25_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1016_left.bind (run row27686Orientation.signs 6 0x43519741917375a154a1a471))).map Grid.toRows)
private def box27686_25_gram1017_run0 : Option (Grid 12) := box27686_25_gram1017_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1017_run0_eq : (box27686_25_gram1016_left.bind (run row27686Orientation.signs 6 0x43519741917375a154a1a471)) = box27686_25_gram1017_run0 := by decide +kernel

private theorem box27686_25_gram1017_run : box27686_25_gram1016_left.bind (run row27686Orientation.signs 6 0x43519741917375a154a1a471) = box27686_25_gram1017_run0 :=
  box27686_25_gram1017_run0_eq

private def box27686_25_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1017_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram1017_left : Option (Grid 12) := box27686_25_gram1017_leftRows.map Grid.ofRows
private theorem box27686_25_gram1017_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1017_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1017_left := by decide +kernel

private def box27686_25_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1017_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram1017_right : Option (Grid 12) := box27686_25_gram1017_rightRows.map Grid.ofRows
private theorem box27686_25_gram1017_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1017_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1017_right := by decide +kernel

private def box27686_25_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1017_left.bind (run row27686Orientation.signs 8 0x8073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_25_gram1018_run0 : Option (Grid 12) := box27686_25_gram1018_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1018_run0_eq : (box27686_25_gram1017_left.bind (run row27686Orientation.signs 8 0x8073974087a3a3414031507343717031)) = box27686_25_gram1018_run0 := by decide +kernel

private theorem box27686_25_gram1018_run : box27686_25_gram1017_left.bind (run row27686Orientation.signs 8 0x8073974087a3a3414031507343717031) = box27686_25_gram1018_run0 :=
  box27686_25_gram1018_run0_eq

private def box27686_25_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1018_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1018_left : Option (Grid 12) := box27686_25_gram1018_leftRows.map Grid.ofRows
private theorem box27686_25_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1018_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1018_left := by decide +kernel

private def box27686_25_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1018_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1018_right : Option (Grid 12) := box27686_25_gram1018_rightRows.map Grid.ofRows
private theorem box27686_25_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1018_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1018_right := by decide +kernel

private def box27686_25_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1018_left.bind (run row27686Orientation.signs 12 0xa0949074a9839783a07387a19870a94087a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram1019_run0 : Option (Grid 12) := box27686_25_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1019_run0_eq : (box27686_25_gram1018_left.bind (run row27686Orientation.signs 12 0xa0949074a9839783a07387a19870a94087a3a471a051a341)) = box27686_25_gram1019_run0 := by decide +kernel

private theorem box27686_25_gram1019_run : box27686_25_gram1018_left.bind (run row27686Orientation.signs 12 0xa0949074a9839783a07387a19870a94087a3a471a051a341) = box27686_25_gram1019_run0 :=
  box27686_25_gram1019_run0_eq

def box27686_25_gram1019 : Tree 12 := .close 12 0xa0949074a9839783a07387a19870a94087a3a471a051a341
private theorem box27686_25_gram1019_checked : box27686_25_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1018_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1019_run (by decide +kernel)

private def box27686_25_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1018_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a493a983807387a1a34198a09870a94087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram1020_run0 : Option (Grid 12) := box27686_25_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1020_run0_eq : (box27686_25_gram1018_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a493a983807387a1a34198a09870a94087a3a983a073a471a051a341)) = box27686_25_gram1020_run0 := by decide +kernel

private theorem box27686_25_gram1020_run : box27686_25_gram1018_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a493a983807387a1a34198a09870a94087a3a983a073a471a051a341) = box27686_25_gram1020_run0 :=
  box27686_25_gram1020_run0_eq

def box27686_25_gram1020 : Tree 12 := .close 17 0x90a890a4a094a493a983807387a1a34198a09870a94087a3a983a073a471a051a341
private theorem box27686_25_gram1020_checked : box27686_25_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1018_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1020_run (by decide +kernel)

def box27686_25_gram1018 : Tree 12 := .split 8 0x8073974087a3a3414031507343717031 1 10 (106521794291261) box27686_25_gram1019 box27686_25_gram1020
private theorem box27686_25_gram1018_checked : box27686_25_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1017_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1018_run box27686_25_gram1018_left_eq box27686_25_gram1018_right_eq box27686_25_gram1019_checked box27686_25_gram1020_checked

private def box27686_25_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1017_right.bind (run row27686Orientation.signs 5 0x50734031917343717031))).map Grid.toRows)
private def box27686_25_gram1021_run0 : Option (Grid 12) := box27686_25_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1021_run0_eq : (box27686_25_gram1017_right.bind (run row27686Orientation.signs 5 0x50734031917343717031)) = box27686_25_gram1021_run0 := by decide +kernel

private theorem box27686_25_gram1021_run : box27686_25_gram1017_right.bind (run row27686Orientation.signs 5 0x50734031917343717031) = box27686_25_gram1021_run0 :=
  box27686_25_gram1021_run0_eq

private def box27686_25_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1021_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1021_left : Option (Grid 12) := box27686_25_gram1021_leftRows.map Grid.ofRows
private theorem box27686_25_gram1021_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1021_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1021_left := by decide +kernel

private def box27686_25_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1021_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1021_right : Option (Grid 12) := box27686_25_gram1021_rightRows.map Grid.ofRows
private theorem box27686_25_gram1021_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1021_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1021_right := by decide +kernel

private def box27686_25_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1021_left.bind (run row27686Orientation.signs 16 0x9174978387a198a09870a940974087a3a983a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram1022_run0 : Option (Grid 12) := box27686_25_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1022_run0_eq : (box27686_25_gram1021_left.bind (run row27686Orientation.signs 16 0x9174978387a198a09870a940974087a3a983a0738073a34187a3a471a051a341)) = box27686_25_gram1022_run0 := by decide +kernel

private theorem box27686_25_gram1022_run : box27686_25_gram1021_left.bind (run row27686Orientation.signs 16 0x9174978387a198a09870a940974087a3a983a0738073a34187a3a471a051a341) = box27686_25_gram1022_run0 :=
  box27686_25_gram1022_run0_eq

def box27686_25_gram1022 : Tree 12 := .close 16 0x9174978387a198a09870a940974087a3a983a0738073a34187a3a471a051a341
private theorem box27686_25_gram1022_checked : box27686_25_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1021_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1022_run (by decide +kernel)

private def box27686_25_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1021_right.bind (run row27686Orientation.signs 30 0xa1949174a983978387a1a34187a0a490a983807398a09870a940974087a3a983a0738073a3414031983087a380734351a34187a354a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1023_run0 : Option (Grid 12) := box27686_25_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1023_run0_eq : (box27686_25_gram1021_right.bind (run row27686Orientation.signs 30 0xa1949174a983978387a1a34187a0a490a983807398a09870a940974087a3a983a0738073a3414031983087a380734351a34187a354a1a471a051a341)) = box27686_25_gram1023_run0 := by decide +kernel

private theorem box27686_25_gram1023_run : box27686_25_gram1021_right.bind (run row27686Orientation.signs 30 0xa1949174a983978387a1a34187a0a490a983807398a09870a940974087a3a983a0738073a3414031983087a380734351a34187a354a1a471a051a341) = box27686_25_gram1023_run0 :=
  box27686_25_gram1023_run0_eq

def box27686_25_gram1023 : Tree 12 := .close 30 0xa1949174a983978387a1a34187a0a490a983807398a09870a940974087a3a983a0738073a3414031983087a380734351a34187a354a1a471a051a341
private theorem box27686_25_gram1023_checked : box27686_25_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1021_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1023_run (by decide +kernel)

def box27686_25_gram1021 : Tree 12 := .split 5 0x50734031917343717031 1 10 (106521794291261) box27686_25_gram1022 box27686_25_gram1023
private theorem box27686_25_gram1021_checked : box27686_25_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1017_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1021_run box27686_25_gram1021_left_eq box27686_25_gram1021_right_eq box27686_25_gram1022_checked box27686_25_gram1023_checked

def box27686_25_gram1017 : Tree 12 := .split 6 0x43519741917375a154a1a471 3 7 (55104310989342) box27686_25_gram1018 box27686_25_gram1021
private theorem box27686_25_gram1017_checked : box27686_25_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1016_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1017_run box27686_25_gram1017_left_eq box27686_25_gram1017_right_eq box27686_25_gram1018_checked box27686_25_gram1021_checked

private def box27686_25_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1016_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_25_gram1024_run0 : Option (Grid 12) := box27686_25_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1024_run0_eq : (box27686_25_gram1016_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_25_gram1024_run0 := by decide +kernel

private theorem box27686_25_gram1024_run : box27686_25_gram1016_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_25_gram1024_run0 :=
  box27686_25_gram1024_run0_eq

private def box27686_25_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1024_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram1024_left : Option (Grid 12) := box27686_25_gram1024_leftRows.map Grid.ofRows
private theorem box27686_25_gram1024_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1024_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1024_left := by decide +kernel

private def box27686_25_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1024_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram1024_right : Option (Grid 12) := box27686_25_gram1024_rightRows.map Grid.ofRows
private theorem box27686_25_gram1024_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1024_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1024_right := by decide +kernel

private def box27686_25_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1024_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_25_gram1025_run0 : Option (Grid 12) := box27686_25_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1025_run0_eq : (box27686_25_gram1024_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_25_gram1025_run0 := by decide +kernel

private theorem box27686_25_gram1025_run : box27686_25_gram1024_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_25_gram1025_run0 :=
  box27686_25_gram1025_run0_eq

private def box27686_25_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1025_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1025_left : Option (Grid 12) := box27686_25_gram1025_leftRows.map Grid.ofRows
private theorem box27686_25_gram1025_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1025_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1025_left := by decide +kernel

private def box27686_25_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1025_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1025_right : Option (Grid 12) := box27686_25_gram1025_rightRows.map Grid.ofRows
private theorem box27686_25_gram1025_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1025_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1025_right := by decide +kernel

private def box27686_25_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1025_left.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a1973181909174978398a0a9409830a073807387a1a34187a3a983a471a051a341))).map Grid.toRows)
private def box27686_25_gram1026_run0 : Option (Grid 12) := box27686_25_gram1026_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1026_run0_eq : (box27686_25_gram1025_left.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a1973181909174978398a0a9409830a073807387a1a34187a3a983a471a051a341)) = box27686_25_gram1026_run0 := by decide +kernel

private theorem box27686_25_gram1026_run : box27686_25_gram1025_left.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a1973181909174978398a0a9409830a073807387a1a34187a3a983a471a051a341) = box27686_25_gram1026_run0 :=
  box27686_25_gram1026_run0_eq

def box27686_25_gram1026 : Tree 12 := .close 25 0x71a881a771948793819397839873917387a1973181909174978398a0a9409830a073807387a1a34187a3a983a471a051a341
private theorem box27686_25_gram1026_checked : box27686_25_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1025_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1026_run (by decide +kernel)

private def box27686_25_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1025_right.bind (run row27686Orientation.signs 32 0x91749783917387a18793819397839873917387a197319174819397839873917387a1973191748193978387a19840819391738471874198409174849397839840849384a09830807387a184a787a3a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram1027_run0 : Option (Grid 12) := box27686_25_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1027_run0_eq : (box27686_25_gram1025_right.bind (run row27686Orientation.signs 32 0x91749783917387a18793819397839873917387a197319174819397839873917387a1973191748193978387a19840819391738471874198409174849397839840849384a09830807387a184a787a3a073a471a051a341)) = box27686_25_gram1027_run0 := by decide +kernel

private def box27686_25_gram1027_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1027_run0.bind (run row27686Orientation.signs 11 0x91749783917387a18793819397839873917387a19731))).map Grid.toRows)
private def box27686_25_gram1027_run32 : Option (Grid 12) := box27686_25_gram1027_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1027_run32_eq : (box27686_25_gram1027_run0.bind (run row27686Orientation.signs 11 0x91749783917387a18793819397839873917387a19731)) = box27686_25_gram1027_run32 := by decide +kernel

private theorem box27686_25_gram1027_run : box27686_25_gram1025_right.bind (run row27686Orientation.signs 43 0x91749783917387a18793819397839873917387a197319174819397839873917387a1973191748193978387a19840819391738471874198409174849397839840849384a09830807387a184a787a3a073a471a051a341) = box27686_25_gram1027_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x91749783917387a18793819397839873917387a197319174819397839873917387a1973191748193978387a19840819391738471874198409174849397839840849384a09830807387a184a787a3a073a471a051a341 box27686_25_gram1027_run0_eq (box27686_25_gram1027_run32_eq)

def box27686_25_gram1027 : Tree 12 := .close 43 0x91749783917387a18793819397839873917387a197319174819397839873917387a1973191748193978387a19840819391738471874198409174849397839840849384a09830807387a184a787a3a073a471a051a341
private theorem box27686_25_gram1027_checked : box27686_25_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1025_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1027_run (by decide +kernel)

def box27686_25_gram1025 : Tree 12 := .split 4 0x4031507343717031 1 10 (106521794291261) box27686_25_gram1026 box27686_25_gram1027
private theorem box27686_25_gram1025_checked : box27686_25_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1024_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1025_run box27686_25_gram1025_left_eq box27686_25_gram1025_right_eq box27686_25_gram1026_checked box27686_25_gram1027_checked

private def box27686_25_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1024_right.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_25_gram1028_run0 : Option (Grid 12) := box27686_25_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1028_run0_eq : (box27686_25_gram1024_right.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_25_gram1028_run0 := by decide +kernel

private theorem box27686_25_gram1028_run : box27686_25_gram1024_right.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_25_gram1028_run0 :=
  box27686_25_gram1028_run0_eq

private def box27686_25_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1028_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1028_left : Option (Grid 12) := box27686_25_gram1028_leftRows.map Grid.ofRows
private theorem box27686_25_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1028_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1028_left := by decide +kernel

private def box27686_25_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1028_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1028_right : Option (Grid 12) := box27686_25_gram1028_rightRows.map Grid.ofRows
private theorem box27686_25_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1028_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1028_right := by decide +kernel

private def box27686_25_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1028_left.bind (run row27686Orientation.signs 17 0x7193978387a187418490819098109174978384a098308473a073807387a187a3a371))).map Grid.toRows)
private def box27686_25_gram1029_run0 : Option (Grid 12) := box27686_25_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1029_run0_eq : (box27686_25_gram1028_left.bind (run row27686Orientation.signs 17 0x7193978387a187418490819098109174978384a098308473a073807387a187a3a371)) = box27686_25_gram1029_run0 := by decide +kernel

private theorem box27686_25_gram1029_run : box27686_25_gram1028_left.bind (run row27686Orientation.signs 17 0x7193978387a187418490819098109174978384a098308473a073807387a187a3a371) = box27686_25_gram1029_run0 :=
  box27686_25_gram1029_run0_eq

def box27686_25_gram1029 : Tree 12 := .close 17 0x7193978387a187418490819098109174978384a098308473a073807387a187a3a371
private theorem box27686_25_gram1029_checked : box27686_25_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1028_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1029_run (by decide +kernel)

private def box27686_25_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1028_right.bind (run row27686Orientation.signs 26 0x973171949174978387a18741819391739840917484939783847198a084a09830807387a1a940843087a3a0738073a341a471a051))).map Grid.toRows)
private def box27686_25_gram1030_run0 : Option (Grid 12) := box27686_25_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1030_run0_eq : (box27686_25_gram1028_right.bind (run row27686Orientation.signs 26 0x973171949174978387a18741819391739840917484939783847198a084a09830807387a1a940843087a3a0738073a341a471a051)) = box27686_25_gram1030_run0 := by decide +kernel

private theorem box27686_25_gram1030_run : box27686_25_gram1028_right.bind (run row27686Orientation.signs 26 0x973171949174978387a18741819391739840917484939783847198a084a09830807387a1a940843087a3a0738073a341a471a051) = box27686_25_gram1030_run0 :=
  box27686_25_gram1030_run0_eq

def box27686_25_gram1030 : Tree 12 := .close 26 0x973171949174978387a18741819391739840917484939783847198a084a09830807387a1a940843087a3a0738073a341a471a051
private theorem box27686_25_gram1030_checked : box27686_25_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1028_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1030_run (by decide +kernel)

def box27686_25_gram1028 : Tree 12 := .split 4 0x4031507343717031 1 10 (106521794291261) box27686_25_gram1029 box27686_25_gram1030
private theorem box27686_25_gram1028_checked : box27686_25_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1024_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1028_run box27686_25_gram1028_left_eq box27686_25_gram1028_right_eq box27686_25_gram1029_checked box27686_25_gram1030_checked

def box27686_25_gram1024 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (55104310989342) box27686_25_gram1025 box27686_25_gram1028
private theorem box27686_25_gram1024_checked : box27686_25_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1016_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1024_run box27686_25_gram1024_left_eq box27686_25_gram1024_right_eq box27686_25_gram1025_checked box27686_25_gram1028_checked

def box27686_25_gram1016 : Tree 12 := .split 2 0xa941a471 1 7 (-95180821442664) box27686_25_gram1017 box27686_25_gram1024
private theorem box27686_25_gram1016_checked : box27686_25_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1006_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1016_run box27686_25_gram1016_left_eq box27686_25_gram1016_right_eq box27686_25_gram1017_checked box27686_25_gram1024_checked

def box27686_25_gram1006 : Tree 12 := .split 0 0x0 1 10 (95180821442663) box27686_25_gram1007 box27686_25_gram1016
private theorem box27686_25_gram1006_checked : box27686_25_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram982_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1006_run box27686_25_gram1006_left_eq box27686_25_gram1006_right_eq box27686_25_gram1007_checked box27686_25_gram1016_checked

def box27686_25_gram982 : Tree 12 := .split 0 0x0 3 7 (43297677224781) box27686_25_gram983 box27686_25_gram1006
theorem box27686_25_gram982_checked : box27686_25_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram946_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram982_run box27686_25_gram982_left_eq box27686_25_gram982_right_eq box27686_25_gram983_checked box27686_25_gram1006_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
