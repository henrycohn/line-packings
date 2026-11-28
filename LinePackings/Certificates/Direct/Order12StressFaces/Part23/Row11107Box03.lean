module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11107_3_start : Option (Grid 12) := box11107_3_startRows.map Grid.ofRows
private theorem box11107_3_start_eq : (some (angleStart row11107Pattern row11107Cuts (205265626766245, 205635062673177))) = box11107_3_start := by decide +kernel

private def box11107_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_3_start.bind (run row11107Orientation.signs 9 0xa341a041a197b387b8a791a7a197a7b9a6b9))).map Grid.toRows)
private def box11107_3_gram0_run0 : Option (Grid 12) := box11107_3_gram0_run0Rows.map Grid.ofRows
private theorem box11107_3_gram0_run0_eq : (box11107_3_start.bind (run row11107Orientation.signs 9 0xa341a041a197b387b8a791a7a197a7b9a6b9)) = box11107_3_gram0_run0 := by decide +kernel

private theorem box11107_3_gram0_run : box11107_3_start.bind (run row11107Orientation.signs 9 0xa341a041a197b387b8a791a7a197a7b9a6b9) = box11107_3_gram0_run0 :=
  box11107_3_gram0_run0_eq

private def box11107_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_3_gram0_run0 0 0 3 9 (114066519206825) false).map Grid.toRows)
private def box11107_3_gram0_left : Option (Grid 12) := box11107_3_gram0_leftRows.map Grid.ofRows
private theorem box11107_3_gram0_left_eq : splitChild? row11107Orientation.signs box11107_3_gram0_run0 0 0 3 9 (114066519206825) false = box11107_3_gram0_left := by decide +kernel

private def box11107_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_3_gram0_run0 0 0 3 9 (114066519206825) true).map Grid.toRows)
private def box11107_3_gram0_right : Option (Grid 12) := box11107_3_gram0_rightRows.map Grid.ofRows
private theorem box11107_3_gram0_right_eq : splitChild? row11107Orientation.signs box11107_3_gram0_run0 0 0 3 9 (114066519206825) true = box11107_3_gram0_right := by decide +kernel

private def box11107_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_3_gram0_left.bind (run row11107Orientation.signs 18 0xa041a031a17474a1749174a5748354bab5a384a3b49343a1a341a397b3877593b8734391))).map Grid.toRows)
private def box11107_3_gram1_run0 : Option (Grid 12) := box11107_3_gram1_run0Rows.map Grid.ofRows
private theorem box11107_3_gram1_run0_eq : (box11107_3_gram0_left.bind (run row11107Orientation.signs 18 0xa041a031a17474a1749174a5748354bab5a384a3b49343a1a341a397b3877593b8734391)) = box11107_3_gram1_run0 := by decide +kernel

private theorem box11107_3_gram1_run : box11107_3_gram0_left.bind (run row11107Orientation.signs 18 0xa041a031a17474a1749174a5748354bab5a384a3b49343a1a341a397b3877593b8734391) = box11107_3_gram1_run0 :=
  box11107_3_gram1_run0_eq

def box11107_3_gram1 : Tree 12 := .close 18 0xa041a031a17474a1749174a5748354bab5a384a3b49343a1a341a397b3877593b8734391
private theorem box11107_3_gram1_checked : box11107_3_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box11107_3_gram1_run (by decide +kernel)

private def box11107_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_3_gram0_right.bind (run row11107Orientation.signs 4 0xa310a3b7a0979031))).map Grid.toRows)
private def box11107_3_gram2_run0 : Option (Grid 12) := box11107_3_gram2_run0Rows.map Grid.ofRows
private theorem box11107_3_gram2_run0_eq : (box11107_3_gram0_right.bind (run row11107Orientation.signs 4 0xa310a3b7a0979031)) = box11107_3_gram2_run0 := by decide +kernel

private theorem box11107_3_gram2_run : box11107_3_gram0_right.bind (run row11107Orientation.signs 4 0xa310a3b7a0979031) = box11107_3_gram2_run0 :=
  box11107_3_gram2_run0_eq

private def box11107_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_3_gram2_run0 0 0 3 9 (159850790940001) false).map Grid.toRows)
private def box11107_3_gram2_left : Option (Grid 12) := box11107_3_gram2_leftRows.map Grid.ofRows
private theorem box11107_3_gram2_left_eq : splitChild? row11107Orientation.signs box11107_3_gram2_run0 0 0 3 9 (159850790940001) false = box11107_3_gram2_left := by decide +kernel

private def box11107_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_3_gram2_run0 0 0 3 9 (159850790940001) true).map Grid.toRows)
private def box11107_3_gram2_right : Option (Grid 12) := box11107_3_gram2_rightRows.map Grid.ofRows
private theorem box11107_3_gram2_right_eq : splitChild? row11107Orientation.signs box11107_3_gram2_run0 0 0 3 9 (159850790940001) true = box11107_3_gram2_right := by decide +kernel

private def box11107_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_3_gram2_left.bind (run row11107Orientation.signs 32 0x403143baa397b38743b640a563a450a497a3b45343a1a341a0314031a31054bab8a7a397a19743b66394b5a3b493b87343a14391a310a7b963a9b397a397a197a09797839031))).map Grid.toRows)
private def box11107_3_gram3_run0 : Option (Grid 12) := box11107_3_gram3_run0Rows.map Grid.ofRows
private theorem box11107_3_gram3_run0_eq : (box11107_3_gram2_left.bind (run row11107Orientation.signs 32 0x403143baa397b38743b640a563a450a497a3b45343a1a341a0314031a31054bab8a7a397a19743b66394b5a3b493b87343a14391a310a7b963a9b397a397a197a09797839031)) = box11107_3_gram3_run0 := by decide +kernel

private def box11107_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_3_gram3_run0.bind (run row11107Orientation.signs 3 0x403143baa397))).map Grid.toRows)
private def box11107_3_gram3_run32 : Option (Grid 12) := box11107_3_gram3_run32Rows.map Grid.ofRows
private theorem box11107_3_gram3_run32_eq : (box11107_3_gram3_run0.bind (run row11107Orientation.signs 3 0x403143baa397)) = box11107_3_gram3_run32 := by decide +kernel

private theorem box11107_3_gram3_run : box11107_3_gram2_left.bind (run row11107Orientation.signs 35 0x403143baa397b38743b640a563a450a497a3b45343a1a341a0314031a31054bab8a7a397a19743b66394b5a3b493b87343a14391a310a7b963a9b397a397a197a09797839031) = box11107_3_gram3_run32 :=
  run_from_eq row11107Orientation.signs 32 3 0x403143baa397b38743b640a563a450a497a3b45343a1a341a0314031a31054bab8a7a397a19743b66394b5a3b493b87343a14391a310a7b963a9b397a397a197a09797839031 box11107_3_gram3_run0_eq (box11107_3_gram3_run32_eq)

def box11107_3_gram3 : Tree 12 := .close 35 0x403143baa397b38743b640a563a450a497a3b45343a1a341a0314031a31054bab8a7a397a19743b66394b5a3b493b87343a14391a310a7b963a9b397a397a197a09797839031
private theorem box11107_3_gram3_checked : box11107_3_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11107_3_gram3_run (by decide +kernel)

private def box11107_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_3_gram2_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b8738193))).map Grid.toRows)
private def box11107_3_gram4_run0 : Option (Grid 12) := box11107_3_gram4_run0Rows.map Grid.ofRows
private theorem box11107_3_gram4_run0_eq : (box11107_3_gram2_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b8738193)) = box11107_3_gram4_run0 := by decide +kernel

private theorem box11107_3_gram4_run : box11107_3_gram2_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b8738193) = box11107_3_gram4_run0 :=
  box11107_3_gram4_run0_eq

private def box11107_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_3_gram4_run0 0 0 1 9 (174448384966286) false).map Grid.toRows)
private def box11107_3_gram4_left : Option (Grid 12) := box11107_3_gram4_leftRows.map Grid.ofRows
private theorem box11107_3_gram4_left_eq : splitChild? row11107Orientation.signs box11107_3_gram4_run0 0 0 1 9 (174448384966286) false = box11107_3_gram4_left := by decide +kernel

private def box11107_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_3_gram4_run0 0 0 1 9 (174448384966286) true).map Grid.toRows)
private def box11107_3_gram4_right : Option (Grid 12) := box11107_3_gram4_rightRows.map Grid.ofRows
private theorem box11107_3_gram4_right_eq : splitChild? row11107Orientation.signs box11107_3_gram4_run0 0 0 1 9 (174448384966286) true = box11107_3_gram4_right := by decide +kernel

private def box11107_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_3_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1))).map Grid.toRows)
private def box11107_3_gram5_run0 : Option (Grid 12) := box11107_3_gram5_run0Rows.map Grid.ofRows
private theorem box11107_3_gram5_run0_eq : (box11107_3_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1)) = box11107_3_gram5_run0 := by decide +kernel

private theorem box11107_3_gram5_run : box11107_3_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1) = box11107_3_gram5_run0 :=
  box11107_3_gram5_run0_eq

def box11107_3_gram5 : Tree 12 := .close 2 0x938797a1
private theorem box11107_3_gram5_checked : box11107_3_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11107_3_gram5_run (by decide +kernel)

private def box11107_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_3_gram4_right.bind (run row11107Orientation.signs 7 0xb931b197b18781b3b871b196b173))).map Grid.toRows)
private def box11107_3_gram6_run0 : Option (Grid 12) := box11107_3_gram6_run0Rows.map Grid.ofRows
private theorem box11107_3_gram6_run0_eq : (box11107_3_gram4_right.bind (run row11107Orientation.signs 7 0xb931b197b18781b3b871b196b173)) = box11107_3_gram6_run0 := by decide +kernel

private theorem box11107_3_gram6_run : box11107_3_gram4_right.bind (run row11107Orientation.signs 7 0xb931b197b18781b3b871b196b173) = box11107_3_gram6_run0 :=
  box11107_3_gram6_run0_eq

def box11107_3_gram6 : Tree 12 := .close 7 0xb931b197b18781b3b871b196b173
private theorem box11107_3_gram6_checked : box11107_3_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11107_3_gram6_run (by decide +kernel)

def box11107_3_gram4 : Tree 12 := .split 7 0xb387b873b387b873b387b8738193 1 9 (174448384966286) box11107_3_gram5 box11107_3_gram6
private theorem box11107_3_gram4_checked : box11107_3_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11107_3_gram4_run box11107_3_gram4_left_eq box11107_3_gram4_right_eq box11107_3_gram5_checked box11107_3_gram6_checked

def box11107_3_gram2 : Tree 12 := .split 4 0xa310a3b7a0979031 3 9 (159850790940001) box11107_3_gram3 box11107_3_gram4
private theorem box11107_3_gram2_checked : box11107_3_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_3_gram2_run box11107_3_gram2_left_eq box11107_3_gram2_right_eq box11107_3_gram3_checked box11107_3_gram4_checked

def box11107_3_gram0 : Tree 12 := .split 9 0xa341a041a197b387b8a791a7a197a7b9a6b9 3 9 (114066519206825) box11107_3_gram1 box11107_3_gram2
private theorem box11107_3_gram0_checked : box11107_3_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_3_start = true :=
  Tree.checkToFrom_split_eq box11107_3_gram0_run box11107_3_gram0_left_eq box11107_3_gram0_right_eq box11107_3_gram1_checked box11107_3_gram2_checked

def box11107_3 : CoherenceTree 12 := .box box11107_3_gram0

theorem box11107_3_checked : box11107_3.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11107_3_gram0)
    box11107_3_start_eq box11107_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
