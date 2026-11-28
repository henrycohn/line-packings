module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box12431_1_start : Option (Grid 12) := box12431_1_startRows.map Grid.ofRows
private theorem box12431_1_start_eq : (some (angleStart row12431Pattern row12431Cuts (205265626766245, 206004498580110))) = box12431_1_start := by decide +kernel

private def box12431_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_1_start.bind (run row12431Orientation.signs 9 0x213084baa5b4b6a461a4a564b65487a13270))).map Grid.toRows)
private def box12431_1_gram0_run0 : Option (Grid 12) := box12431_1_gram0_run0Rows.map Grid.ofRows
private theorem box12431_1_gram0_run0_eq : (box12431_1_start.bind (run row12431Orientation.signs 9 0x213084baa5b4b6a461a4a564b65487a13270)) = box12431_1_gram0_run0 := by decide +kernel

private theorem box12431_1_gram0_run : box12431_1_start.bind (run row12431Orientation.signs 9 0x213084baa5b4b6a461a4a564b65487a13270) = box12431_1_gram0_run0 :=
  box12431_1_gram0_run0_eq

private def box12431_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_1_gram0_run0 0 0 5 10 (113558177771029) false).map Grid.toRows)
private def box12431_1_gram0_left : Option (Grid 12) := box12431_1_gram0_leftRows.map Grid.ofRows
private theorem box12431_1_gram0_left_eq : splitChild? row12431Orientation.signs box12431_1_gram0_run0 0 0 5 10 (113558177771029) false = box12431_1_gram0_left := by decide +kernel

private def box12431_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_1_gram0_run0 0 0 5 10 (113558177771029) true).map Grid.toRows)
private def box12431_1_gram0_right : Option (Grid 12) := box12431_1_gram0_rightRows.map Grid.ofRows
private theorem box12431_1_gram0_right_eq : splitChild? row12431Orientation.signs box12431_1_gram0_run0 0 0 5 10 (113558177771029) true = box12431_1_gram0_right := by decide +kernel

private def box12431_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_1_gram0_left.bind (run row12431Orientation.signs 32 0xa1b5a16451646152a571654165212130321051bab1a851a72176a19481946194b1649164b183659261522130321091a62176b3a581a576a47694615285ba65a985b751a792a6a27674a595a451a4a354))).map Grid.toRows)
private def box12431_1_gram1_run0 : Option (Grid 12) := box12431_1_gram1_run0Rows.map Grid.ofRows
private theorem box12431_1_gram1_run0_eq : (box12431_1_gram0_left.bind (run row12431Orientation.signs 32 0xa1b5a16451646152a571654165212130321051bab1a851a72176a19481946194b1649164b183659261522130321091a62176b3a581a576a47694615285ba65a985b751a792a6a27674a595a451a4a354)) = box12431_1_gram1_run0 := by decide +kernel

private def box12431_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_1_gram1_run0.bind (run row12431Orientation.signs 8 0xa1b5a16451646152a571654165212130))).map Grid.toRows)
private def box12431_1_gram1_run32 : Option (Grid 12) := box12431_1_gram1_run32Rows.map Grid.ofRows
private theorem box12431_1_gram1_run32_eq : (box12431_1_gram1_run0.bind (run row12431Orientation.signs 8 0xa1b5a16451646152a571654165212130)) = box12431_1_gram1_run32 := by decide +kernel

private theorem box12431_1_gram1_run : box12431_1_gram0_left.bind (run row12431Orientation.signs 40 0xa1b5a16451646152a571654165212130321051bab1a851a72176a19481946194b1649164b183659261522130321091a62176b3a581a576a47694615285ba65a985b751a792a6a27674a595a451a4a354) = box12431_1_gram1_run32 :=
  run_from_eq row12431Orientation.signs 32 8 0xa1b5a16451646152a571654165212130321051bab1a851a72176a19481946194b1649164b183659261522130321091a62176b3a581a576a47694615285ba65a985b751a792a6a27674a595a451a4a354 box12431_1_gram1_run0_eq (box12431_1_gram1_run32_eq)

def box12431_1_gram1 : Tree 12 := .close 40 0xa1b5a16451646152a571654165212130321051bab1a851a72176a19481946194b1649164b183659261522130321091a62176b3a581a576a47694615285ba65a985b751a792a6a27674a595a451a4a354
private theorem box12431_1_gram1_checked : box12431_1_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_1_gram1_run (by decide +kernel)

private theorem box12431_1_gram2_run : box12431_1_gram0_right.bind (run row12431Orientation.signs 0 0x0) = box12431_1_gram0_right :=
  run_from_zero row12431Orientation.signs 0 box12431_1_gram0_right

private def box12431_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_1_gram0_right 0 0 5 10 (147143715379250) false).map Grid.toRows)
private def box12431_1_gram2_left : Option (Grid 12) := box12431_1_gram2_leftRows.map Grid.ofRows
private theorem box12431_1_gram2_left_eq : splitChild? row12431Orientation.signs box12431_1_gram0_right 0 0 5 10 (147143715379250) false = box12431_1_gram2_left := by decide +kernel

private def box12431_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_1_gram0_right 0 0 5 10 (147143715379250) true).map Grid.toRows)
private def box12431_1_gram2_right : Option (Grid 12) := box12431_1_gram2_rightRows.map Grid.ofRows
private theorem box12431_1_gram2_right_eq : splitChild? row12431Orientation.signs box12431_1_gram0_right 0 0 5 10 (147143715379250) true = box12431_1_gram2_right := by decide +kernel

private def box12431_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_1_gram2_left.bind (run row12431Orientation.signs 17 0xa82182302130321021a8a2b5b29582953295b985938585ba85b7ba75926595a465a4))).map Grid.toRows)
private def box12431_1_gram3_run0 : Option (Grid 12) := box12431_1_gram3_run0Rows.map Grid.ofRows
private theorem box12431_1_gram3_run0_eq : (box12431_1_gram2_left.bind (run row12431Orientation.signs 17 0xa82182302130321021a8a2b5b29582953295b985938585ba85b7ba75926595a465a4)) = box12431_1_gram3_run0 := by decide +kernel

private theorem box12431_1_gram3_run : box12431_1_gram2_left.bind (run row12431Orientation.signs 17 0xa82182302130321021a8a2b5b29582953295b985938585ba85b7ba75926595a465a4) = box12431_1_gram3_run0 :=
  box12431_1_gram3_run0_eq

def box12431_1_gram3 : Tree 12 := .close 17 0xa82182302130321021a8a2b5b29582953295b985938585ba85b7ba75926595a465a4
private theorem box12431_1_gram3_checked : box12431_1_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_1_gram3_run (by decide +kernel)

private def box12431_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_1_gram2_right.bind (run row12431Orientation.signs 25 0xa291a27121303210219792a6a296a1949164615491726152a27192712130321051a721979164a154615451a792a6a27565a4))).map Grid.toRows)
private def box12431_1_gram4_run0 : Option (Grid 12) := box12431_1_gram4_run0Rows.map Grid.ofRows
private theorem box12431_1_gram4_run0_eq : (box12431_1_gram2_right.bind (run row12431Orientation.signs 25 0xa291a27121303210219792a6a296a1949164615491726152a27192712130321051a721979164a154615451a792a6a27565a4)) = box12431_1_gram4_run0 := by decide +kernel

private theorem box12431_1_gram4_run : box12431_1_gram2_right.bind (run row12431Orientation.signs 25 0xa291a27121303210219792a6a296a1949164615491726152a27192712130321051a721979164a154615451a792a6a27565a4) = box12431_1_gram4_run0 :=
  box12431_1_gram4_run0_eq

def box12431_1_gram4 : Tree 12 := .close 25 0xa291a27121303210219792a6a296a1949164615491726152a27192712130321051a721979164a154615451a792a6a27565a4
private theorem box12431_1_gram4_checked : box12431_1_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12431_1_gram4_run (by decide +kernel)

def box12431_1_gram2 : Tree 12 := .split 0 0x0 5 10 (147143715379250) box12431_1_gram3 box12431_1_gram4
private theorem box12431_1_gram2_checked : box12431_1_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_1_gram2_run box12431_1_gram2_left_eq box12431_1_gram2_right_eq box12431_1_gram3_checked box12431_1_gram4_checked

def box12431_1_gram0 : Tree 12 := .split 9 0x213084baa5b4b6a461a4a564b65487a13270 5 10 (113558177771029) box12431_1_gram1 box12431_1_gram2
private theorem box12431_1_gram0_checked : box12431_1_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_1_start = true :=
  Tree.checkToFrom_split_eq box12431_1_gram0_run box12431_1_gram0_left_eq box12431_1_gram0_right_eq box12431_1_gram1_checked box12431_1_gram2_checked

def box12431_1 : CoherenceTree 12 := .box box12431_1_gram0

theorem box12431_1_checked : box12431_1.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box12431_1_gram0)
    box12431_1_start_eq box12431_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
