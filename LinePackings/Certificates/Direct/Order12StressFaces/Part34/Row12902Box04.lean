module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12902Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12902 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12902_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12902Pattern row12902Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12902_4_start : Option (Grid 12) := box12902_4_startRows.map Grid.ofRows
private theorem box12902_4_start_eq : (some (angleStart row12902Pattern row12902Cuts (206373934487043, 206743370393976))) = box12902_4_start := by decide +kernel

private def box12902_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_4_start.bind (run row12902Orientation.signs 4 0x403143a661a464a3))).map Grid.toRows)
private def box12902_4_gram0_run0 : Option (Grid 12) := box12902_4_gram0_run0Rows.map Grid.ofRows
private theorem box12902_4_gram0_run0_eq : (box12902_4_start.bind (run row12902Orientation.signs 4 0x403143a661a464a3)) = box12902_4_gram0_run0 := by decide +kernel

private theorem box12902_4_gram0_run : box12902_4_start.bind (run row12902Orientation.signs 4 0x403143a661a464a3) = box12902_4_gram0_run0 :=
  box12902_4_gram0_run0_eq

private def box12902_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_4_gram0_run0 0 0 3 9 (116139792878994) false).map Grid.toRows)
private def box12902_4_gram0_left : Option (Grid 12) := box12902_4_gram0_leftRows.map Grid.ofRows
private theorem box12902_4_gram0_left_eq : splitChild? row12902Orientation.signs box12902_4_gram0_run0 0 0 3 9 (116139792878994) false = box12902_4_gram0_left := by decide +kernel

private def box12902_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_4_gram0_run0 0 0 3 9 (116139792878994) true).map Grid.toRows)
private def box12902_4_gram0_right : Option (Grid 12) := box12902_4_gram0_rightRows.map Grid.ofRows
private theorem box12902_4_gram0_right_eq : splitChild? row12902Orientation.signs box12902_4_gram0_run0 0 0 3 9 (116139792878994) true = box12902_4_gram0_right := by decide +kernel

private def box12902_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_4_gram0_left.bind (run row12902Orientation.signs 23 0x84a9a894608484a9a894a86484a9a894a864603284a9a894a864326084a9a894a864603284a9a894a86484a9a864))).map Grid.toRows)
private def box12902_4_gram1_run0 : Option (Grid 12) := box12902_4_gram1_run0Rows.map Grid.ofRows
private theorem box12902_4_gram1_run0_eq : (box12902_4_gram0_left.bind (run row12902Orientation.signs 23 0x84a9a894608484a9a894a86484a9a894a864603284a9a894a864326084a9a894a864603284a9a894a86484a9a864)) = box12902_4_gram1_run0 := by decide +kernel

private theorem box12902_4_gram1_run : box12902_4_gram0_left.bind (run row12902Orientation.signs 23 0x84a9a894608484a9a894a86484a9a894a864603284a9a894a864326084a9a894a864603284a9a894a86484a9a864) = box12902_4_gram1_run0 :=
  box12902_4_gram1_run0_eq

private def box12902_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_4_gram1_run0 0 0 3 4 (69613797840712) false).map Grid.toRows)
private def box12902_4_gram1_left : Option (Grid 12) := box12902_4_gram1_leftRows.map Grid.ofRows
private theorem box12902_4_gram1_left_eq : splitChild? row12902Orientation.signs box12902_4_gram1_run0 0 0 3 4 (69613797840712) false = box12902_4_gram1_left := by decide +kernel

private def box12902_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_4_gram1_run0 0 0 3 4 (69613797840712) true).map Grid.toRows)
private def box12902_4_gram1_right : Option (Grid 12) := box12902_4_gram1_rightRows.map Grid.ofRows
private theorem box12902_4_gram1_right_eq : splitChild? row12902Orientation.signs box12902_4_gram1_run0 0 0 3 4 (69613797840712) true = box12902_4_gram1_right := by decide +kernel

private def box12902_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_4_gram1_left.bind (run row12902Orientation.signs 17 0x31606130639896a4936464a396436032603132606130a39463846084406140316130))).map Grid.toRows)
private def box12902_4_gram2_run0 : Option (Grid 12) := box12902_4_gram2_run0Rows.map Grid.ofRows
private theorem box12902_4_gram2_run0_eq : (box12902_4_gram1_left.bind (run row12902Orientation.signs 17 0x31606130639896a4936464a396436032603132606130a39463846084406140316130)) = box12902_4_gram2_run0 := by decide +kernel

private theorem box12902_4_gram2_run : box12902_4_gram1_left.bind (run row12902Orientation.signs 17 0x31606130639896a4936464a396436032603132606130a39463846084406140316130) = box12902_4_gram2_run0 :=
  box12902_4_gram2_run0_eq

def box12902_4_gram2 : Tree 12 := .close 17 0x31606130639896a4936464a396436032603132606130a39463846084406140316130
private theorem box12902_4_gram2_checked : box12902_4_gram2.checkToFrom row12902Orientation.signs (fun _ => false) box12902_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box12902_4_gram2_run (by decide +kernel)

private def box12902_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_4_gram1_right.bind (run row12902Orientation.signs 3 0x6394938464a3))).map Grid.toRows)
private def box12902_4_gram3_run0 : Option (Grid 12) := box12902_4_gram3_run0Rows.map Grid.ofRows
private theorem box12902_4_gram3_run0_eq : (box12902_4_gram1_right.bind (run row12902Orientation.signs 3 0x6394938464a3)) = box12902_4_gram3_run0 := by decide +kernel

private theorem box12902_4_gram3_run : box12902_4_gram1_right.bind (run row12902Orientation.signs 3 0x6394938464a3) = box12902_4_gram3_run0 :=
  box12902_4_gram3_run0_eq

def box12902_4_gram3 : Tree 12 := .close 3 0x6394938464a3
private theorem box12902_4_gram3_checked : box12902_4_gram3.checkToFrom row12902Orientation.signs (fun _ => false) box12902_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12902_4_gram3_run (by decide +kernel)

def box12902_4_gram1 : Tree 12 := .split 23 0x84a9a894608484a9a894a86484a9a894a864603284a9a894a864326084a9a894a864603284a9a894a86484a9a864 3 4 (69613797840712) box12902_4_gram2 box12902_4_gram3
private theorem box12902_4_gram1_checked : box12902_4_gram1.checkToFrom row12902Orientation.signs (fun _ => false) box12902_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12902_4_gram1_run box12902_4_gram1_left_eq box12902_4_gram1_right_eq box12902_4_gram2_checked box12902_4_gram3_checked

private def box12902_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_4_gram0_right.bind (run row12902Orientation.signs 29 0x84a9a894608484a9a894a86484a9a894a8646032326084a9a8946084a86484a9a894a8646032326084a9a894a86484a9a894a86484a9a86484a9))).map Grid.toRows)
private def box12902_4_gram4_run0 : Option (Grid 12) := box12902_4_gram4_run0Rows.map Grid.ofRows
private theorem box12902_4_gram4_run0_eq : (box12902_4_gram0_right.bind (run row12902Orientation.signs 29 0x84a9a894608484a9a894a86484a9a894a8646032326084a9a8946084a86484a9a894a8646032326084a9a894a86484a9a894a86484a9a86484a9)) = box12902_4_gram4_run0 := by decide +kernel

private theorem box12902_4_gram4_run : box12902_4_gram0_right.bind (run row12902Orientation.signs 29 0x84a9a894608484a9a894a86484a9a894a8646032326084a9a8946084a86484a9a894a8646032326084a9a894a86484a9a894a86484a9a86484a9) = box12902_4_gram4_run0 :=
  box12902_4_gram4_run0_eq

private def box12902_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_4_gram4_run0 0 0 3 4 (69613797840712) false).map Grid.toRows)
private def box12902_4_gram4_left : Option (Grid 12) := box12902_4_gram4_leftRows.map Grid.ofRows
private theorem box12902_4_gram4_left_eq : splitChild? row12902Orientation.signs box12902_4_gram4_run0 0 0 3 4 (69613797840712) false = box12902_4_gram4_left := by decide +kernel

private def box12902_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12902Orientation.signs box12902_4_gram4_run0 0 0 3 4 (69613797840712) true).map Grid.toRows)
private def box12902_4_gram4_right : Option (Grid 12) := box12902_4_gram4_rightRows.map Grid.ofRows
private theorem box12902_4_gram4_right_eq : splitChild? row12902Orientation.signs box12902_4_gram4_run0 0 0 3 4 (69613797840712) true = box12902_4_gram4_right := by decide +kernel

private def box12902_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_4_gram4_left.bind (run row12902Orientation.signs 24 0x21602130612021767263603276a1603132607230613021306032706160313260613063847063604376a1406140316130))).map Grid.toRows)
private def box12902_4_gram5_run0 : Option (Grid 12) := box12902_4_gram5_run0Rows.map Grid.ofRows
private theorem box12902_4_gram5_run0_eq : (box12902_4_gram4_left.bind (run row12902Orientation.signs 24 0x21602130612021767263603276a1603132607230613021306032706160313260613063847063604376a1406140316130)) = box12902_4_gram5_run0 := by decide +kernel

private theorem box12902_4_gram5_run : box12902_4_gram4_left.bind (run row12902Orientation.signs 24 0x21602130612021767263603276a1603132607230613021306032706160313260613063847063604376a1406140316130) = box12902_4_gram5_run0 :=
  box12902_4_gram5_run0_eq

def box12902_4_gram5 : Tree 12 := .close 24 0x21602130612021767263603276a1603132607230613021306032706160313260613063847063604376a1406140316130
private theorem box12902_4_gram5_checked : box12902_4_gram5.checkToFrom row12902Orientation.signs (fun _ => false) box12902_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12902_4_gram5_run (by decide +kernel)

private def box12902_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12902_4_gram4_right.bind (run row12902Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12902_4_gram6_run0 : Option (Grid 12) := box12902_4_gram6_run0Rows.map Grid.ofRows
private theorem box12902_4_gram6_run0_eq : (box12902_4_gram4_right.bind (run row12902Orientation.signs 2 0x43204031)) = box12902_4_gram6_run0 := by decide +kernel

private theorem box12902_4_gram6_run : box12902_4_gram4_right.bind (run row12902Orientation.signs 2 0x43204031) = box12902_4_gram6_run0 :=
  box12902_4_gram6_run0_eq

def box12902_4_gram6 : Tree 12 := .close 2 0x43204031
private theorem box12902_4_gram6_checked : box12902_4_gram6.checkToFrom row12902Orientation.signs (fun _ => false) box12902_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12902_4_gram6_run (by decide +kernel)

def box12902_4_gram4 : Tree 12 := .split 29 0x84a9a894608484a9a894a86484a9a894a8646032326084a9a8946084a86484a9a894a8646032326084a9a894a86484a9a894a86484a9a86484a9 3 4 (69613797840712) box12902_4_gram5 box12902_4_gram6
private theorem box12902_4_gram4_checked : box12902_4_gram4.checkToFrom row12902Orientation.signs (fun _ => false) box12902_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12902_4_gram4_run box12902_4_gram4_left_eq box12902_4_gram4_right_eq box12902_4_gram5_checked box12902_4_gram6_checked

def box12902_4_gram0 : Tree 12 := .split 4 0x403143a661a464a3 3 9 (116139792878994) box12902_4_gram1 box12902_4_gram4
private theorem box12902_4_gram0_checked : box12902_4_gram0.checkToFrom row12902Orientation.signs (fun _ => false) box12902_4_start = true :=
  Tree.checkToFrom_split_eq box12902_4_gram0_run box12902_4_gram0_left_eq box12902_4_gram0_right_eq box12902_4_gram1_checked box12902_4_gram4_checked

def box12902_4 : CoherenceTree 12 := .box box12902_4_gram0

theorem box12902_4_checked : box12902_4.withAngles row12902Pattern row12902Orientation.signs row12902Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12902Pattern) (s := row12902Orientation.signs) (cuts := row12902Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12902_4_gram0)
    box12902_4_start_eq box12902_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
