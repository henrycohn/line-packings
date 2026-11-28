module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30376_2_start : Option (Grid 12) := box30376_2_startRows.map Grid.ofRows
private theorem box30376_2_start_eq : (some (angleStart row30376Pattern row30376Cuts (205265626766245, 205635062673177))) = box30376_2_start := by decide +kernel

private def box30376_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_2_start.bind (run row30376Orientation.signs 12 0xa2766387728632868063706363a872a895b7b497a0836082))).map Grid.toRows)
private def box30376_2_gram0_run0 : Option (Grid 12) := box30376_2_gram0_run0Rows.map Grid.ofRows
private theorem box30376_2_gram0_run0_eq : (box30376_2_start.bind (run row30376Orientation.signs 12 0xa2766387728632868063706363a872a895b7b497a0836082)) = box30376_2_gram0_run0 := by decide +kernel

private theorem box30376_2_gram0_run : box30376_2_start.bind (run row30376Orientation.signs 12 0xa2766387728632868063706363a872a895b7b497a0836082) = box30376_2_gram0_run0 :=
  box30376_2_gram0_run0_eq

private def box30376_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_2_gram0_run0 0 0 5 6 (87208996927219) false).map Grid.toRows)
private def box30376_2_gram0_left : Option (Grid 12) := box30376_2_gram0_leftRows.map Grid.ofRows
private theorem box30376_2_gram0_left_eq : splitChild? row30376Orientation.signs box30376_2_gram0_run0 0 0 5 6 (87208996927219) false = box30376_2_gram0_left := by decide +kernel

private def box30376_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_2_gram0_run0 0 0 5 6 (87208996927219) true).map Grid.toRows)
private def box30376_2_gram0_right : Option (Grid 12) := box30376_2_gram0_rightRows.map Grid.ofRows
private theorem box30376_2_gram0_right_eq : splitChild? row30376Orientation.signs box30376_2_gram0_run0 0 0 5 6 (87208996927219) true = box30376_2_gram0_right := by decide +kernel

private def box30376_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_2_gram0_left.bind (run row30376Orientation.signs 21 0xb074b0524051504140ba54b7b49750739753b0a2b062ba5275a8a5865386b26570a3a563a06360825362))).map Grid.toRows)
private def box30376_2_gram1_run0 : Option (Grid 12) := box30376_2_gram1_run0Rows.map Grid.ofRows
private theorem box30376_2_gram1_run0_eq : (box30376_2_gram0_left.bind (run row30376Orientation.signs 21 0xb074b0524051504140ba54b7b49750739753b0a2b062ba5275a8a5865386b26570a3a563a06360825362)) = box30376_2_gram1_run0 := by decide +kernel

private theorem box30376_2_gram1_run : box30376_2_gram0_left.bind (run row30376Orientation.signs 21 0xb074b0524051504140ba54b7b49750739753b0a2b062ba5275a8a5865386b26570a3a563a06360825362) = box30376_2_gram1_run0 :=
  box30376_2_gram1_run0_eq

def box30376_2_gram1 : Tree 12 := .close 21 0xb074b0524051504140ba54b7b49750739753b0a2b062ba5275a8a5865386b26570a3a563a06360825362
private theorem box30376_2_gram1_checked : box30376_2_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box30376_2_gram1_run (by decide +kernel)

private def box30376_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_2_gram0_right.bind (run row30376Orientation.signs 13 0xa12070a3a0638063608221508063608250626583806360825362))).map Grid.toRows)
private def box30376_2_gram2_run0 : Option (Grid 12) := box30376_2_gram2_run0Rows.map Grid.ofRows
private theorem box30376_2_gram2_run0_eq : (box30376_2_gram0_right.bind (run row30376Orientation.signs 13 0xa12070a3a0638063608221508063608250626583806360825362)) = box30376_2_gram2_run0 := by decide +kernel

private theorem box30376_2_gram2_run : box30376_2_gram0_right.bind (run row30376Orientation.signs 13 0xa12070a3a0638063608221508063608250626583806360825362) = box30376_2_gram2_run0 :=
  box30376_2_gram2_run0_eq

private def box30376_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_2_gram2_run0 0 0 5 6 (120034495859780) false).map Grid.toRows)
private def box30376_2_gram2_left : Option (Grid 12) := box30376_2_gram2_leftRows.map Grid.ofRows
private theorem box30376_2_gram2_left_eq : splitChild? row30376Orientation.signs box30376_2_gram2_run0 0 0 5 6 (120034495859780) false = box30376_2_gram2_left := by decide +kernel

private def box30376_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_2_gram2_run0 0 0 5 6 (120034495859780) true).map Grid.toRows)
private def box30376_2_gram2_right : Option (Grid 12) := box30376_2_gram2_rightRows.map Grid.ofRows
private theorem box30376_2_gram2_right_eq : splitChild? row30376Orientation.signs box30376_2_gram2_run0 0 0 5 6 (120034495859780) true = box30376_2_gram2_right := by decide +kernel

private def box30376_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_2_gram2_left.bind (run row30376Orientation.signs 32 0xa054a063608254714051504171b040ba71b975a8b4975497ba86a586b07591a45073a563a06380637063a95397536082b862b062712095b7a58675865386b2658265))).map Grid.toRows)
private def box30376_2_gram3_run0 : Option (Grid 12) := box30376_2_gram3_run0Rows.map Grid.ofRows
private theorem box30376_2_gram3_run0_eq : (box30376_2_gram2_left.bind (run row30376Orientation.signs 32 0xa054a063608254714051504171b040ba71b975a8b4975497ba86a586b07591a45073a563a06380637063a95397536082b862b062712095b7a58675865386b2658265)) = box30376_2_gram3_run0 := by decide +kernel

private def box30376_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_2_gram3_run0.bind (run row30376Orientation.signs 1 0xa054))).map Grid.toRows)
private def box30376_2_gram3_run32 : Option (Grid 12) := box30376_2_gram3_run32Rows.map Grid.ofRows
private theorem box30376_2_gram3_run32_eq : (box30376_2_gram3_run0.bind (run row30376Orientation.signs 1 0xa054)) = box30376_2_gram3_run32 := by decide +kernel

private theorem box30376_2_gram3_run : box30376_2_gram2_left.bind (run row30376Orientation.signs 33 0xa054a063608254714051504171b040ba71b975a8b4975497ba86a586b07591a45073a563a06380637063a95397536082b862b062712095b7a58675865386b2658265) = box30376_2_gram3_run32 :=
  run_from_eq row30376Orientation.signs 32 1 0xa054a063608254714051504171b040ba71b975a8b4975497ba86a586b07591a45073a563a06380637063a95397536082b862b062712095b7a58675865386b2658265 box30376_2_gram3_run0_eq (box30376_2_gram3_run32_eq)

def box30376_2_gram3 : Tree 12 := .close 33 0xa054a063608254714051504171b040ba71b975a8b4975497ba86a586b07591a45073a563a06380637063a95397536082b862b062712095b7a58675865386b2658265
private theorem box30376_2_gram3_checked : box30376_2_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box30376_2_gram3_run (by decide +kernel)

private def box30376_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_2_gram2_right.bind (run row30376Orientation.signs 32 0x9175716571b491a4a19471949174a16371636152a93231602150923095b792b791b792b56185b265716591a46583908381637163a95398536153a5627562536250626152))).map Grid.toRows)
private def box30376_2_gram4_run0 : Option (Grid 12) := box30376_2_gram4_run0Rows.map Grid.ofRows
private theorem box30376_2_gram4_run0_eq : (box30376_2_gram2_right.bind (run row30376Orientation.signs 32 0x9175716571b491a4a19471949174a16371636152a93231602150923095b792b791b792b56185b265716591a46583908381637163a95398536153a5627562536250626152)) = box30376_2_gram4_run0 := by decide +kernel

private def box30376_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_2_gram4_run0.bind (run row30376Orientation.signs 2 0x91757165))).map Grid.toRows)
private def box30376_2_gram4_run32 : Option (Grid 12) := box30376_2_gram4_run32Rows.map Grid.ofRows
private theorem box30376_2_gram4_run32_eq : (box30376_2_gram4_run0.bind (run row30376Orientation.signs 2 0x91757165)) = box30376_2_gram4_run32 := by decide +kernel

private theorem box30376_2_gram4_run : box30376_2_gram2_right.bind (run row30376Orientation.signs 34 0x9175716571b491a4a19471949174a16371636152a93231602150923095b792b791b792b56185b265716591a46583908381637163a95398536153a5627562536250626152) = box30376_2_gram4_run32 :=
  run_from_eq row30376Orientation.signs 32 2 0x9175716571b491a4a19471949174a16371636152a93231602150923095b792b791b792b56185b265716591a46583908381637163a95398536153a5627562536250626152 box30376_2_gram4_run0_eq (box30376_2_gram4_run32_eq)

def box30376_2_gram4 : Tree 12 := .close 34 0x9175716571b491a4a19471949174a16371636152a93231602150923095b792b791b792b56185b265716591a46583908381637163a95398536153a5627562536250626152
private theorem box30376_2_gram4_checked : box30376_2_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box30376_2_gram4_run (by decide +kernel)

def box30376_2_gram2 : Tree 12 := .split 13 0xa12070a3a0638063608221508063608250626583806360825362 5 6 (120034495859780) box30376_2_gram3 box30376_2_gram4
private theorem box30376_2_gram2_checked : box30376_2_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_2_gram2_run box30376_2_gram2_left_eq box30376_2_gram2_right_eq box30376_2_gram3_checked box30376_2_gram4_checked

def box30376_2_gram0 : Tree 12 := .split 12 0xa2766387728632868063706363a872a895b7b497a0836082 5 6 (87208996927219) box30376_2_gram1 box30376_2_gram2
private theorem box30376_2_gram0_checked : box30376_2_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_2_start = true :=
  Tree.checkToFrom_split_eq box30376_2_gram0_run box30376_2_gram0_left_eq box30376_2_gram0_right_eq box30376_2_gram1_checked box30376_2_gram2_checked

def box30376_2 : CoherenceTree 12 := .box box30376_2_gram0

theorem box30376_2_checked : box30376_2.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30376_2_gram0)
    box30376_2_start_eq box30376_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
