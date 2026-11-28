module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11654_7_start : Option (Grid 12) := box11654_7_startRows.map Grid.ofRows
private theorem box11654_7_start_eq : (some (angleStart row11654Pattern row11654Cuts (206373934487043, 206743370393976))) = box11654_7_start := by decide +kernel

private def box11654_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_start.bind (run row11654Orientation.signs 5 0x93b8a49595a4b0836032))).map Grid.toRows)
private def box11654_7_gram0_run0 : Option (Grid 12) := box11654_7_gram0_run0Rows.map Grid.ofRows
private theorem box11654_7_gram0_run0_eq : (box11654_7_start.bind (run row11654Orientation.signs 5 0x93b8a49595a4b0836032)) = box11654_7_gram0_run0 := by decide +kernel

private theorem box11654_7_gram0_run : box11654_7_start.bind (run row11654Orientation.signs 5 0x93b8a49595a4b0836032) = box11654_7_gram0_run0 :=
  box11654_7_gram0_run0_eq

private def box11654_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram0_run0 0 0 0 11 (70985841494688) false).map Grid.toRows)
private def box11654_7_gram0_left : Option (Grid 12) := box11654_7_gram0_leftRows.map Grid.ofRows
private theorem box11654_7_gram0_left_eq : splitChild? row11654Orientation.signs box11654_7_gram0_run0 0 0 0 11 (70985841494688) false = box11654_7_gram0_left := by decide +kernel

private def box11654_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram0_run0 0 0 0 11 (70985841494688) true).map Grid.toRows)
private def box11654_7_gram0_right : Option (Grid 12) := box11654_7_gram0_rightRows.map Grid.ofRows
private theorem box11654_7_gram0_right_eq : splitChild? row11654Orientation.signs box11654_7_gram0_run0 0 0 0 11 (70985841494688) true = box11654_7_gram0_right := by decide +kernel

private theorem box11654_7_gram1_run : box11654_7_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_7_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_7_gram0_left

private def box11654_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram0_left 0 0 0 11 (3107077045044) false).map Grid.toRows)
private def box11654_7_gram1_left : Option (Grid 12) := box11654_7_gram1_leftRows.map Grid.ofRows
private theorem box11654_7_gram1_left_eq : splitChild? row11654Orientation.signs box11654_7_gram0_left 0 0 0 11 (3107077045044) false = box11654_7_gram1_left := by decide +kernel

private def box11654_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram0_left 0 0 0 11 (3107077045044) true).map Grid.toRows)
private def box11654_7_gram1_right : Option (Grid 12) := box11654_7_gram1_rightRows.map Grid.ofRows
private theorem box11654_7_gram1_right_eq : splitChild? row11654Orientation.signs box11654_7_gram0_left 0 0 0 11 (3107077045044) true = box11654_7_gram1_right := by decide +kernel

private def box11654_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380))).map Grid.toRows)
private def box11654_7_gram2_run0 : Option (Grid 12) := box11654_7_gram2_run0Rows.map Grid.ofRows
private theorem box11654_7_gram2_run0_eq : (box11654_7_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380)) = box11654_7_gram2_run0 := by decide +kernel

private theorem box11654_7_gram2_run : box11654_7_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380) = box11654_7_gram2_run0 :=
  box11654_7_gram2_run0_eq

def box11654_7_gram2 : Tree 12 := .close 13 0x9310918381639031613093b863b890b860b893b690b660b3b380
private theorem box11654_7_gram2_checked : box11654_7_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_7_gram2_run (by decide +kernel)

private def box11654_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380))).map Grid.toRows)
private def box11654_7_gram3_run0 : Option (Grid 12) := box11654_7_gram3_run0Rows.map Grid.ofRows
private theorem box11654_7_gram3_run0_eq : (box11654_7_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380)) = box11654_7_gram3_run0 := by decide +kernel

private theorem box11654_7_gram3_run : box11654_7_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380) = box11654_7_gram3_run0 :=
  box11654_7_gram3_run0_eq

private def box11654_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram3_run0 0 0 3 11 (73270926846612) false).map Grid.toRows)
private def box11654_7_gram3_left : Option (Grid 12) := box11654_7_gram3_leftRows.map Grid.ofRows
private theorem box11654_7_gram3_left_eq : splitChild? row11654Orientation.signs box11654_7_gram3_run0 0 0 3 11 (73270926846612) false = box11654_7_gram3_left := by decide +kernel

private def box11654_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram3_run0 0 0 3 11 (73270926846612) true).map Grid.toRows)
private def box11654_7_gram3_right : Option (Grid 12) := box11654_7_gram3_rightRows.map Grid.ofRows
private theorem box11654_7_gram3_right_eq : splitChild? row11654Orientation.signs box11654_7_gram3_run0 0 0 3 11 (73270926846612) true = box11654_7_gram3_right := by decide +kernel

private def box11654_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram3_left.bind (run row11654Orientation.signs 6 0x80b9903191309173903193b8))).map Grid.toRows)
private def box11654_7_gram4_run0 : Option (Grid 12) := box11654_7_gram4_run0Rows.map Grid.ofRows
private theorem box11654_7_gram4_run0_eq : (box11654_7_gram3_left.bind (run row11654Orientation.signs 6 0x80b9903191309173903193b8)) = box11654_7_gram4_run0 := by decide +kernel

private theorem box11654_7_gram4_run : box11654_7_gram3_left.bind (run row11654Orientation.signs 6 0x80b9903191309173903193b8) = box11654_7_gram4_run0 :=
  box11654_7_gram4_run0_eq

def box11654_7_gram4 : Tree 12 := .close 6 0x80b9903191309173903193b8
private theorem box11654_7_gram4_checked : box11654_7_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_7_gram4_run (by decide +kernel)

private def box11654_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram3_right.bind (run row11654Orientation.signs 8 0x80b980b39031b380913093b890b8b083))).map Grid.toRows)
private def box11654_7_gram5_run0 : Option (Grid 12) := box11654_7_gram5_run0Rows.map Grid.ofRows
private theorem box11654_7_gram5_run0_eq : (box11654_7_gram3_right.bind (run row11654Orientation.signs 8 0x80b980b39031b380913093b890b8b083)) = box11654_7_gram5_run0 := by decide +kernel

private theorem box11654_7_gram5_run : box11654_7_gram3_right.bind (run row11654Orientation.signs 8 0x80b980b39031b380913093b890b8b083) = box11654_7_gram5_run0 :=
  box11654_7_gram5_run0_eq

def box11654_7_gram5 : Tree 12 := .close 8 0x80b980b39031b380913093b890b8b083
private theorem box11654_7_gram5_checked : box11654_7_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_7_gram5_run (by decide +kernel)

def box11654_7_gram3 : Tree 12 := .split 4 0x938090b890b6b380 3 11 (73270926846612) box11654_7_gram4 box11654_7_gram5
private theorem box11654_7_gram3_checked : box11654_7_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_7_gram3_run box11654_7_gram3_left_eq box11654_7_gram3_right_eq box11654_7_gram4_checked box11654_7_gram5_checked

def box11654_7_gram1 : Tree 12 := .split 0 0x0 0 11 (3107077045044) box11654_7_gram2 box11654_7_gram3
private theorem box11654_7_gram1_checked : box11654_7_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_7_gram1_run box11654_7_gram1_left_eq box11654_7_gram1_right_eq box11654_7_gram2_checked box11654_7_gram3_checked

private theorem box11654_7_gram6_run : box11654_7_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_7_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_7_gram0_right

private def box11654_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram0_right 0 0 3 11 (95062198068473) false).map Grid.toRows)
private def box11654_7_gram6_left : Option (Grid 12) := box11654_7_gram6_leftRows.map Grid.ofRows
private theorem box11654_7_gram6_left_eq : splitChild? row11654Orientation.signs box11654_7_gram0_right 0 0 3 11 (95062198068473) false = box11654_7_gram6_left := by decide +kernel

private def box11654_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram0_right 0 0 3 11 (95062198068473) true).map Grid.toRows)
private def box11654_7_gram6_right : Option (Grid 12) := box11654_7_gram6_rightRows.map Grid.ofRows
private theorem box11654_7_gram6_right_eq : splitChild? row11654Orientation.signs box11654_7_gram0_right 0 0 3 11 (95062198068473) true = box11654_7_gram6_right := by decide +kernel

private def box11654_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8))).map Grid.toRows)
private def box11654_7_gram7_run0 : Option (Grid 12) := box11654_7_gram7_run0Rows.map Grid.ofRows
private theorem box11654_7_gram7_run0_eq : (box11654_7_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8)) = box11654_7_gram7_run0 := by decide +kernel

private theorem box11654_7_gram7_run : box11654_7_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8) = box11654_7_gram7_run0 :=
  box11654_7_gram7_run0_eq

private def box11654_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram7_run0 0 0 0 11 (138864605944332) false).map Grid.toRows)
private def box11654_7_gram7_left : Option (Grid 12) := box11654_7_gram7_leftRows.map Grid.ofRows
private theorem box11654_7_gram7_left_eq : splitChild? row11654Orientation.signs box11654_7_gram7_run0 0 0 0 11 (138864605944332) false = box11654_7_gram7_left := by decide +kernel

private def box11654_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram7_run0 0 0 0 11 (138864605944332) true).map Grid.toRows)
private def box11654_7_gram7_right : Option (Grid 12) := box11654_7_gram7_rightRows.map Grid.ofRows
private theorem box11654_7_gram7_right_eq : splitChild? row11654Orientation.signs box11654_7_gram7_run0 0 0 0 11 (138864605944332) true = box11654_7_gram7_right := by decide +kernel

private def box11654_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram7_left.bind (run row11654Orientation.signs 4 0x326090b860b890b6))).map Grid.toRows)
private def box11654_7_gram8_run0 : Option (Grid 12) := box11654_7_gram8_run0Rows.map Grid.ofRows
private theorem box11654_7_gram8_run0_eq : (box11654_7_gram7_left.bind (run row11654Orientation.signs 4 0x326090b860b890b6)) = box11654_7_gram8_run0 := by decide +kernel

private theorem box11654_7_gram8_run : box11654_7_gram7_left.bind (run row11654Orientation.signs 4 0x326090b860b890b6) = box11654_7_gram8_run0 :=
  box11654_7_gram8_run0_eq

private def box11654_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram8_run0 0 0 3 11 (58104399770626) false).map Grid.toRows)
private def box11654_7_gram8_left : Option (Grid 12) := box11654_7_gram8_leftRows.map Grid.ofRows
private theorem box11654_7_gram8_left_eq : splitChild? row11654Orientation.signs box11654_7_gram8_run0 0 0 3 11 (58104399770626) false = box11654_7_gram8_left := by decide +kernel

private def box11654_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram8_run0 0 0 3 11 (58104399770626) true).map Grid.toRows)
private def box11654_7_gram8_right : Option (Grid 12) := box11654_7_gram8_rightRows.map Grid.ofRows
private theorem box11654_7_gram8_right_eq : splitChild? row11654Orientation.signs box11654_7_gram8_run0 0 0 3 11 (58104399770626) true = box11654_7_gram8_right := by decide +kernel

private def box11654_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram8_left.bind (run row11654Orientation.signs 31 0x63212130321021b882b6b1846184816484b384936493b463b263436132606130213063984398619881939183816360323260613093b863b86032b230b130))).map Grid.toRows)
private def box11654_7_gram9_run0 : Option (Grid 12) := box11654_7_gram9_run0Rows.map Grid.ofRows
private theorem box11654_7_gram9_run0_eq : (box11654_7_gram8_left.bind (run row11654Orientation.signs 31 0x63212130321021b882b6b1846184816484b384936493b463b263436132606130213063984398619881939183816360323260613093b863b86032b230b130)) = box11654_7_gram9_run0 := by decide +kernel

private theorem box11654_7_gram9_run : box11654_7_gram8_left.bind (run row11654Orientation.signs 31 0x63212130321021b882b6b1846184816484b384936493b463b263436132606130213063984398619881939183816360323260613093b863b86032b230b130) = box11654_7_gram9_run0 :=
  box11654_7_gram9_run0_eq

def box11654_7_gram9 : Tree 12 := .close 31 0x63212130321021b882b6b1846184816484b384936493b463b263436132606130213063984398619881939183816360323260613093b863b86032b230b130
private theorem box11654_7_gram9_checked : box11654_7_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_7_gram9_run (by decide +kernel)

private def box11654_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram8_right.bind (run row11654Orientation.signs 32 0x6092906260323291904192314031932121303210609892b6b296916321634063603243619231903132b021306198b2639163816332b0913061306398619881939183b2636032326093b863b881b36032b130))).map Grid.toRows)
private def box11654_7_gram10_run0 : Option (Grid 12) := box11654_7_gram10_run0Rows.map Grid.ofRows
private theorem box11654_7_gram10_run0_eq : (box11654_7_gram8_right.bind (run row11654Orientation.signs 32 0x6092906260323291904192314031932121303210609892b6b296916321634063603243619231903132b021306198b2639163816332b0913061306398619881939183b2636032326093b863b881b36032b130)) = box11654_7_gram10_run0 := by decide +kernel

private def box11654_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram10_run0.bind (run row11654Orientation.signs 9 0x609290626032329190419231403193212130))).map Grid.toRows)
private def box11654_7_gram10_run32 : Option (Grid 12) := box11654_7_gram10_run32Rows.map Grid.ofRows
private theorem box11654_7_gram10_run32_eq : (box11654_7_gram10_run0.bind (run row11654Orientation.signs 9 0x609290626032329190419231403193212130)) = box11654_7_gram10_run32 := by decide +kernel

private theorem box11654_7_gram10_run : box11654_7_gram8_right.bind (run row11654Orientation.signs 41 0x6092906260323291904192314031932121303210609892b6b296916321634063603243619231903132b021306198b2639163816332b0913061306398619881939183b2636032326093b863b881b36032b130) = box11654_7_gram10_run32 :=
  run_from_eq row11654Orientation.signs 32 9 0x6092906260323291904192314031932121303210609892b6b296916321634063603243619231903132b021306198b2639163816332b0913061306398619881939183b2636032326093b863b881b36032b130 box11654_7_gram10_run0_eq (box11654_7_gram10_run32_eq)

def box11654_7_gram10 : Tree 12 := .close 41 0x6092906260323291904192314031932121303210609892b6b296916321634063603243619231903132b021306198b2639163816332b0913061306398619881939183b2636032326093b863b881b36032b130
private theorem box11654_7_gram10_checked : box11654_7_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_7_gram10_run (by decide +kernel)

def box11654_7_gram8 : Tree 12 := .split 4 0x326090b860b890b6 3 11 (58104399770626) box11654_7_gram9 box11654_7_gram10
private theorem box11654_7_gram8_checked : box11654_7_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_7_gram8_run box11654_7_gram8_left_eq box11654_7_gram8_right_eq box11654_7_gram9_checked box11654_7_gram10_checked

private def box11654_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram7_right.bind (run row11654Orientation.signs 7 0x32b882b6b2306032326082b9b230))).map Grid.toRows)
private def box11654_7_gram11_run0 : Option (Grid 12) := box11654_7_gram11_run0Rows.map Grid.ofRows
private theorem box11654_7_gram11_run0_eq : (box11654_7_gram7_right.bind (run row11654Orientation.signs 7 0x32b882b6b2306032326082b9b230)) = box11654_7_gram11_run0 := by decide +kernel

private theorem box11654_7_gram11_run : box11654_7_gram7_right.bind (run row11654Orientation.signs 7 0x32b882b6b2306032326082b9b230) = box11654_7_gram11_run0 :=
  box11654_7_gram11_run0_eq

private def box11654_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram11_run0 0 0 3 11 (58104399770626) false).map Grid.toRows)
private def box11654_7_gram11_left : Option (Grid 12) := box11654_7_gram11_leftRows.map Grid.ofRows
private theorem box11654_7_gram11_left_eq : splitChild? row11654Orientation.signs box11654_7_gram11_run0 0 0 3 11 (58104399770626) false = box11654_7_gram11_left := by decide +kernel

private def box11654_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram11_run0 0 0 3 11 (58104399770626) true).map Grid.toRows)
private def box11654_7_gram11_right : Option (Grid 12) := box11654_7_gram11_rightRows.map Grid.ofRows
private theorem box11654_7_gram11_right_eq : splitChild? row11654Orientation.signs box11654_7_gram11_run0 0 0 3 11 (58104399770626) true = box11654_7_gram11_right := by decide +kernel

private def box11654_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram11_left.bind (run row11654Orientation.signs 7 0x6320329893b682b660b3b063b230))).map Grid.toRows)
private def box11654_7_gram12_run0 : Option (Grid 12) := box11654_7_gram12_run0Rows.map Grid.ofRows
private theorem box11654_7_gram12_run0_eq : (box11654_7_gram11_left.bind (run row11654Orientation.signs 7 0x6320329893b682b660b3b063b230)) = box11654_7_gram12_run0 := by decide +kernel

private theorem box11654_7_gram12_run : box11654_7_gram11_left.bind (run row11654Orientation.signs 7 0x6320329893b682b660b3b063b230) = box11654_7_gram12_run0 :=
  box11654_7_gram12_run0_eq

def box11654_7_gram12 : Tree 12 := .close 7 0x6320329893b682b660b3b063b230
private theorem box11654_7_gram12_checked : box11654_7_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box11654_7_gram12_run (by decide +kernel)

private def box11654_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram11_right.bind (run row11654Orientation.signs 7 0xb063b082603263b832b882b6b230))).map Grid.toRows)
private def box11654_7_gram13_run0 : Option (Grid 12) := box11654_7_gram13_run0Rows.map Grid.ofRows
private theorem box11654_7_gram13_run0_eq : (box11654_7_gram11_right.bind (run row11654Orientation.signs 7 0xb063b082603263b832b882b6b230)) = box11654_7_gram13_run0 := by decide +kernel

private theorem box11654_7_gram13_run : box11654_7_gram11_right.bind (run row11654Orientation.signs 7 0xb063b082603263b832b882b6b230) = box11654_7_gram13_run0 :=
  box11654_7_gram13_run0_eq

def box11654_7_gram13 : Tree 12 := .close 7 0xb063b082603263b832b882b6b230
private theorem box11654_7_gram13_checked : box11654_7_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box11654_7_gram13_run (by decide +kernel)

def box11654_7_gram11 : Tree 12 := .split 7 0x32b882b6b2306032326082b9b230 3 11 (58104399770626) box11654_7_gram12 box11654_7_gram13
private theorem box11654_7_gram11_checked : box11654_7_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box11654_7_gram11_run box11654_7_gram11_left_eq box11654_7_gram11_right_eq box11654_7_gram12_checked box11654_7_gram13_checked

def box11654_7_gram7 : Tree 12 := .split 2 0x93b663b8 0 11 (138864605944332) box11654_7_gram8 box11654_7_gram11
private theorem box11654_7_gram7_checked : box11654_7_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_7_gram7_run box11654_7_gram7_left_eq box11654_7_gram7_right_eq box11654_7_gram8_checked box11654_7_gram11_checked

private def box11654_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram6_right.bind (run row11654Orientation.signs 6 0x908382b9a3b893b863b7b263))).map Grid.toRows)
private def box11654_7_gram14_run0 : Option (Grid 12) := box11654_7_gram14_run0Rows.map Grid.ofRows
private theorem box11654_7_gram14_run0_eq : (box11654_7_gram6_right.bind (run row11654Orientation.signs 6 0x908382b9a3b893b863b7b263)) = box11654_7_gram14_run0 := by decide +kernel

private theorem box11654_7_gram14_run : box11654_7_gram6_right.bind (run row11654Orientation.signs 6 0x908382b9a3b893b863b7b263) = box11654_7_gram14_run0 :=
  box11654_7_gram14_run0_eq

private def box11654_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram14_run0 0 0 0 11 (138864605944332) false).map Grid.toRows)
private def box11654_7_gram14_left : Option (Grid 12) := box11654_7_gram14_leftRows.map Grid.ofRows
private theorem box11654_7_gram14_left_eq : splitChild? row11654Orientation.signs box11654_7_gram14_run0 0 0 0 11 (138864605944332) false = box11654_7_gram14_left := by decide +kernel

private def box11654_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram14_run0 0 0 0 11 (138864605944332) true).map Grid.toRows)
private def box11654_7_gram14_right : Option (Grid 12) := box11654_7_gram14_rightRows.map Grid.ofRows
private theorem box11654_7_gram14_right_eq : splitChild? row11654Orientation.signs box11654_7_gram14_run0 0 0 0 11 (138864605944332) true = box11654_7_gram14_right := by decide +kernel

private def box11654_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram14_left.bind (run row11654Orientation.signs 11 0x82b66032439132909380b2603260913090b860b890b6))).map Grid.toRows)
private def box11654_7_gram15_run0 : Option (Grid 12) := box11654_7_gram15_run0Rows.map Grid.ofRows
private theorem box11654_7_gram15_run0_eq : (box11654_7_gram14_left.bind (run row11654Orientation.signs 11 0x82b66032439132909380b2603260913090b860b890b6)) = box11654_7_gram15_run0 := by decide +kernel

private theorem box11654_7_gram15_run : box11654_7_gram14_left.bind (run row11654Orientation.signs 11 0x82b66032439132909380b2603260913090b860b890b6) = box11654_7_gram15_run0 :=
  box11654_7_gram15_run0_eq

private def box11654_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram15_run0 0 0 3 11 (131265089089615) false).map Grid.toRows)
private def box11654_7_gram15_left : Option (Grid 12) := box11654_7_gram15_leftRows.map Grid.ofRows
private theorem box11654_7_gram15_left_eq : splitChild? row11654Orientation.signs box11654_7_gram15_run0 0 0 3 11 (131265089089615) false = box11654_7_gram15_left := by decide +kernel

private def box11654_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram15_run0 0 0 3 11 (131265089089615) true).map Grid.toRows)
private def box11654_7_gram15_right : Option (Grid 12) := box11654_7_gram15_rightRows.map Grid.ofRows
private theorem box11654_7_gram15_right_eq : splitChild? row11654Orientation.signs box11654_7_gram15_run0 0 0 3 11 (131265089089615) true = box11654_7_gram15_right := by decide +kernel

private def box11654_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram15_left.bind (run row11654Orientation.signs 8 0x403143616170619876b381b370b3b130))).map Grid.toRows)
private def box11654_7_gram16_run0 : Option (Grid 12) := box11654_7_gram16_run0Rows.map Grid.ofRows
private theorem box11654_7_gram16_run0_eq : (box11654_7_gram15_left.bind (run row11654Orientation.signs 8 0x403143616170619876b381b370b3b130)) = box11654_7_gram16_run0 := by decide +kernel

private theorem box11654_7_gram16_run : box11654_7_gram15_left.bind (run row11654Orientation.signs 8 0x403143616170619876b381b370b3b130) = box11654_7_gram16_run0 :=
  box11654_7_gram16_run0_eq

private def box11654_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram16_run0 0 0 0 11 (104925223719510) false).map Grid.toRows)
private def box11654_7_gram16_left : Option (Grid 12) := box11654_7_gram16_leftRows.map Grid.ofRows
private theorem box11654_7_gram16_left_eq : splitChild? row11654Orientation.signs box11654_7_gram16_run0 0 0 0 11 (104925223719510) false = box11654_7_gram16_left := by decide +kernel

private def box11654_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram16_run0 0 0 0 11 (104925223719510) true).map Grid.toRows)
private def box11654_7_gram16_right : Option (Grid 12) := box11654_7_gram16_rightRows.map Grid.ofRows
private theorem box11654_7_gram16_right_eq : splitChild? row11654Orientation.signs box11654_7_gram16_run0 0 0 0 11 (104925223719510) true = box11654_7_gram16_right := by decide +kernel

private def box11654_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram16_left.bind (run row11654Orientation.signs 14 0x90414031439093104093436190319380913090b8619881b380b3b130))).map Grid.toRows)
private def box11654_7_gram17_run0 : Option (Grid 12) := box11654_7_gram17_run0Rows.map Grid.ofRows
private theorem box11654_7_gram17_run0_eq : (box11654_7_gram16_left.bind (run row11654Orientation.signs 14 0x90414031439093104093436190319380913090b8619881b380b3b130)) = box11654_7_gram17_run0 := by decide +kernel

private theorem box11654_7_gram17_run : box11654_7_gram16_left.bind (run row11654Orientation.signs 14 0x90414031439093104093436190319380913090b8619881b380b3b130) = box11654_7_gram17_run0 :=
  box11654_7_gram17_run0_eq

def box11654_7_gram17 : Tree 12 := .close 14 0x90414031439093104093436190319380913090b8619881b380b3b130
private theorem box11654_7_gram17_checked : box11654_7_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box11654_7_gram17_run (by decide +kernel)

private def box11654_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram16_right.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934063204310609890b680b6928642a5a2544293409360329041403132b0a490a2908290934043104210609890b680b6b28692864093a0737063a09260329041403182b032b02130431060b890b680b6b2869286a293409360324361403182b032b09380617090b860b8619890b680b6b286928670636032436182b032b0b26091306130a0b890b860b890b680b681b3603232b0b260b130))).map Grid.toRows)
private def box11654_7_gram18_run0 : Option (Grid 12) := box11654_7_gram18_run0Rows.map Grid.ofRows
private theorem box11654_7_gram18_run0_eq : (box11654_7_gram16_right.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934063204310609890b680b6928642a5a2544293409360329041403132b0a490a2908290934043104210609890b680b6b28692864093a0737063a09260329041403182b032b02130431060b890b680b6b2869286a293409360324361403182b032b09380617090b860b8619890b680b6b286928670636032436182b032b0b26091306130a0b890b860b890b680b681b3603232b0b260b130)) = box11654_7_gram18_run0 := by decide +kernel

private def box11654_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram18_run0.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934063204310609890b680b6928642a5a2544293409360329041403132b0a490a2908290934043104210609890b680b6b28692864093a0737063a09260329041403182b032b02130431060b890b680b6b2869286a2934093))).map Grid.toRows)
private def box11654_7_gram18_run32 : Option (Grid 12) := box11654_7_gram18_run32Rows.map Grid.ofRows
private theorem box11654_7_gram18_run32_eq : (box11654_7_gram18_run0.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934063204310609890b680b6928642a5a2544293409360329041403132b0a490a2908290934043104210609890b680b6b28692864093a0737063a09260329041403182b032b02130431060b890b680b6b2869286a2934093)) = box11654_7_gram18_run32 := by decide +kernel

private def box11654_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram18_run32.bind (run row11654Orientation.signs 20 0x60434392406263426042643240313290934063204310609890b680b6928642a5a254429340936032))).map Grid.toRows)
private def box11654_7_gram18_run64 : Option (Grid 12) := box11654_7_gram18_run64Rows.map Grid.ofRows
private theorem box11654_7_gram18_run64_eq : (box11654_7_gram18_run32.bind (run row11654Orientation.signs 20 0x60434392406263426042643240313290934063204310609890b680b6928642a5a254429340936032)) = box11654_7_gram18_run64 := by decide +kernel

private theorem box11654_7_gram18_run : box11654_7_gram16_right.bind (run row11654Orientation.signs 84 0x60434392406263426042643240313290934063204310609890b680b6928642a5a2544293409360329041403132b0a490a2908290934043104210609890b680b6b28692864093a0737063a09260329041403182b032b02130431060b890b680b6b2869286a293409360324361403182b032b09380617090b860b8619890b680b6b286928670636032436182b032b0b26091306130a0b890b860b890b680b681b3603232b0b260b130) = box11654_7_gram18_run64 :=
  run_from_eq row11654Orientation.signs 32 52 0x60434392406263426042643240313290934063204310609890b680b6928642a5a2544293409360329041403132b0a490a2908290934043104210609890b680b6b28692864093a0737063a09260329041403182b032b02130431060b890b680b6b2869286a293409360324361403182b032b09380617090b860b8619890b680b6b286928670636032436182b032b0b26091306130a0b890b860b890b680b681b3603232b0b260b130 box11654_7_gram18_run0_eq (run_from_eq row11654Orientation.signs 32 20 0x60434392406263426042643240313290934063204310609890b680b6928642a5a2544293409360329041403132b0a490a2908290934043104210609890b680b6b28692864093a0737063a09260329041403182b032b02130431060b890b680b6b2869286a2934093 box11654_7_gram18_run32_eq (box11654_7_gram18_run64_eq))

def box11654_7_gram18 : Tree 12 := .close 84 0x60434392406263426042643240313290934063204310609890b680b6928642a5a2544293409360329041403132b0a490a2908290934043104210609890b680b6b28692864093a0737063a09260329041403182b032b02130431060b890b680b6b2869286a293409360324361403182b032b09380617090b860b8619890b680b6b286928670636032436182b032b0b26091306130a0b890b860b890b680b681b3603232b0b260b130
private theorem box11654_7_gram18_checked : box11654_7_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box11654_7_gram18_run (by decide +kernel)

def box11654_7_gram16 : Tree 12 := .split 8 0x403143616170619876b381b370b3b130 0 11 (104925223719510) box11654_7_gram17 box11654_7_gram18
private theorem box11654_7_gram16_checked : box11654_7_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box11654_7_gram16_run box11654_7_gram16_left_eq box11654_7_gram16_right_eq box11654_7_gram17_checked box11654_7_gram18_checked

private def box11654_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram15_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_7_gram19_run0 : Option (Grid 12) := box11654_7_gram19_run0Rows.map Grid.ofRows
private theorem box11654_7_gram19_run0_eq : (box11654_7_gram15_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_7_gram19_run0 := by decide +kernel

private theorem box11654_7_gram19_run : box11654_7_gram15_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_7_gram19_run0 :=
  box11654_7_gram19_run0_eq

def box11654_7_gram19 : Tree 12 := .close 1 0xb083
private theorem box11654_7_gram19_checked : box11654_7_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11654_7_gram19_run (by decide +kernel)

def box11654_7_gram15 : Tree 12 := .split 11 0x82b66032439132909380b2603260913090b860b890b6 3 11 (131265089089615) box11654_7_gram16 box11654_7_gram19
private theorem box11654_7_gram15_checked : box11654_7_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11654_7_gram15_run box11654_7_gram15_left_eq box11654_7_gram15_right_eq box11654_7_gram16_checked box11654_7_gram19_checked

private theorem box11654_7_gram20_run : box11654_7_gram14_right.bind (run row11654Orientation.signs 0 0x0) = box11654_7_gram14_right :=
  run_from_zero row11654Orientation.signs 0 box11654_7_gram14_right

private def box11654_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram14_right 0 0 3 11 (131951376252364) false).map Grid.toRows)
private def box11654_7_gram20_left : Option (Grid 12) := box11654_7_gram20_leftRows.map Grid.ofRows
private theorem box11654_7_gram20_left_eq : splitChild? row11654Orientation.signs box11654_7_gram14_right 0 0 3 11 (131951376252364) false = box11654_7_gram20_left := by decide +kernel

private def box11654_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram14_right 0 0 3 11 (131951376252364) true).map Grid.toRows)
private def box11654_7_gram20_right : Option (Grid 12) := box11654_7_gram20_rightRows.map Grid.ofRows
private theorem box11654_7_gram20_right_eq : splitChild? row11654Orientation.signs box11654_7_gram14_right 0 0 3 11 (131951376252364) true = box11654_7_gram20_right := by decide +kernel

private def box11654_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11654_7_gram21_run0 : Option (Grid 12) := box11654_7_gram21_run0Rows.map Grid.ofRows
private theorem box11654_7_gram21_run0_eq : (box11654_7_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230)) = box11654_7_gram21_run0 := by decide +kernel

private theorem box11654_7_gram21_run : box11654_7_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230) = box11654_7_gram21_run0 :=
  box11654_7_gram21_run0_eq

private def box11654_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram21_run0 0 0 0 11 (172803988169154) false).map Grid.toRows)
private def box11654_7_gram21_left : Option (Grid 12) := box11654_7_gram21_leftRows.map Grid.ofRows
private theorem box11654_7_gram21_left_eq : splitChild? row11654Orientation.signs box11654_7_gram21_run0 0 0 0 11 (172803988169154) false = box11654_7_gram21_left := by decide +kernel

private def box11654_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram21_run0 0 0 0 11 (172803988169154) true).map Grid.toRows)
private def box11654_7_gram21_right : Option (Grid 12) := box11654_7_gram21_rightRows.map Grid.ofRows
private theorem box11654_7_gram21_right_eq : splitChild? row11654Orientation.signs box11654_7_gram21_run0 0 0 0 11 (172803988169154) true = box11654_7_gram21_right := by decide +kernel

private def box11654_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram21_left.bind (run row11654Orientation.signs 32 0x643243212130321042a52194a49092b6b28642a5a25442634031a490a290829042a52163a09243614031a49091b861b892b690b6b286a0737063a0929132613243614031a2908290813061302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130))).map Grid.toRows)
private def box11654_7_gram22_run0 : Option (Grid 12) := box11654_7_gram22_run0Rows.map Grid.ofRows
private theorem box11654_7_gram22_run0_eq : (box11654_7_gram21_left.bind (run row11654Orientation.signs 32 0x643243212130321042a52194a49092b6b28642a5a25442634031a490a290829042a52163a09243614031a49091b861b892b690b6b286a0737063a0929132613243614031a2908290813061302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130)) = box11654_7_gram22_run0 := by decide +kernel

private def box11654_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram22_run0.bind (run row11654Orientation.signs 29 0x643243212130321042a52194a49092b6b28642a5a25442634031a490a290829042a52163a09243614031a49091b861b892b690b6b286a0737063))).map Grid.toRows)
private def box11654_7_gram22_run32 : Option (Grid 12) := box11654_7_gram22_run32Rows.map Grid.ofRows
private theorem box11654_7_gram22_run32_eq : (box11654_7_gram22_run0.bind (run row11654Orientation.signs 29 0x643243212130321042a52194a49092b6b28642a5a25442634031a490a290829042a52163a09243614031a49091b861b892b690b6b286a0737063)) = box11654_7_gram22_run32 := by decide +kernel

private theorem box11654_7_gram22_run : box11654_7_gram21_left.bind (run row11654Orientation.signs 61 0x643243212130321042a52194a49092b6b28642a5a25442634031a490a290829042a52163a09243614031a49091b861b892b690b6b286a0737063a0929132613243614031a2908290813061302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130) = box11654_7_gram22_run32 :=
  run_from_eq row11654Orientation.signs 32 29 0x643243212130321042a52194a49092b6b28642a5a25442634031a490a290829042a52163a09243614031a49091b861b892b690b6b286a0737063a0929132613243614031a2908290813061302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130 box11654_7_gram22_run0_eq (box11654_7_gram22_run32_eq)

def box11654_7_gram22 : Tree 12 := .close 61 0x643243212130321042a52194a49092b6b28642a5a25442634031a490a290829042a52163a09243614031a49091b861b892b690b6b286a0737063a0929132613243614031a2908290813061302130632090b860b892b690b680b6a07370636032436132b0b2606130632060b8609890b681b370b3603232b0b130
private theorem box11654_7_gram22_checked : box11654_7_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box11654_7_gram22_run (by decide +kernel)

private def box11654_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram21_right.bind (run row11654Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11654_7_gram23_run0 : Option (Grid 12) := box11654_7_gram23_run0Rows.map Grid.ofRows
private theorem box11654_7_gram23_run0_eq : (box11654_7_gram21_right.bind (run row11654Orientation.signs 1 0xb230)) = box11654_7_gram23_run0 := by decide +kernel

private theorem box11654_7_gram23_run : box11654_7_gram21_right.bind (run row11654Orientation.signs 1 0xb230) = box11654_7_gram23_run0 :=
  box11654_7_gram23_run0_eq

private def box11654_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram23_run0 0 0 3 11 (113506787160418) false).map Grid.toRows)
private def box11654_7_gram23_left : Option (Grid 12) := box11654_7_gram23_leftRows.map Grid.ofRows
private theorem box11654_7_gram23_left_eq : splitChild? row11654Orientation.signs box11654_7_gram23_run0 0 0 3 11 (113506787160418) false = box11654_7_gram23_left := by decide +kernel

private def box11654_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_7_gram23_run0 0 0 3 11 (113506787160418) true).map Grid.toRows)
private def box11654_7_gram23_right : Option (Grid 12) := box11654_7_gram23_rightRows.map Grid.ofRows
private theorem box11654_7_gram23_right_eq : splitChild? row11654Orientation.signs box11654_7_gram23_run0 0 0 3 11 (113506787160418) true = box11654_7_gram23_right := by decide +kernel

private def box11654_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram23_left.bind (run row11654Orientation.signs 7 0xb280b23082b680b3b26332b0b230))).map Grid.toRows)
private def box11654_7_gram24_run0 : Option (Grid 12) := box11654_7_gram24_run0Rows.map Grid.ofRows
private theorem box11654_7_gram24_run0_eq : (box11654_7_gram23_left.bind (run row11654Orientation.signs 7 0xb280b23082b680b3b26332b0b230)) = box11654_7_gram24_run0 := by decide +kernel

private theorem box11654_7_gram24_run : box11654_7_gram23_left.bind (run row11654Orientation.signs 7 0xb280b23082b680b3b26332b0b230) = box11654_7_gram24_run0 :=
  box11654_7_gram24_run0_eq

def box11654_7_gram24 : Tree 12 := .close 7 0xb280b23082b680b3b26332b0b230
private theorem box11654_7_gram24_checked : box11654_7_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box11654_7_gram24_run (by decide +kernel)

private def box11654_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram23_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130))).map Grid.toRows)
private def box11654_7_gram25_run0 : Option (Grid 12) := box11654_7_gram25_run0Rows.map Grid.ofRows
private theorem box11654_7_gram25_run0_eq : (box11654_7_gram23_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130)) = box11654_7_gram25_run0 := by decide +kernel

private theorem box11654_7_gram25_run : box11654_7_gram23_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130) = box11654_7_gram25_run0 :=
  box11654_7_gram25_run0_eq

def box11654_7_gram25 : Tree 12 := .close 9 0x312021b882b632b6b26363b781b332b0b130
private theorem box11654_7_gram25_checked : box11654_7_gram25.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box11654_7_gram25_run (by decide +kernel)

def box11654_7_gram23 : Tree 12 := .split 1 0xb230 3 11 (113506787160418) box11654_7_gram24 box11654_7_gram25
private theorem box11654_7_gram23_checked : box11654_7_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box11654_7_gram23_run box11654_7_gram23_left_eq box11654_7_gram23_right_eq box11654_7_gram24_checked box11654_7_gram25_checked

def box11654_7_gram21 : Tree 12 := .split 2 0x32b0b230 0 11 (172803988169154) box11654_7_gram22 box11654_7_gram23
private theorem box11654_7_gram21_checked : box11654_7_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box11654_7_gram21_run box11654_7_gram21_left_eq box11654_7_gram21_right_eq box11654_7_gram22_checked box11654_7_gram23_checked

private def box11654_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_7_gram20_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_7_gram26_run0 : Option (Grid 12) := box11654_7_gram26_run0Rows.map Grid.ofRows
private theorem box11654_7_gram26_run0_eq : (box11654_7_gram20_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_7_gram26_run0 := by decide +kernel

private theorem box11654_7_gram26_run : box11654_7_gram20_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_7_gram26_run0 :=
  box11654_7_gram26_run0_eq

def box11654_7_gram26 : Tree 12 := .close 1 0x63b7
private theorem box11654_7_gram26_checked : box11654_7_gram26.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box11654_7_gram26_run (by decide +kernel)

def box11654_7_gram20 : Tree 12 := .split 0 0x0 3 11 (131951376252364) box11654_7_gram21 box11654_7_gram26
private theorem box11654_7_gram20_checked : box11654_7_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box11654_7_gram20_run box11654_7_gram20_left_eq box11654_7_gram20_right_eq box11654_7_gram21_checked box11654_7_gram26_checked

def box11654_7_gram14 : Tree 12 := .split 6 0x908382b9a3b893b863b7b263 0 11 (138864605944332) box11654_7_gram15 box11654_7_gram20
private theorem box11654_7_gram14_checked : box11654_7_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_7_gram14_run box11654_7_gram14_left_eq box11654_7_gram14_right_eq box11654_7_gram15_checked box11654_7_gram20_checked

def box11654_7_gram6 : Tree 12 := .split 0 0x0 3 11 (95062198068473) box11654_7_gram7 box11654_7_gram14
private theorem box11654_7_gram6_checked : box11654_7_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_7_gram6_run box11654_7_gram6_left_eq box11654_7_gram6_right_eq box11654_7_gram7_checked box11654_7_gram14_checked

def box11654_7_gram0 : Tree 12 := .split 5 0x93b8a49595a4b0836032 0 11 (70985841494688) box11654_7_gram1 box11654_7_gram6
private theorem box11654_7_gram0_checked : box11654_7_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_7_start = true :=
  Tree.checkToFrom_split_eq box11654_7_gram0_run box11654_7_gram0_left_eq box11654_7_gram0_right_eq box11654_7_gram1_checked box11654_7_gram6_checked

def box11654_7 : CoherenceTree 12 := .box box11654_7_gram0

theorem box11654_7_checked : box11654_7.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11654_7_gram0)
    box11654_7_start_eq box11654_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
