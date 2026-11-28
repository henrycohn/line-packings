module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11654_8_start : Option (Grid 12) := box11654_8_startRows.map Grid.ofRows
private theorem box11654_8_start_eq : (some (angleStart row11654Pattern row11654Cuts (206743370393976, 207112806300908))) = box11654_8_start := by decide +kernel

private def box11654_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_start.bind (run row11654Orientation.signs 2 0xb0836032))).map Grid.toRows)
private def box11654_8_gram0_run0 : Option (Grid 12) := box11654_8_gram0_run0Rows.map Grid.ofRows
private theorem box11654_8_gram0_run0_eq : (box11654_8_start.bind (run row11654Orientation.signs 2 0xb0836032)) = box11654_8_gram0_run0 := by decide +kernel

private theorem box11654_8_gram0_run : box11654_8_start.bind (run row11654Orientation.signs 2 0xb0836032) = box11654_8_gram0_run0 :=
  box11654_8_gram0_run0_eq

private def box11654_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram0_run0 0 0 0 11 (72613154653861) false).map Grid.toRows)
private def box11654_8_gram0_left : Option (Grid 12) := box11654_8_gram0_leftRows.map Grid.ofRows
private theorem box11654_8_gram0_left_eq : splitChild? row11654Orientation.signs box11654_8_gram0_run0 0 0 0 11 (72613154653861) false = box11654_8_gram0_left := by decide +kernel

private def box11654_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram0_run0 0 0 0 11 (72613154653861) true).map Grid.toRows)
private def box11654_8_gram0_right : Option (Grid 12) := box11654_8_gram0_rightRows.map Grid.ofRows
private theorem box11654_8_gram0_right_eq : splitChild? row11654Orientation.signs box11654_8_gram0_run0 0 0 0 11 (72613154653861) true = box11654_8_gram0_right := by decide +kernel

private theorem box11654_8_gram1_run : box11654_8_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_8_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_8_gram0_left

private def box11654_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram0_left 0 0 0 11 (5363328830337) false).map Grid.toRows)
private def box11654_8_gram1_left : Option (Grid 12) := box11654_8_gram1_leftRows.map Grid.ofRows
private theorem box11654_8_gram1_left_eq : splitChild? row11654Orientation.signs box11654_8_gram0_left 0 0 0 11 (5363328830337) false = box11654_8_gram1_left := by decide +kernel

private def box11654_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram0_left 0 0 0 11 (5363328830337) true).map Grid.toRows)
private def box11654_8_gram1_right : Option (Grid 12) := box11654_8_gram1_rightRows.map Grid.ofRows
private theorem box11654_8_gram1_right_eq : splitChild? row11654Orientation.signs box11654_8_gram0_left 0 0 0 11 (5363328830337) true = box11654_8_gram1_right := by decide +kernel

private def box11654_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380))).map Grid.toRows)
private def box11654_8_gram2_run0 : Option (Grid 12) := box11654_8_gram2_run0Rows.map Grid.ofRows
private theorem box11654_8_gram2_run0_eq : (box11654_8_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380)) = box11654_8_gram2_run0 := by decide +kernel

private theorem box11654_8_gram2_run : box11654_8_gram1_left.bind (run row11654Orientation.signs 13 0x9310918381639031613093b863b890b860b893b690b660b3b380) = box11654_8_gram2_run0 :=
  box11654_8_gram2_run0_eq

def box11654_8_gram2 : Tree 12 := .close 13 0x9310918381639031613093b863b890b860b893b690b660b3b380
private theorem box11654_8_gram2_checked : box11654_8_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_8_gram2_run (by decide +kernel)

private def box11654_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6))).map Grid.toRows)
private def box11654_8_gram3_run0 : Option (Grid 12) := box11654_8_gram3_run0Rows.map Grid.ofRows
private theorem box11654_8_gram3_run0_eq : (box11654_8_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6)) = box11654_8_gram3_run0 := by decide +kernel

private theorem box11654_8_gram3_run : box11654_8_gram1_right.bind (run row11654Orientation.signs 2 0x90b890b6) = box11654_8_gram3_run0 :=
  box11654_8_gram3_run0_eq

private def box11654_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram3_run0 0 0 3 11 (74069989454104) false).map Grid.toRows)
private def box11654_8_gram3_left : Option (Grid 12) := box11654_8_gram3_leftRows.map Grid.ofRows
private theorem box11654_8_gram3_left_eq : splitChild? row11654Orientation.signs box11654_8_gram3_run0 0 0 3 11 (74069989454104) false = box11654_8_gram3_left := by decide +kernel

private def box11654_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram3_run0 0 0 3 11 (74069989454104) true).map Grid.toRows)
private def box11654_8_gram3_right : Option (Grid 12) := box11654_8_gram3_rightRows.map Grid.ofRows
private theorem box11654_8_gram3_right_eq : splitChild? row11654Orientation.signs box11654_8_gram3_run0 0 0 3 11 (74069989454104) true = box11654_8_gram3_right := by decide +kernel

private def box11654_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram3_left.bind (run row11654Orientation.signs 7 0x80b9903191309173903193b893b6))).map Grid.toRows)
private def box11654_8_gram4_run0 : Option (Grid 12) := box11654_8_gram4_run0Rows.map Grid.ofRows
private theorem box11654_8_gram4_run0_eq : (box11654_8_gram3_left.bind (run row11654Orientation.signs 7 0x80b9903191309173903193b893b6)) = box11654_8_gram4_run0 := by decide +kernel

private theorem box11654_8_gram4_run : box11654_8_gram3_left.bind (run row11654Orientation.signs 7 0x80b9903191309173903193b893b6) = box11654_8_gram4_run0 :=
  box11654_8_gram4_run0_eq

def box11654_8_gram4 : Tree 12 := .close 7 0x80b9903191309173903193b893b6
private theorem box11654_8_gram4_checked : box11654_8_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_8_gram4_run (by decide +kernel)

private def box11654_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram3_right.bind (run row11654Orientation.signs 7 0x931090319380913093b890b8b083))).map Grid.toRows)
private def box11654_8_gram5_run0 : Option (Grid 12) := box11654_8_gram5_run0Rows.map Grid.ofRows
private theorem box11654_8_gram5_run0_eq : (box11654_8_gram3_right.bind (run row11654Orientation.signs 7 0x931090319380913093b890b8b083)) = box11654_8_gram5_run0 := by decide +kernel

private theorem box11654_8_gram5_run : box11654_8_gram3_right.bind (run row11654Orientation.signs 7 0x931090319380913093b890b8b083) = box11654_8_gram5_run0 :=
  box11654_8_gram5_run0_eq

def box11654_8_gram5 : Tree 12 := .close 7 0x931090319380913093b890b8b083
private theorem box11654_8_gram5_checked : box11654_8_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_8_gram5_run (by decide +kernel)

def box11654_8_gram3 : Tree 12 := .split 2 0x90b890b6 3 11 (74069989454104) box11654_8_gram4 box11654_8_gram5
private theorem box11654_8_gram3_checked : box11654_8_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_8_gram3_run box11654_8_gram3_left_eq box11654_8_gram3_right_eq box11654_8_gram4_checked box11654_8_gram5_checked

def box11654_8_gram1 : Tree 12 := .split 0 0x0 0 11 (5363328830337) box11654_8_gram2 box11654_8_gram3
private theorem box11654_8_gram1_checked : box11654_8_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_8_gram1_run box11654_8_gram1_left_eq box11654_8_gram1_right_eq box11654_8_gram2_checked box11654_8_gram3_checked

private theorem box11654_8_gram6_run : box11654_8_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_8_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_8_gram0_right

private def box11654_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram0_right 0 0 3 11 (94928417755673) false).map Grid.toRows)
private def box11654_8_gram6_left : Option (Grid 12) := box11654_8_gram6_leftRows.map Grid.ofRows
private theorem box11654_8_gram6_left_eq : splitChild? row11654Orientation.signs box11654_8_gram0_right 0 0 3 11 (94928417755673) false = box11654_8_gram6_left := by decide +kernel

private def box11654_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram0_right 0 0 3 11 (94928417755673) true).map Grid.toRows)
private def box11654_8_gram6_right : Option (Grid 12) := box11654_8_gram6_rightRows.map Grid.ofRows
private theorem box11654_8_gram6_right_eq : splitChild? row11654Orientation.signs box11654_8_gram0_right 0 0 3 11 (94928417755673) true = box11654_8_gram6_right := by decide +kernel

private def box11654_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram6_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_8_gram7_run0 : Option (Grid 12) := box11654_8_gram7_run0Rows.map Grid.ofRows
private theorem box11654_8_gram7_run0_eq : (box11654_8_gram6_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_8_gram7_run0 := by decide +kernel

private theorem box11654_8_gram7_run : box11654_8_gram6_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_8_gram7_run0 :=
  box11654_8_gram7_run0_eq

private def box11654_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram7_run0 0 0 0 11 (139862980477384) false).map Grid.toRows)
private def box11654_8_gram7_left : Option (Grid 12) := box11654_8_gram7_leftRows.map Grid.ofRows
private theorem box11654_8_gram7_left_eq : splitChild? row11654Orientation.signs box11654_8_gram7_run0 0 0 0 11 (139862980477384) false = box11654_8_gram7_left := by decide +kernel

private def box11654_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram7_run0 0 0 0 11 (139862980477384) true).map Grid.toRows)
private def box11654_8_gram7_right : Option (Grid 12) := box11654_8_gram7_rightRows.map Grid.ofRows
private theorem box11654_8_gram7_right_eq : splitChild? row11654Orientation.signs box11654_8_gram7_run0 0 0 0 11 (139862980477384) true = box11654_8_gram7_right := by decide +kernel

private def box11654_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram7_left.bind (run row11654Orientation.signs 6 0xb2606032326090b860b890b6))).map Grid.toRows)
private def box11654_8_gram8_run0 : Option (Grid 12) := box11654_8_gram8_run0Rows.map Grid.ofRows
private theorem box11654_8_gram8_run0_eq : (box11654_8_gram7_left.bind (run row11654Orientation.signs 6 0xb2606032326090b860b890b6)) = box11654_8_gram8_run0 := by decide +kernel

private theorem box11654_8_gram8_run : box11654_8_gram7_left.bind (run row11654Orientation.signs 6 0xb2606032326090b860b890b6) = box11654_8_gram8_run0 :=
  box11654_8_gram8_run0_eq

private def box11654_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram8_run0 0 0 3 11 (58579726076882) false).map Grid.toRows)
private def box11654_8_gram8_left : Option (Grid 12) := box11654_8_gram8_leftRows.map Grid.ofRows
private theorem box11654_8_gram8_left_eq : splitChild? row11654Orientation.signs box11654_8_gram8_run0 0 0 3 11 (58579726076882) false = box11654_8_gram8_left := by decide +kernel

private def box11654_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram8_run0 0 0 3 11 (58579726076882) true).map Grid.toRows)
private def box11654_8_gram8_right : Option (Grid 12) := box11654_8_gram8_rightRows.map Grid.ofRows
private theorem box11654_8_gram8_right_eq : splitChild? row11654Orientation.signs box11654_8_gram8_run0 0 0 3 11 (58579726076882) true = box11654_8_gram8_right := by decide +kernel

private def box11654_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram8_left.bind (run row11654Orientation.signs 18 0x403143b884b38493b463406360324361326061306398439861988193918393b881b3b130))).map Grid.toRows)
private def box11654_8_gram9_run0 : Option (Grid 12) := box11654_8_gram9_run0Rows.map Grid.ofRows
private theorem box11654_8_gram9_run0_eq : (box11654_8_gram8_left.bind (run row11654Orientation.signs 18 0x403143b884b38493b463406360324361326061306398439861988193918393b881b3b130)) = box11654_8_gram9_run0 := by decide +kernel

private theorem box11654_8_gram9_run : box11654_8_gram8_left.bind (run row11654Orientation.signs 18 0x403143b884b38493b463406360324361326061306398439861988193918393b881b3b130) = box11654_8_gram9_run0 :=
  box11654_8_gram9_run0_eq

def box11654_8_gram9 : Tree 12 := .close 18 0x403143b884b38493b463406360324361326061306398439861988193918393b881b3b130
private theorem box11654_8_gram9_checked : box11654_8_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_8_gram9_run (by decide +kernel)

private def box11654_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram8_right.bind (run row11654Orientation.signs 32 0x2096928660929062603290419231403132b02130609892b682b6b296b26390634063603243619231903132b0913021306198b2638163906391326032903132b0913061302130639881939173b263326093b863b8603232b0))).map Grid.toRows)
private def box11654_8_gram10_run0 : Option (Grid 12) := box11654_8_gram10_run0Rows.map Grid.ofRows
private theorem box11654_8_gram10_run0_eq : (box11654_8_gram8_right.bind (run row11654Orientation.signs 32 0x2096928660929062603290419231403132b02130609892b682b6b296b26390634063603243619231903132b0913021306198b2638163906391326032903132b0913061302130639881939173b263326093b863b8603232b0)) = box11654_8_gram10_run0 := by decide +kernel

private def box11654_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram10_run0.bind (run row11654Orientation.signs 12 0x2096928660929062603290419231403132b02130609892b6))).map Grid.toRows)
private def box11654_8_gram10_run32 : Option (Grid 12) := box11654_8_gram10_run32Rows.map Grid.ofRows
private theorem box11654_8_gram10_run32_eq : (box11654_8_gram10_run0.bind (run row11654Orientation.signs 12 0x2096928660929062603290419231403132b02130609892b6)) = box11654_8_gram10_run32 := by decide +kernel

private theorem box11654_8_gram10_run : box11654_8_gram8_right.bind (run row11654Orientation.signs 44 0x2096928660929062603290419231403132b02130609892b682b6b296b26390634063603243619231903132b0913021306198b2638163906391326032903132b0913061302130639881939173b263326093b863b8603232b0) = box11654_8_gram10_run32 :=
  run_from_eq row11654Orientation.signs 32 12 0x2096928660929062603290419231403132b02130609892b682b6b296b26390634063603243619231903132b0913021306198b2638163906391326032903132b0913061302130639881939173b263326093b863b8603232b0 box11654_8_gram10_run0_eq (box11654_8_gram10_run32_eq)

def box11654_8_gram10 : Tree 12 := .close 44 0x2096928660929062603290419231403132b02130609892b682b6b296b26390634063603243619231903132b0913021306198b2638163906391326032903132b0913061302130639881939173b263326093b863b8603232b0
private theorem box11654_8_gram10_checked : box11654_8_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_8_gram10_run (by decide +kernel)

def box11654_8_gram8 : Tree 12 := .split 6 0xb2606032326090b860b890b6 3 11 (58579726076882) box11654_8_gram9 box11654_8_gram10
private theorem box11654_8_gram8_checked : box11654_8_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_8_gram8_run box11654_8_gram8_left_eq box11654_8_gram8_right_eq box11654_8_gram9_checked box11654_8_gram10_checked

private def box11654_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram7_right.bind (run row11654Orientation.signs 6 0x32b882b6b230326082b9b230))).map Grid.toRows)
private def box11654_8_gram11_run0 : Option (Grid 12) := box11654_8_gram11_run0Rows.map Grid.ofRows
private theorem box11654_8_gram11_run0_eq : (box11654_8_gram7_right.bind (run row11654Orientation.signs 6 0x32b882b6b230326082b9b230)) = box11654_8_gram11_run0 := by decide +kernel

private theorem box11654_8_gram11_run : box11654_8_gram7_right.bind (run row11654Orientation.signs 6 0x32b882b6b230326082b9b230) = box11654_8_gram11_run0 :=
  box11654_8_gram11_run0_eq

private def box11654_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram11_run0 0 0 3 11 (58579726076882) false).map Grid.toRows)
private def box11654_8_gram11_left : Option (Grid 12) := box11654_8_gram11_leftRows.map Grid.ofRows
private theorem box11654_8_gram11_left_eq : splitChild? row11654Orientation.signs box11654_8_gram11_run0 0 0 3 11 (58579726076882) false = box11654_8_gram11_left := by decide +kernel

private def box11654_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram11_run0 0 0 3 11 (58579726076882) true).map Grid.toRows)
private def box11654_8_gram11_right : Option (Grid 12) := box11654_8_gram11_rightRows.map Grid.ofRows
private theorem box11654_8_gram11_right_eq : splitChild? row11654Orientation.signs box11654_8_gram11_run0 0 0 3 11 (58579726076882) true = box11654_8_gram11_right := by decide +kernel

private def box11654_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6))).map Grid.toRows)
private def box11654_8_gram12_run0 : Option (Grid 12) := box11654_8_gram12_run0Rows.map Grid.ofRows
private theorem box11654_8_gram12_run0_eq : (box11654_8_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6)) = box11654_8_gram12_run0 := by decide +kernel

private theorem box11654_8_gram12_run : box11654_8_gram11_left.bind (run row11654Orientation.signs 3 0xb320329893b6) = box11654_8_gram12_run0 :=
  box11654_8_gram12_run0_eq

def box11654_8_gram12 : Tree 12 := .close 3 0xb320329893b6
private theorem box11654_8_gram12_checked : box11654_8_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box11654_8_gram12_run (by decide +kernel)

private def box11654_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram11_right.bind (run row11654Orientation.signs 8 0xb063b0826032b23063b832b882b6b230))).map Grid.toRows)
private def box11654_8_gram13_run0 : Option (Grid 12) := box11654_8_gram13_run0Rows.map Grid.ofRows
private theorem box11654_8_gram13_run0_eq : (box11654_8_gram11_right.bind (run row11654Orientation.signs 8 0xb063b0826032b23063b832b882b6b230)) = box11654_8_gram13_run0 := by decide +kernel

private theorem box11654_8_gram13_run : box11654_8_gram11_right.bind (run row11654Orientation.signs 8 0xb063b0826032b23063b832b882b6b230) = box11654_8_gram13_run0 :=
  box11654_8_gram13_run0_eq

def box11654_8_gram13 : Tree 12 := .close 8 0xb063b0826032b23063b832b882b6b230
private theorem box11654_8_gram13_checked : box11654_8_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box11654_8_gram13_run (by decide +kernel)

def box11654_8_gram11 : Tree 12 := .split 6 0x32b882b6b230326082b9b230 3 11 (58579726076882) box11654_8_gram12 box11654_8_gram13
private theorem box11654_8_gram11_checked : box11654_8_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box11654_8_gram11_run box11654_8_gram11_left_eq box11654_8_gram11_right_eq box11654_8_gram12_checked box11654_8_gram13_checked

def box11654_8_gram7 : Tree 12 := .split 1 0x93b6 0 11 (139862980477384) box11654_8_gram8 box11654_8_gram11
private theorem box11654_8_gram7_checked : box11654_8_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_8_gram7_run box11654_8_gram7_left_eq box11654_8_gram7_right_eq box11654_8_gram8_checked box11654_8_gram11_checked

private def box11654_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram6_right.bind (run row11654Orientation.signs 6 0x82b6908382b9a3b893b8b263))).map Grid.toRows)
private def box11654_8_gram14_run0 : Option (Grid 12) := box11654_8_gram14_run0Rows.map Grid.ofRows
private theorem box11654_8_gram14_run0_eq : (box11654_8_gram6_right.bind (run row11654Orientation.signs 6 0x82b6908382b9a3b893b8b263)) = box11654_8_gram14_run0 := by decide +kernel

private theorem box11654_8_gram14_run : box11654_8_gram6_right.bind (run row11654Orientation.signs 6 0x82b6908382b9a3b893b8b263) = box11654_8_gram14_run0 :=
  box11654_8_gram14_run0_eq

private def box11654_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram14_run0 0 0 0 11 (139862980477384) false).map Grid.toRows)
private def box11654_8_gram14_left : Option (Grid 12) := box11654_8_gram14_leftRows.map Grid.ofRows
private theorem box11654_8_gram14_left_eq : splitChild? row11654Orientation.signs box11654_8_gram14_run0 0 0 0 11 (139862980477384) false = box11654_8_gram14_left := by decide +kernel

private def box11654_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram14_run0 0 0 0 11 (139862980477384) true).map Grid.toRows)
private def box11654_8_gram14_right : Option (Grid 12) := box11654_8_gram14_rightRows.map Grid.ofRows
private theorem box11654_8_gram14_right_eq : splitChild? row11654Orientation.signs box11654_8_gram14_run0 0 0 0 11 (139862980477384) true = box11654_8_gram14_right := by decide +kernel

private def box11654_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram14_left.bind (run row11654Orientation.signs 5 0x4391913090b860b890b6))).map Grid.toRows)
private def box11654_8_gram15_run0 : Option (Grid 12) := box11654_8_gram15_run0Rows.map Grid.ofRows
private theorem box11654_8_gram15_run0_eq : (box11654_8_gram14_left.bind (run row11654Orientation.signs 5 0x4391913090b860b890b6)) = box11654_8_gram15_run0 := by decide +kernel

private theorem box11654_8_gram15_run : box11654_8_gram14_left.bind (run row11654Orientation.signs 5 0x4391913090b860b890b6) = box11654_8_gram15_run0 :=
  box11654_8_gram15_run0_eq

private def box11654_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram15_run0 0 0 3 11 (130750570179742) false).map Grid.toRows)
private def box11654_8_gram15_left : Option (Grid 12) := box11654_8_gram15_leftRows.map Grid.ofRows
private theorem box11654_8_gram15_left_eq : splitChild? row11654Orientation.signs box11654_8_gram15_run0 0 0 3 11 (130750570179742) false = box11654_8_gram15_left := by decide +kernel

private def box11654_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram15_run0 0 0 3 11 (130750570179742) true).map Grid.toRows)
private def box11654_8_gram15_right : Option (Grid 12) := box11654_8_gram15_rightRows.map Grid.ofRows
private theorem box11654_8_gram15_right_eq : splitChild? row11654Orientation.signs box11654_8_gram15_run0 0 0 3 11 (130750570179742) true = box11654_8_gram15_right := by decide +kernel

private def box11654_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram15_left.bind (run row11654Orientation.signs 1 0x70b3))).map Grid.toRows)
private def box11654_8_gram16_run0 : Option (Grid 12) := box11654_8_gram16_run0Rows.map Grid.ofRows
private theorem box11654_8_gram16_run0_eq : (box11654_8_gram15_left.bind (run row11654Orientation.signs 1 0x70b3)) = box11654_8_gram16_run0 := by decide +kernel

private theorem box11654_8_gram16_run : box11654_8_gram15_left.bind (run row11654Orientation.signs 1 0x70b3) = box11654_8_gram16_run0 :=
  box11654_8_gram16_run0_eq

private def box11654_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram16_run0 0 0 0 11 (106238067565622) false).map Grid.toRows)
private def box11654_8_gram16_left : Option (Grid 12) := box11654_8_gram16_leftRows.map Grid.ofRows
private theorem box11654_8_gram16_left_eq : splitChild? row11654Orientation.signs box11654_8_gram16_run0 0 0 0 11 (106238067565622) false = box11654_8_gram16_left := by decide +kernel

private def box11654_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram16_run0 0 0 0 11 (106238067565622) true).map Grid.toRows)
private def box11654_8_gram16_right : Option (Grid 12) := box11654_8_gram16_rightRows.map Grid.ofRows
private theorem box11654_8_gram16_right_eq : splitChild? row11654Orientation.signs box11654_8_gram16_run0 0 0 0 11 (106238067565622) true = box11654_8_gram16_right := by decide +kernel

private def box11654_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram16_left.bind (run row11654Orientation.signs 9 0x309190319130931090319380913090b880b3))).map Grid.toRows)
private def box11654_8_gram17_run0 : Option (Grid 12) := box11654_8_gram17_run0Rows.map Grid.ofRows
private theorem box11654_8_gram17_run0_eq : (box11654_8_gram16_left.bind (run row11654Orientation.signs 9 0x309190319130931090319380913090b880b3)) = box11654_8_gram17_run0 := by decide +kernel

private theorem box11654_8_gram17_run : box11654_8_gram16_left.bind (run row11654Orientation.signs 9 0x309190319130931090319380913090b880b3) = box11654_8_gram17_run0 :=
  box11654_8_gram17_run0_eq

def box11654_8_gram17 : Tree 12 := .close 9 0x309190319130931090319380913090b880b3
private theorem box11654_8_gram17_checked : box11654_8_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box11654_8_gram17_run (by decide +kernel)

private def box11654_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram16_right.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063a09260329041403132b0a490a2908290934063204310609890b680b6b28692864093a0737063a09260329041403182b032b09380431090b680b6b2869286a293409360324361403182b032b09380617060b8619890b680b6b2866032436176b082b032b06170b260613091b8a0b890b860b880b681b3603276b032b0b260b130))).map Grid.toRows)
private def box11654_8_gram18_run0 : Option (Grid 12) := box11654_8_gram18_run0Rows.map Grid.ofRows
private theorem box11654_8_gram18_run0_eq : (box11654_8_gram16_right.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063a09260329041403132b0a490a2908290934063204310609890b680b6b28692864093a0737063a09260329041403182b032b09380431090b680b6b2869286a293409360324361403182b032b09380617060b8619890b680b6b2866032436176b082b032b06170b260613091b8a0b890b860b880b681b3603276b032b0b260b130)) = box11654_8_gram18_run0 := by decide +kernel

private def box11654_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram18_run0.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063a09260329041403132b0a490a2908290934063204310609890b680b6b28692864093a0737063a09260329041403182b032b09380431090b680b6b2869286a293))).map Grid.toRows)
private def box11654_8_gram18_run32 : Option (Grid 12) := box11654_8_gram18_run32Rows.map Grid.ofRows
private theorem box11654_8_gram18_run32_eq : (box11654_8_gram18_run0.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063a09260329041403132b0a490a2908290934063204310609890b680b6b28692864093a0737063a09260329041403182b032b09380431090b680b6b2869286a293)) = box11654_8_gram18_run32 := by decide +kernel

private def box11654_8_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram18_run32.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063))).map Grid.toRows)
private def box11654_8_gram18_run64 : Option (Grid 12) := box11654_8_gram18_run64Rows.map Grid.ofRows
private theorem box11654_8_gram18_run64_eq : (box11654_8_gram18_run32.bind (run row11654Orientation.signs 32 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063)) = box11654_8_gram18_run64 := by decide +kernel

private def box11654_8_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram18_run64.bind (run row11654Orientation.signs 4 0x6043439240626342))).map Grid.toRows)
private def box11654_8_gram18_run96 : Option (Grid 12) := box11654_8_gram18_run96Rows.map Grid.ofRows
private theorem box11654_8_gram18_run96_eq : (box11654_8_gram18_run64.bind (run row11654Orientation.signs 4 0x6043439240626342)) = box11654_8_gram18_run96 := by decide +kernel

private theorem box11654_8_gram18_run : box11654_8_gram16_right.bind (run row11654Orientation.signs 100 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063a09260329041403132b0a490a2908290934063204310609890b680b6b28692864093a0737063a09260329041403182b032b09380431090b680b6b2869286a293409360324361403182b032b09380617060b8619890b680b6b2866032436176b082b032b06170b260613091b8a0b890b860b880b681b3603276b032b0b260b130) = box11654_8_gram18_run96 :=
  run_from_eq row11654Orientation.signs 32 68 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063a09260329041403132b0a490a2908290934063204310609890b680b6b28692864093a0737063a09260329041403182b032b09380431090b680b6b2869286a293409360324361403182b032b09380617060b8619890b680b6b2866032436176b082b032b06170b260613091b8a0b890b860b880b681b3603276b032b0b260b130 box11654_8_gram18_run0_eq (run_from_eq row11654Orientation.signs 32 36 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063a09260329041403132b0a490a2908290934063204310609890b680b6b28692864093a0737063a09260329041403182b032b09380431090b680b6b2869286a293 box11654_8_gram18_run32_eq (run_from_eq row11654Orientation.signs 32 4 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063 box11654_8_gram18_run64_eq (box11654_8_gram18_run96_eq)))

def box11654_8_gram18 : Tree 12 := .close 100 0x60434392406263426042643240313290934043106398609890b680b6928642a5a25442934093603290414031a490a2908290329093404310609890b6928642a5a4954093a0737063a09260329041403132b0a490a2908290934063204310609890b680b6b28692864093a0737063a09260329041403182b032b09380431090b680b6b2869286a293409360324361403182b032b09380617060b8619890b680b6b2866032436176b082b032b06170b260613091b8a0b890b860b880b681b3603276b032b0b260b130
private theorem box11654_8_gram18_checked : box11654_8_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11654_8_gram18_run (by decide +kernel)

def box11654_8_gram16 : Tree 12 := .split 1 0x70b3 0 11 (106238067565622) box11654_8_gram17 box11654_8_gram18
private theorem box11654_8_gram16_checked : box11654_8_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box11654_8_gram16_run box11654_8_gram16_left_eq box11654_8_gram16_right_eq box11654_8_gram17_checked box11654_8_gram18_checked

private def box11654_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram15_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_8_gram19_run0 : Option (Grid 12) := box11654_8_gram19_run0Rows.map Grid.ofRows
private theorem box11654_8_gram19_run0_eq : (box11654_8_gram15_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_8_gram19_run0 := by decide +kernel

private theorem box11654_8_gram19_run : box11654_8_gram15_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_8_gram19_run0 :=
  box11654_8_gram19_run0_eq

def box11654_8_gram19 : Tree 12 := .close 1 0xb083
private theorem box11654_8_gram19_checked : box11654_8_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11654_8_gram19_run (by decide +kernel)

def box11654_8_gram15 : Tree 12 := .split 5 0x4391913090b860b890b6 3 11 (130750570179742) box11654_8_gram16 box11654_8_gram19
private theorem box11654_8_gram15_checked : box11654_8_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11654_8_gram15_run box11654_8_gram15_left_eq box11654_8_gram15_right_eq box11654_8_gram16_checked box11654_8_gram19_checked

private theorem box11654_8_gram20_run : box11654_8_gram14_right.bind (run row11654Orientation.signs 0 0x0) = box11654_8_gram14_right :=
  run_from_zero row11654Orientation.signs 0 box11654_8_gram14_right

private def box11654_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram14_right 0 0 3 11 (131104634060638) false).map Grid.toRows)
private def box11654_8_gram20_left : Option (Grid 12) := box11654_8_gram20_leftRows.map Grid.ofRows
private theorem box11654_8_gram20_left_eq : splitChild? row11654Orientation.signs box11654_8_gram14_right 0 0 3 11 (131104634060638) false = box11654_8_gram20_left := by decide +kernel

private def box11654_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram14_right 0 0 3 11 (131104634060638) true).map Grid.toRows)
private def box11654_8_gram20_right : Option (Grid 12) := box11654_8_gram20_rightRows.map Grid.ofRows
private theorem box11654_8_gram20_right_eq : splitChild? row11654Orientation.signs box11654_8_gram14_right 0 0 3 11 (131104634060638) true = box11654_8_gram20_right := by decide +kernel

private def box11654_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11654_8_gram21_run0 : Option (Grid 12) := box11654_8_gram21_run0Rows.map Grid.ofRows
private theorem box11654_8_gram21_run0_eq : (box11654_8_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230)) = box11654_8_gram21_run0 := by decide +kernel

private theorem box11654_8_gram21_run : box11654_8_gram20_left.bind (run row11654Orientation.signs 2 0x32b0b230) = box11654_8_gram21_run0 :=
  box11654_8_gram21_run0_eq

private def box11654_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram21_run0 0 0 0 11 (173487893389146) false).map Grid.toRows)
private def box11654_8_gram21_left : Option (Grid 12) := box11654_8_gram21_leftRows.map Grid.ofRows
private theorem box11654_8_gram21_left_eq : splitChild? row11654Orientation.signs box11654_8_gram21_run0 0 0 0 11 (173487893389146) false = box11654_8_gram21_left := by decide +kernel

private def box11654_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram21_run0 0 0 0 11 (173487893389146) true).map Grid.toRows)
private def box11654_8_gram21_right : Option (Grid 12) := box11654_8_gram21_rightRows.map Grid.ofRows
private theorem box11654_8_gram21_right_eq : splitChild? row11654Orientation.signs box11654_8_gram21_run0 0 0 0 11 (173487893389146) true = box11654_8_gram21_right := by decide +kernel

private def box11654_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram21_left.bind (run row11654Orientation.signs 32 0x3120219432646493439293426432214092b6b28642a5a254a490a290829092b6b28642a5a0924031a490a290829092b690b6b286a495a07342637063a09243614031829061b892b661326032436132b0a290b2609130813061302130632090b860b890b680b6a073603232b0b26060b8609890b681b370b3603232b0b130))).map Grid.toRows)
private def box11654_8_gram22_run0 : Option (Grid 12) := box11654_8_gram22_run0Rows.map Grid.ofRows
private theorem box11654_8_gram22_run0_eq : (box11654_8_gram21_left.bind (run row11654Orientation.signs 32 0x3120219432646493439293426432214092b6b28642a5a254a490a290829092b6b28642a5a0924031a490a290829092b690b6b286a495a07342637063a09243614031829061b892b661326032436132b0a290b2609130813061302130632090b860b890b680b6a073603232b0b26060b8609890b681b370b3603232b0b130)) = box11654_8_gram22_run0 := by decide +kernel

private def box11654_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram22_run0.bind (run row11654Orientation.signs 31 0x3120219432646493439293426432214092b6b28642a5a254a490a290829092b6b28642a5a0924031a490a290829092b690b6b286a495a07342637063a092))).map Grid.toRows)
private def box11654_8_gram22_run32 : Option (Grid 12) := box11654_8_gram22_run32Rows.map Grid.ofRows
private theorem box11654_8_gram22_run32_eq : (box11654_8_gram22_run0.bind (run row11654Orientation.signs 31 0x3120219432646493439293426432214092b6b28642a5a254a490a290829092b6b28642a5a0924031a490a290829092b690b6b286a495a07342637063a092)) = box11654_8_gram22_run32 := by decide +kernel

private theorem box11654_8_gram22_run : box11654_8_gram21_left.bind (run row11654Orientation.signs 63 0x3120219432646493439293426432214092b6b28642a5a254a490a290829092b6b28642a5a0924031a490a290829092b690b6b286a495a07342637063a09243614031829061b892b661326032436132b0a290b2609130813061302130632090b860b890b680b6a073603232b0b26060b8609890b681b370b3603232b0b130) = box11654_8_gram22_run32 :=
  run_from_eq row11654Orientation.signs 32 31 0x3120219432646493439293426432214092b6b28642a5a254a490a290829092b6b28642a5a0924031a490a290829092b690b6b286a495a07342637063a09243614031829061b892b661326032436132b0a290b2609130813061302130632090b860b890b680b6a073603232b0b26060b8609890b681b370b3603232b0b130 box11654_8_gram22_run0_eq (box11654_8_gram22_run32_eq)

def box11654_8_gram22 : Tree 12 := .close 63 0x3120219432646493439293426432214092b6b28642a5a254a490a290829092b6b28642a5a0924031a490a290829092b690b6b286a495a07342637063a09243614031829061b892b661326032436132b0a290b2609130813061302130632090b860b890b680b6a073603232b0b26060b8609890b681b370b3603232b0b130
private theorem box11654_8_gram22_checked : box11654_8_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box11654_8_gram22_run (by decide +kernel)

private def box11654_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram21_right.bind (run row11654Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11654_8_gram23_run0 : Option (Grid 12) := box11654_8_gram23_run0Rows.map Grid.ofRows
private theorem box11654_8_gram23_run0_eq : (box11654_8_gram21_right.bind (run row11654Orientation.signs 2 0x32b0b230)) = box11654_8_gram23_run0 := by decide +kernel

private theorem box11654_8_gram23_run : box11654_8_gram21_right.bind (run row11654Orientation.signs 2 0x32b0b230) = box11654_8_gram23_run0 :=
  box11654_8_gram23_run0_eq

private def box11654_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram23_run0 0 0 3 11 (113016525908155) false).map Grid.toRows)
private def box11654_8_gram23_left : Option (Grid 12) := box11654_8_gram23_leftRows.map Grid.ofRows
private theorem box11654_8_gram23_left_eq : splitChild? row11654Orientation.signs box11654_8_gram23_run0 0 0 3 11 (113016525908155) false = box11654_8_gram23_left := by decide +kernel

private def box11654_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_8_gram23_run0 0 0 3 11 (113016525908155) true).map Grid.toRows)
private def box11654_8_gram23_right : Option (Grid 12) := box11654_8_gram23_rightRows.map Grid.ofRows
private theorem box11654_8_gram23_right_eq : splitChild? row11654Orientation.signs box11654_8_gram23_run0 0 0 3 11 (113016525908155) true = box11654_8_gram23_right := by decide +kernel

private def box11654_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram23_left.bind (run row11654Orientation.signs 7 0xb280b23082b680b3b26332b0b230))).map Grid.toRows)
private def box11654_8_gram24_run0 : Option (Grid 12) := box11654_8_gram24_run0Rows.map Grid.ofRows
private theorem box11654_8_gram24_run0_eq : (box11654_8_gram23_left.bind (run row11654Orientation.signs 7 0xb280b23082b680b3b26332b0b230)) = box11654_8_gram24_run0 := by decide +kernel

private theorem box11654_8_gram24_run : box11654_8_gram23_left.bind (run row11654Orientation.signs 7 0xb280b23082b680b3b26332b0b230) = box11654_8_gram24_run0 :=
  box11654_8_gram24_run0_eq

def box11654_8_gram24 : Tree 12 := .close 7 0xb280b23082b680b3b26332b0b230
private theorem box11654_8_gram24_checked : box11654_8_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box11654_8_gram24_run (by decide +kernel)

private def box11654_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram23_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130))).map Grid.toRows)
private def box11654_8_gram25_run0 : Option (Grid 12) := box11654_8_gram25_run0Rows.map Grid.ofRows
private theorem box11654_8_gram25_run0_eq : (box11654_8_gram23_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130)) = box11654_8_gram25_run0 := by decide +kernel

private theorem box11654_8_gram25_run : box11654_8_gram23_right.bind (run row11654Orientation.signs 9 0x312021b882b632b6b26363b781b332b0b130) = box11654_8_gram25_run0 :=
  box11654_8_gram25_run0_eq

def box11654_8_gram25 : Tree 12 := .close 9 0x312021b882b632b6b26363b781b332b0b130
private theorem box11654_8_gram25_checked : box11654_8_gram25.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box11654_8_gram25_run (by decide +kernel)

def box11654_8_gram23 : Tree 12 := .split 2 0x32b0b230 3 11 (113016525908155) box11654_8_gram24 box11654_8_gram25
private theorem box11654_8_gram23_checked : box11654_8_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box11654_8_gram23_run box11654_8_gram23_left_eq box11654_8_gram23_right_eq box11654_8_gram24_checked box11654_8_gram25_checked

def box11654_8_gram21 : Tree 12 := .split 2 0x32b0b230 0 11 (173487893389146) box11654_8_gram22 box11654_8_gram23
private theorem box11654_8_gram21_checked : box11654_8_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box11654_8_gram21_run box11654_8_gram21_left_eq box11654_8_gram21_right_eq box11654_8_gram22_checked box11654_8_gram23_checked

private def box11654_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_8_gram20_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_8_gram26_run0 : Option (Grid 12) := box11654_8_gram26_run0Rows.map Grid.ofRows
private theorem box11654_8_gram26_run0_eq : (box11654_8_gram20_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_8_gram26_run0 := by decide +kernel

private theorem box11654_8_gram26_run : box11654_8_gram20_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_8_gram26_run0 :=
  box11654_8_gram26_run0_eq

def box11654_8_gram26 : Tree 12 := .close 1 0x63b7
private theorem box11654_8_gram26_checked : box11654_8_gram26.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box11654_8_gram26_run (by decide +kernel)

def box11654_8_gram20 : Tree 12 := .split 0 0x0 3 11 (131104634060638) box11654_8_gram21 box11654_8_gram26
private theorem box11654_8_gram20_checked : box11654_8_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box11654_8_gram20_run box11654_8_gram20_left_eq box11654_8_gram20_right_eq box11654_8_gram21_checked box11654_8_gram26_checked

def box11654_8_gram14 : Tree 12 := .split 6 0x82b6908382b9a3b893b8b263 0 11 (139862980477384) box11654_8_gram15 box11654_8_gram20
private theorem box11654_8_gram14_checked : box11654_8_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_8_gram14_run box11654_8_gram14_left_eq box11654_8_gram14_right_eq box11654_8_gram15_checked box11654_8_gram20_checked

def box11654_8_gram6 : Tree 12 := .split 0 0x0 3 11 (94928417755673) box11654_8_gram7 box11654_8_gram14
private theorem box11654_8_gram6_checked : box11654_8_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_8_gram6_run box11654_8_gram6_left_eq box11654_8_gram6_right_eq box11654_8_gram7_checked box11654_8_gram14_checked

def box11654_8_gram0 : Tree 12 := .split 2 0xb0836032 0 11 (72613154653861) box11654_8_gram1 box11654_8_gram6
private theorem box11654_8_gram0_checked : box11654_8_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_8_start = true :=
  Tree.checkToFrom_split_eq box11654_8_gram0_run box11654_8_gram0_left_eq box11654_8_gram0_right_eq box11654_8_gram1_checked box11654_8_gram6_checked

def box11654_8 : CoherenceTree 12 := .box box11654_8_gram0

theorem box11654_8_checked : box11654_8.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11654_8_gram0)
    box11654_8_start_eq box11654_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
