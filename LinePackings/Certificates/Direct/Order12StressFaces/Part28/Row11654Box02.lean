module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11654_2_start : Option (Grid 12) := box11654_2_startRows.map Grid.ofRows
private theorem box11654_2_start_eq : (some (angleStart row11654Pattern row11654Cuts (204526754952379, 204896190859312))) = box11654_2_start := by decide +kernel

private def box11654_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_start.bind (run row11654Orientation.signs 3 0xb06360323260))).map Grid.toRows)
private def box11654_2_gram0_run0 : Option (Grid 12) := box11654_2_gram0_run0Rows.map Grid.ofRows
private theorem box11654_2_gram0_run0_eq : (box11654_2_start.bind (run row11654Orientation.signs 3 0xb06360323260)) = box11654_2_gram0_run0 := by decide +kernel

private theorem box11654_2_gram0_run : box11654_2_start.bind (run row11654Orientation.signs 3 0xb06360323260) = box11654_2_gram0_run0 :=
  box11654_2_gram0_run0_eq

private def box11654_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram0_run0 0 0 0 11 (63101753785096) false).map Grid.toRows)
private def box11654_2_gram0_left : Option (Grid 12) := box11654_2_gram0_leftRows.map Grid.ofRows
private theorem box11654_2_gram0_left_eq : splitChild? row11654Orientation.signs box11654_2_gram0_run0 0 0 0 11 (63101753785096) false = box11654_2_gram0_left := by decide +kernel

private def box11654_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram0_run0 0 0 0 11 (63101753785096) true).map Grid.toRows)
private def box11654_2_gram0_right : Option (Grid 12) := box11654_2_gram0_rightRows.map Grid.ofRows
private theorem box11654_2_gram0_right_eq : splitChild? row11654Orientation.signs box11654_2_gram0_run0 0 0 0 11 (63101753785096) true = box11654_2_gram0_right := by decide +kernel

private theorem box11654_2_gram1_run : box11654_2_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_2_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_2_gram0_left

private def box11654_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram0_left 0 0 0 11 (-7795464752012) false).map Grid.toRows)
private def box11654_2_gram1_left : Option (Grid 12) := box11654_2_gram1_leftRows.map Grid.ofRows
private theorem box11654_2_gram1_left_eq : splitChild? row11654Orientation.signs box11654_2_gram0_left 0 0 0 11 (-7795464752012) false = box11654_2_gram1_left := by decide +kernel

private def box11654_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram0_left 0 0 0 11 (-7795464752012) true).map Grid.toRows)
private def box11654_2_gram1_right : Option (Grid 12) := box11654_2_gram1_rightRows.map Grid.ofRows
private theorem box11654_2_gram1_right_eq : splitChild? row11654Orientation.signs box11654_2_gram0_left 0 0 0 11 (-7795464752012) true = box11654_2_gram1_right := by decide +kernel

private def box11654_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram1_left.bind (run row11654Orientation.signs 12 0x931090b8908690b3918381639031613093b860b893b6b380))).map Grid.toRows)
private def box11654_2_gram2_run0 : Option (Grid 12) := box11654_2_gram2_run0Rows.map Grid.ofRows
private theorem box11654_2_gram2_run0_eq : (box11654_2_gram1_left.bind (run row11654Orientation.signs 12 0x931090b8908690b3918381639031613093b860b893b6b380)) = box11654_2_gram2_run0 := by decide +kernel

private theorem box11654_2_gram2_run : box11654_2_gram1_left.bind (run row11654Orientation.signs 12 0x931090b8908690b3918381639031613093b860b893b6b380) = box11654_2_gram2_run0 :=
  box11654_2_gram2_run0_eq

def box11654_2_gram2 : Tree 12 := .close 12 0x931090b8908690b3918381639031613093b860b893b6b380
private theorem box11654_2_gram2_checked : box11654_2_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_2_gram2_run (by decide +kernel)

private def box11654_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram1_right.bind (run row11654Orientation.signs 3 0x938090b890b6))).map Grid.toRows)
private def box11654_2_gram3_run0 : Option (Grid 12) := box11654_2_gram3_run0Rows.map Grid.ofRows
private theorem box11654_2_gram3_run0_eq : (box11654_2_gram1_right.bind (run row11654Orientation.signs 3 0x938090b890b6)) = box11654_2_gram3_run0 := by decide +kernel

private theorem box11654_2_gram3_run : box11654_2_gram1_right.bind (run row11654Orientation.signs 3 0x938090b890b6) = box11654_2_gram3_run0 :=
  box11654_2_gram3_run0_eq

private def box11654_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram3_run0 0 0 3 11 (69637269234728) false).map Grid.toRows)
private def box11654_2_gram3_left : Option (Grid 12) := box11654_2_gram3_leftRows.map Grid.ofRows
private theorem box11654_2_gram3_left_eq : splitChild? row11654Orientation.signs box11654_2_gram3_run0 0 0 3 11 (69637269234728) false = box11654_2_gram3_left := by decide +kernel

private def box11654_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram3_run0 0 0 3 11 (69637269234728) true).map Grid.toRows)
private def box11654_2_gram3_right : Option (Grid 12) := box11654_2_gram3_rightRows.map Grid.ofRows
private theorem box11654_2_gram3_right_eq : splitChild? row11654Orientation.signs box11654_2_gram3_run0 0 0 3 11 (69637269234728) true = box11654_2_gram3_right := by decide +kernel

private def box11654_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram3_left.bind (run row11654Orientation.signs 16 0xb04340914361903140319130613063984398619881939183903193b881b3b130))).map Grid.toRows)
private def box11654_2_gram4_run0 : Option (Grid 12) := box11654_2_gram4_run0Rows.map Grid.ofRows
private theorem box11654_2_gram4_run0_eq : (box11654_2_gram3_left.bind (run row11654Orientation.signs 16 0xb04340914361903140319130613063984398619881939183903193b881b3b130)) = box11654_2_gram4_run0 := by decide +kernel

private theorem box11654_2_gram4_run : box11654_2_gram3_left.bind (run row11654Orientation.signs 16 0xb04340914361903140319130613063984398619881939183903193b881b3b130) = box11654_2_gram4_run0 :=
  box11654_2_gram4_run0_eq

def box11654_2_gram4 : Tree 12 := .close 16 0xb04340914361903140319130613063984398619881939183903193b881b3b130
private theorem box11654_2_gram4_checked : box11654_2_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_2_gram4_run (by decide +kernel)

private def box11654_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram3_right.bind (run row11654Orientation.signs 7 0x9031913093b890b880b3b380b083))).map Grid.toRows)
private def box11654_2_gram5_run0 : Option (Grid 12) := box11654_2_gram5_run0Rows.map Grid.ofRows
private theorem box11654_2_gram5_run0_eq : (box11654_2_gram3_right.bind (run row11654Orientation.signs 7 0x9031913093b890b880b3b380b083)) = box11654_2_gram5_run0 := by decide +kernel

private theorem box11654_2_gram5_run : box11654_2_gram3_right.bind (run row11654Orientation.signs 7 0x9031913093b890b880b3b380b083) = box11654_2_gram5_run0 :=
  box11654_2_gram5_run0_eq

def box11654_2_gram5 : Tree 12 := .close 7 0x9031913093b890b880b3b380b083
private theorem box11654_2_gram5_checked : box11654_2_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_2_gram5_run (by decide +kernel)

def box11654_2_gram3 : Tree 12 := .split 3 0x938090b890b6 3 11 (69637269234728) box11654_2_gram4 box11654_2_gram5
private theorem box11654_2_gram3_checked : box11654_2_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_2_gram3_run box11654_2_gram3_left_eq box11654_2_gram3_right_eq box11654_2_gram4_checked box11654_2_gram5_checked

def box11654_2_gram1 : Tree 12 := .split 0 0x0 0 11 (-7795464752012) box11654_2_gram2 box11654_2_gram3
private theorem box11654_2_gram1_checked : box11654_2_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_2_gram1_run box11654_2_gram1_left_eq box11654_2_gram1_right_eq box11654_2_gram2_checked box11654_2_gram3_checked

private theorem box11654_2_gram6_run : box11654_2_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_2_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_2_gram0_right

private def box11654_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram0_right 0 0 3 11 (95688525046292) false).map Grid.toRows)
private def box11654_2_gram6_left : Option (Grid 12) := box11654_2_gram6_leftRows.map Grid.ofRows
private theorem box11654_2_gram6_left_eq : splitChild? row11654Orientation.signs box11654_2_gram0_right 0 0 3 11 (95688525046292) false = box11654_2_gram6_left := by decide +kernel

private def box11654_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram0_right 0 0 3 11 (95688525046292) true).map Grid.toRows)
private def box11654_2_gram6_right : Option (Grid 12) := box11654_2_gram6_rightRows.map Grid.ofRows
private theorem box11654_2_gram6_right_eq : splitChild? row11654Orientation.signs box11654_2_gram0_right 0 0 3 11 (95688525046292) true = box11654_2_gram6_right := by decide +kernel

private def box11654_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram6_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_2_gram7_run0 : Option (Grid 12) := box11654_2_gram7_run0Rows.map Grid.ofRows
private theorem box11654_2_gram7_run0_eq : (box11654_2_gram6_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_2_gram7_run0 := by decide +kernel

private theorem box11654_2_gram7_run : box11654_2_gram6_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_2_gram7_run0 :=
  box11654_2_gram7_run0_eq

private def box11654_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram7_run0 0 0 0 11 (133998972322204) false).map Grid.toRows)
private def box11654_2_gram7_left : Option (Grid 12) := box11654_2_gram7_leftRows.map Grid.ofRows
private theorem box11654_2_gram7_left_eq : splitChild? row11654Orientation.signs box11654_2_gram7_run0 0 0 0 11 (133998972322204) false = box11654_2_gram7_left := by decide +kernel

private def box11654_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram7_run0 0 0 0 11 (133998972322204) true).map Grid.toRows)
private def box11654_2_gram7_right : Option (Grid 12) := box11654_2_gram7_rightRows.map Grid.ofRows
private theorem box11654_2_gram7_right_eq : splitChild? row11654Orientation.signs box11654_2_gram7_run0 0 0 0 11 (133998972322204) true = box11654_2_gram7_right := by decide +kernel

private def box11654_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram7_left.bind (run row11654Orientation.signs 4 0x326090b860b890b6))).map Grid.toRows)
private def box11654_2_gram8_run0 : Option (Grid 12) := box11654_2_gram8_run0Rows.map Grid.ofRows
private theorem box11654_2_gram8_run0_eq : (box11654_2_gram7_left.bind (run row11654Orientation.signs 4 0x326090b860b890b6)) = box11654_2_gram8_run0 := by decide +kernel

private theorem box11654_2_gram8_run : box11654_2_gram7_left.bind (run row11654Orientation.signs 4 0x326090b860b890b6) = box11654_2_gram8_run0 :=
  box11654_2_gram8_run0_eq

private def box11654_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram8_run0 0 0 3 11 (55721027485089) false).map Grid.toRows)
private def box11654_2_gram8_left : Option (Grid 12) := box11654_2_gram8_leftRows.map Grid.ofRows
private theorem box11654_2_gram8_left_eq : splitChild? row11654Orientation.signs box11654_2_gram8_run0 0 0 3 11 (55721027485089) false = box11654_2_gram8_left := by decide +kernel

private def box11654_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram8_run0 0 0 3 11 (55721027485089) true).map Grid.toRows)
private def box11654_2_gram8_right : Option (Grid 12) := box11654_2_gram8_rightRows.map Grid.ofRows
private theorem box11654_2_gram8_right_eq : splitChild? row11654Orientation.signs box11654_2_gram8_run0 0 0 3 11 (55721027485089) true = box11654_2_gram8_right := by decide +kernel

private def box11654_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram8_left.bind (run row11654Orientation.signs 12 0x64316130639843986198819391838163613093b863b86032))).map Grid.toRows)
private def box11654_2_gram9_run0 : Option (Grid 12) := box11654_2_gram9_run0Rows.map Grid.ofRows
private theorem box11654_2_gram9_run0_eq : (box11654_2_gram8_left.bind (run row11654Orientation.signs 12 0x64316130639843986198819391838163613093b863b86032)) = box11654_2_gram9_run0 := by decide +kernel

private theorem box11654_2_gram9_run : box11654_2_gram8_left.bind (run row11654Orientation.signs 12 0x64316130639843986198819391838163613093b863b86032) = box11654_2_gram9_run0 :=
  box11654_2_gram9_run0_eq

def box11654_2_gram9 : Tree 12 := .close 12 0x64316130639843986198819391838163613093b863b86032
private theorem box11654_2_gram9_checked : box11654_2_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_2_gram9_run (by decide +kernel)

private def box11654_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram8_right.bind (run row11654Orientation.signs 19 0x9321213092b6b2963296923132b091302130321021939183b263816332606130213093b863b8))).map Grid.toRows)
private def box11654_2_gram10_run0 : Option (Grid 12) := box11654_2_gram10_run0Rows.map Grid.ofRows
private theorem box11654_2_gram10_run0_eq : (box11654_2_gram8_right.bind (run row11654Orientation.signs 19 0x9321213092b6b2963296923132b091302130321021939183b263816332606130213093b863b8)) = box11654_2_gram10_run0 := by decide +kernel

private theorem box11654_2_gram10_run : box11654_2_gram8_right.bind (run row11654Orientation.signs 19 0x9321213092b6b2963296923132b091302130321021939183b263816332606130213093b863b8) = box11654_2_gram10_run0 :=
  box11654_2_gram10_run0_eq

def box11654_2_gram10 : Tree 12 := .close 19 0x9321213092b6b2963296923132b091302130321021939183b263816332606130213093b863b8
private theorem box11654_2_gram10_checked : box11654_2_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_2_gram10_run (by decide +kernel)

def box11654_2_gram8 : Tree 12 := .split 4 0x326090b860b890b6 3 11 (55721027485089) box11654_2_gram9 box11654_2_gram10
private theorem box11654_2_gram8_checked : box11654_2_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_2_gram8_run box11654_2_gram8_left_eq box11654_2_gram8_right_eq box11654_2_gram9_checked box11654_2_gram10_checked

private def box11654_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram7_right.bind (run row11654Orientation.signs 10 0xb32032b882b6b082b230b32032b882b682b9b230))).map Grid.toRows)
private def box11654_2_gram11_run0 : Option (Grid 12) := box11654_2_gram11_run0Rows.map Grid.ofRows
private theorem box11654_2_gram11_run0_eq : (box11654_2_gram7_right.bind (run row11654Orientation.signs 10 0xb32032b882b6b082b230b32032b882b682b9b230)) = box11654_2_gram11_run0 := by decide +kernel

private theorem box11654_2_gram11_run : box11654_2_gram7_right.bind (run row11654Orientation.signs 10 0xb32032b882b6b082b230b32032b882b682b9b230) = box11654_2_gram11_run0 :=
  box11654_2_gram11_run0_eq

def box11654_2_gram11 : Tree 12 := .close 10 0xb32032b882b6b082b230b32032b882b682b9b230
private theorem box11654_2_gram11_checked : box11654_2_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box11654_2_gram11_run (by decide +kernel)

def box11654_2_gram7 : Tree 12 := .split 1 0x93b6 0 11 (133998972322204) box11654_2_gram8 box11654_2_gram11
private theorem box11654_2_gram7_checked : box11654_2_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_2_gram7_run box11654_2_gram7_left_eq box11654_2_gram7_right_eq box11654_2_gram8_checked box11654_2_gram11_checked

private def box11654_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram6_right.bind (run row11654Orientation.signs 3 0xa3b893b8a3b7))).map Grid.toRows)
private def box11654_2_gram12_run0 : Option (Grid 12) := box11654_2_gram12_run0Rows.map Grid.ofRows
private theorem box11654_2_gram12_run0_eq : (box11654_2_gram6_right.bind (run row11654Orientation.signs 3 0xa3b893b8a3b7)) = box11654_2_gram12_run0 := by decide +kernel

private theorem box11654_2_gram12_run : box11654_2_gram6_right.bind (run row11654Orientation.signs 3 0xa3b893b8a3b7) = box11654_2_gram12_run0 :=
  box11654_2_gram12_run0_eq

private def box11654_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram12_run0 0 0 0 11 (133998972322204) false).map Grid.toRows)
private def box11654_2_gram12_left : Option (Grid 12) := box11654_2_gram12_leftRows.map Grid.ofRows
private theorem box11654_2_gram12_left_eq : splitChild? row11654Orientation.signs box11654_2_gram12_run0 0 0 0 11 (133998972322204) false = box11654_2_gram12_left := by decide +kernel

private def box11654_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram12_run0 0 0 0 11 (133998972322204) true).map Grid.toRows)
private def box11654_2_gram12_right : Option (Grid 12) := box11654_2_gram12_rightRows.map Grid.ofRows
private theorem box11654_2_gram12_right_eq : splitChild? row11654Orientation.signs box11654_2_gram12_run0 0 0 0 11 (133998972322204) true = box11654_2_gram12_right := by decide +kernel

private def box11654_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram12_left.bind (run row11654Orientation.signs 14 0x403143616198913081b343919380b1309130613090b860b890b6b380))).map Grid.toRows)
private def box11654_2_gram13_run0 : Option (Grid 12) := box11654_2_gram13_run0Rows.map Grid.ofRows
private theorem box11654_2_gram13_run0_eq : (box11654_2_gram12_left.bind (run row11654Orientation.signs 14 0x403143616198913081b343919380b1309130613090b860b890b6b380)) = box11654_2_gram13_run0 := by decide +kernel

private theorem box11654_2_gram13_run : box11654_2_gram12_left.bind (run row11654Orientation.signs 14 0x403143616198913081b343919380b1309130613090b860b890b6b380) = box11654_2_gram13_run0 :=
  box11654_2_gram13_run0_eq

private def box11654_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram13_run0 0 0 3 11 (132133685919492) false).map Grid.toRows)
private def box11654_2_gram13_left : Option (Grid 12) := box11654_2_gram13_leftRows.map Grid.ofRows
private theorem box11654_2_gram13_left_eq : splitChild? row11654Orientation.signs box11654_2_gram13_run0 0 0 3 11 (132133685919492) false = box11654_2_gram13_left := by decide +kernel

private def box11654_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram13_run0 0 0 3 11 (132133685919492) true).map Grid.toRows)
private def box11654_2_gram13_right : Option (Grid 12) := box11654_2_gram13_rightRows.map Grid.ofRows
private theorem box11654_2_gram13_right_eq : splitChild? row11654Orientation.signs box11654_2_gram13_run0 0 0 3 11 (132133685919492) true = box11654_2_gram13_right := by decide +kernel

private def box11654_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram13_left.bind (run row11654Orientation.signs 31 0x42a5a293a48392634263849032909340431090b64063603290414031329043106098406360329041403132604310406360324361326063b8619881b3b130))).map Grid.toRows)
private def box11654_2_gram14_run0 : Option (Grid 12) := box11654_2_gram14_run0Rows.map Grid.ofRows
private theorem box11654_2_gram14_run0_eq : (box11654_2_gram13_left.bind (run row11654Orientation.signs 31 0x42a5a293a48392634263849032909340431090b64063603290414031329043106098406360329041403132604310406360324361326063b8619881b3b130)) = box11654_2_gram14_run0 := by decide +kernel

private theorem box11654_2_gram14_run : box11654_2_gram13_left.bind (run row11654Orientation.signs 31 0x42a5a293a48392634263849032909340431090b64063603290414031329043106098406360329041403132604310406360324361326063b8619881b3b130) = box11654_2_gram14_run0 :=
  box11654_2_gram14_run0_eq

def box11654_2_gram14 : Tree 12 := .close 31 0x42a5a293a48392634263849032909340431090b64063603290414031329043106098406360329041403132604310406360324361326063b8619881b3b130
private theorem box11654_2_gram14_checked : box11654_2_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box11654_2_gram14_run (by decide +kernel)

private def box11654_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram13_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_2_gram15_run0 : Option (Grid 12) := box11654_2_gram15_run0Rows.map Grid.ofRows
private theorem box11654_2_gram15_run0_eq : (box11654_2_gram13_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_2_gram15_run0 := by decide +kernel

private theorem box11654_2_gram15_run : box11654_2_gram13_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_2_gram15_run0 :=
  box11654_2_gram15_run0_eq

def box11654_2_gram15 : Tree 12 := .close 1 0xb083
private theorem box11654_2_gram15_checked : box11654_2_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box11654_2_gram15_run (by decide +kernel)

def box11654_2_gram13 : Tree 12 := .split 14 0x403143616198913081b343919380b1309130613090b860b890b6b380 3 11 (132133685919492) box11654_2_gram14 box11654_2_gram15
private theorem box11654_2_gram13_checked : box11654_2_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box11654_2_gram13_run box11654_2_gram13_left_eq box11654_2_gram13_right_eq box11654_2_gram14_checked box11654_2_gram15_checked

private def box11654_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram12_right.bind (run row11654Orientation.signs 1 0xa0b8))).map Grid.toRows)
private def box11654_2_gram16_run0 : Option (Grid 12) := box11654_2_gram16_run0Rows.map Grid.ofRows
private theorem box11654_2_gram16_run0_eq : (box11654_2_gram12_right.bind (run row11654Orientation.signs 1 0xa0b8)) = box11654_2_gram16_run0 := by decide +kernel

private theorem box11654_2_gram16_run : box11654_2_gram12_right.bind (run row11654Orientation.signs 1 0xa0b8) = box11654_2_gram16_run0 :=
  box11654_2_gram16_run0_eq

private def box11654_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram16_run0 0 0 3 11 (135656022607495) false).map Grid.toRows)
private def box11654_2_gram16_left : Option (Grid 12) := box11654_2_gram16_leftRows.map Grid.ofRows
private theorem box11654_2_gram16_left_eq : splitChild? row11654Orientation.signs box11654_2_gram16_run0 0 0 3 11 (135656022607495) false = box11654_2_gram16_left := by decide +kernel

private def box11654_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram16_run0 0 0 3 11 (135656022607495) true).map Grid.toRows)
private def box11654_2_gram16_right : Option (Grid 12) := box11654_2_gram16_rightRows.map Grid.ofRows
private theorem box11654_2_gram16_right_eq : splitChild? row11654Orientation.signs box11654_2_gram16_run0 0 0 3 11 (135656022607495) true = box11654_2_gram16_right := by decide +kernel

private def box11654_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram16_left.bind (run row11654Orientation.signs 3 0x82b9ba73b230))).map Grid.toRows)
private def box11654_2_gram17_run0 : Option (Grid 12) := box11654_2_gram17_run0Rows.map Grid.ofRows
private theorem box11654_2_gram17_run0_eq : (box11654_2_gram16_left.bind (run row11654Orientation.signs 3 0x82b9ba73b230)) = box11654_2_gram17_run0 := by decide +kernel

private theorem box11654_2_gram17_run : box11654_2_gram16_left.bind (run row11654Orientation.signs 3 0x82b9ba73b230) = box11654_2_gram17_run0 :=
  box11654_2_gram17_run0_eq

private def box11654_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram17_run0 0 0 0 11 (169447581590758) false).map Grid.toRows)
private def box11654_2_gram17_left : Option (Grid 12) := box11654_2_gram17_leftRows.map Grid.ofRows
private theorem box11654_2_gram17_left_eq : splitChild? row11654Orientation.signs box11654_2_gram17_run0 0 0 0 11 (169447581590758) false = box11654_2_gram17_left := by decide +kernel

private def box11654_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_2_gram17_run0 0 0 0 11 (169447581590758) true).map Grid.toRows)
private def box11654_2_gram17_right : Option (Grid 12) := box11654_2_gram17_rightRows.map Grid.ofRows
private theorem box11654_2_gram17_right_eq : splitChild? row11654Orientation.signs box11654_2_gram17_run0 0 0 0 11 (169447581590758) true = box11654_2_gram17_right := by decide +kernel

private def box11654_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram17_left.bind (run row11654Orientation.signs 32 0xa254a4834263a392a4524361932132b08490a2902140613021306320421090b860b8619890b680b69286b086a073426370634063a092913260324361403132b0a2908290b260813061302130632090b860b892b682b690b680b6b086a0737063a0926032436132b0a290b2606130632090b860b86098a0b790b681b370b3603232b0b130))).map Grid.toRows)
private def box11654_2_gram18_run0 : Option (Grid 12) := box11654_2_gram18_run0Rows.map Grid.ofRows
private theorem box11654_2_gram18_run0_eq : (box11654_2_gram17_left.bind (run row11654Orientation.signs 32 0xa254a4834263a392a4524361932132b08490a2902140613021306320421090b860b8619890b680b69286b086a073426370634063a092913260324361403132b0a2908290b260813061302130632090b860b892b682b690b680b6b086a0737063a0926032436132b0a290b2606130632090b860b86098a0b790b681b370b3603232b0b130)) = box11654_2_gram18_run0 := by decide +kernel

private def box11654_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram18_run0.bind (run row11654Orientation.signs 32 0xa254a4834263a392a4524361932132b08490a2902140613021306320421090b860b8619890b680b69286b086a073426370634063a092913260324361403132b0a2908290))).map Grid.toRows)
private def box11654_2_gram18_run32 : Option (Grid 12) := box11654_2_gram18_run32Rows.map Grid.ofRows
private theorem box11654_2_gram18_run32_eq : (box11654_2_gram18_run0.bind (run row11654Orientation.signs 32 0xa254a4834263a392a4524361932132b08490a2902140613021306320421090b860b8619890b680b69286b086a073426370634063a092913260324361403132b0a2908290)) = box11654_2_gram18_run32 := by decide +kernel

private def box11654_2_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram18_run32.bind (run row11654Orientation.signs 2 0xa254a483))).map Grid.toRows)
private def box11654_2_gram18_run64 : Option (Grid 12) := box11654_2_gram18_run64Rows.map Grid.ofRows
private theorem box11654_2_gram18_run64_eq : (box11654_2_gram18_run32.bind (run row11654Orientation.signs 2 0xa254a483)) = box11654_2_gram18_run64 := by decide +kernel

private theorem box11654_2_gram18_run : box11654_2_gram17_left.bind (run row11654Orientation.signs 66 0xa254a4834263a392a4524361932132b08490a2902140613021306320421090b860b8619890b680b69286b086a073426370634063a092913260324361403132b0a2908290b260813061302130632090b860b892b682b690b680b6b086a0737063a0926032436132b0a290b2606130632090b860b86098a0b790b681b370b3603232b0b130) = box11654_2_gram18_run64 :=
  run_from_eq row11654Orientation.signs 32 34 0xa254a4834263a392a4524361932132b08490a2902140613021306320421090b860b8619890b680b69286b086a073426370634063a092913260324361403132b0a2908290b260813061302130632090b860b892b682b690b680b6b086a0737063a0926032436132b0a290b2606130632090b860b86098a0b790b681b370b3603232b0b130 box11654_2_gram18_run0_eq (run_from_eq row11654Orientation.signs 32 2 0xa254a4834263a392a4524361932132b08490a2902140613021306320421090b860b8619890b680b69286b086a073426370634063a092913260324361403132b0a2908290 box11654_2_gram18_run32_eq (box11654_2_gram18_run64_eq))

def box11654_2_gram18 : Tree 12 := .close 66 0xa254a4834263a392a4524361932132b08490a2902140613021306320421090b860b8619890b680b69286b086a073426370634063a092913260324361403132b0a2908290b260813061302130632090b860b892b682b690b680b6b086a0737063a0926032436132b0a290b2606130632090b860b86098a0b790b681b370b3603232b0b130
private theorem box11654_2_gram18_checked : box11654_2_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box11654_2_gram18_run (by decide +kernel)

private def box11654_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram17_right.bind (run row11654Orientation.signs 32 0x42a5a493a2934293926393b2a3929382b37282b172b1436172b0b280326061302130632060b8609892b682b68096b286829090b8609890b66092908290b882b672b6603232b0b230b130))).map Grid.toRows)
private def box11654_2_gram19_run0 : Option (Grid 12) := box11654_2_gram19_run0Rows.map Grid.ofRows
private theorem box11654_2_gram19_run0_eq : (box11654_2_gram17_right.bind (run row11654Orientation.signs 32 0x42a5a493a2934293926393b2a3929382b37282b172b1436172b0b280326061302130632060b8609892b682b68096b286829090b8609890b66092908290b882b672b6603232b0b230b130)) = box11654_2_gram19_run0 := by decide +kernel

private def box11654_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram19_run0.bind (run row11654Orientation.signs 5 0x42a5a493a29342939263))).map Grid.toRows)
private def box11654_2_gram19_run32 : Option (Grid 12) := box11654_2_gram19_run32Rows.map Grid.ofRows
private theorem box11654_2_gram19_run32_eq : (box11654_2_gram19_run0.bind (run row11654Orientation.signs 5 0x42a5a493a29342939263)) = box11654_2_gram19_run32 := by decide +kernel

private theorem box11654_2_gram19_run : box11654_2_gram17_right.bind (run row11654Orientation.signs 37 0x42a5a493a2934293926393b2a3929382b37282b172b1436172b0b280326061302130632060b8609892b682b68096b286829090b8609890b66092908290b882b672b6603232b0b230b130) = box11654_2_gram19_run32 :=
  run_from_eq row11654Orientation.signs 32 5 0x42a5a493a2934293926393b2a3929382b37282b172b1436172b0b280326061302130632060b8609892b682b68096b286829090b8609890b66092908290b882b672b6603232b0b230b130 box11654_2_gram19_run0_eq (box11654_2_gram19_run32_eq)

def box11654_2_gram19 : Tree 12 := .close 37 0x42a5a493a2934293926393b2a3929382b37282b172b1436172b0b280326061302130632060b8609892b682b68096b286829090b8609890b66092908290b882b672b6603232b0b230b130
private theorem box11654_2_gram19_checked : box11654_2_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11654_2_gram19_run (by decide +kernel)

def box11654_2_gram17 : Tree 12 := .split 3 0x82b9ba73b230 0 11 (169447581590758) box11654_2_gram18 box11654_2_gram19
private theorem box11654_2_gram17_checked : box11654_2_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box11654_2_gram17_run box11654_2_gram17_left_eq box11654_2_gram17_right_eq box11654_2_gram18_checked box11654_2_gram19_checked

private def box11654_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_2_gram16_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_2_gram20_run0 : Option (Grid 12) := box11654_2_gram20_run0Rows.map Grid.ofRows
private theorem box11654_2_gram20_run0_eq : (box11654_2_gram16_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_2_gram20_run0 := by decide +kernel

private theorem box11654_2_gram20_run : box11654_2_gram16_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_2_gram20_run0 :=
  box11654_2_gram20_run0_eq

def box11654_2_gram20 : Tree 12 := .close 1 0x63b7
private theorem box11654_2_gram20_checked : box11654_2_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box11654_2_gram20_run (by decide +kernel)

def box11654_2_gram16 : Tree 12 := .split 1 0xa0b8 3 11 (135656022607495) box11654_2_gram17 box11654_2_gram20
private theorem box11654_2_gram16_checked : box11654_2_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box11654_2_gram16_run box11654_2_gram16_left_eq box11654_2_gram16_right_eq box11654_2_gram17_checked box11654_2_gram20_checked

def box11654_2_gram12 : Tree 12 := .split 3 0xa3b893b8a3b7 0 11 (133998972322204) box11654_2_gram13 box11654_2_gram16
private theorem box11654_2_gram12_checked : box11654_2_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_2_gram12_run box11654_2_gram12_left_eq box11654_2_gram12_right_eq box11654_2_gram13_checked box11654_2_gram16_checked

def box11654_2_gram6 : Tree 12 := .split 0 0x0 3 11 (95688525046292) box11654_2_gram7 box11654_2_gram12
private theorem box11654_2_gram6_checked : box11654_2_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_2_gram6_run box11654_2_gram6_left_eq box11654_2_gram6_right_eq box11654_2_gram7_checked box11654_2_gram12_checked

def box11654_2_gram0 : Tree 12 := .split 3 0xb06360323260 0 11 (63101753785096) box11654_2_gram1 box11654_2_gram6
private theorem box11654_2_gram0_checked : box11654_2_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_2_start = true :=
  Tree.checkToFrom_split_eq box11654_2_gram0_run box11654_2_gram0_left_eq box11654_2_gram0_right_eq box11654_2_gram1_checked box11654_2_gram6_checked

def box11654_2 : CoherenceTree 12 := .box box11654_2_gram0

theorem box11654_2_checked : box11654_2.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11654_2_gram0)
    box11654_2_start_eq box11654_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
