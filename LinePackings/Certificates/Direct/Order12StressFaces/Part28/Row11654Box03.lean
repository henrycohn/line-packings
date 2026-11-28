module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11654_3_start : Option (Grid 12) := box11654_3_startRows.map Grid.ofRows
private theorem box11654_3_start_eq : (some (angleStart row11654Pattern row11654Cuts (204896190859312, 205265626766245))) = box11654_3_start := by decide +kernel

private def box11654_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_start.bind (run row11654Orientation.signs 3 0xb06360323260))).map Grid.toRows)
private def box11654_3_gram0_run0 : Option (Grid 12) := box11654_3_gram0_run0Rows.map Grid.ofRows
private theorem box11654_3_gram0_run0_eq : (box11654_3_start.bind (run row11654Orientation.signs 3 0xb06360323260)) = box11654_3_gram0_run0 := by decide +kernel

private theorem box11654_3_gram0_run : box11654_3_start.bind (run row11654Orientation.signs 3 0xb06360323260) = box11654_3_gram0_run0 :=
  box11654_3_gram0_run0_eq

private def box11654_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram0_run0 0 0 0 11 (64646179830609) false).map Grid.toRows)
private def box11654_3_gram0_left : Option (Grid 12) := box11654_3_gram0_leftRows.map Grid.ofRows
private theorem box11654_3_gram0_left_eq : splitChild? row11654Orientation.signs box11654_3_gram0_run0 0 0 0 11 (64646179830609) false = box11654_3_gram0_left := by decide +kernel

private def box11654_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram0_run0 0 0 0 11 (64646179830609) true).map Grid.toRows)
private def box11654_3_gram0_right : Option (Grid 12) := box11654_3_gram0_rightRows.map Grid.ofRows
private theorem box11654_3_gram0_right_eq : splitChild? row11654Orientation.signs box11654_3_gram0_run0 0 0 0 11 (64646179830609) true = box11654_3_gram0_right := by decide +kernel

private theorem box11654_3_gram1_run : box11654_3_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_3_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_3_gram0_left

private def box11654_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram0_left 0 0 0 11 (-5663543637209) false).map Grid.toRows)
private def box11654_3_gram1_left : Option (Grid 12) := box11654_3_gram1_leftRows.map Grid.ofRows
private theorem box11654_3_gram1_left_eq : splitChild? row11654Orientation.signs box11654_3_gram0_left 0 0 0 11 (-5663543637209) false = box11654_3_gram1_left := by decide +kernel

private def box11654_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram0_left 0 0 0 11 (-5663543637209) true).map Grid.toRows)
private def box11654_3_gram1_right : Option (Grid 12) := box11654_3_gram1_rightRows.map Grid.ofRows
private theorem box11654_3_gram1_right_eq : splitChild? row11654Orientation.signs box11654_3_gram0_left 0 0 0 11 (-5663543637209) true = box11654_3_gram1_right := by decide +kernel

private def box11654_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram1_left.bind (run row11654Orientation.signs 12 0x931090b8908690b3918381639031613093b860b893b6b380))).map Grid.toRows)
private def box11654_3_gram2_run0 : Option (Grid 12) := box11654_3_gram2_run0Rows.map Grid.ofRows
private theorem box11654_3_gram2_run0_eq : (box11654_3_gram1_left.bind (run row11654Orientation.signs 12 0x931090b8908690b3918381639031613093b860b893b6b380)) = box11654_3_gram2_run0 := by decide +kernel

private theorem box11654_3_gram2_run : box11654_3_gram1_left.bind (run row11654Orientation.signs 12 0x931090b8908690b3918381639031613093b860b893b6b380) = box11654_3_gram2_run0 :=
  box11654_3_gram2_run0_eq

def box11654_3_gram2 : Tree 12 := .close 12 0x931090b8908690b3918381639031613093b860b893b6b380
private theorem box11654_3_gram2_checked : box11654_3_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_3_gram2_run (by decide +kernel)

private def box11654_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram1_right.bind (run row11654Orientation.signs 5 0x938090b860b890b6b380))).map Grid.toRows)
private def box11654_3_gram3_run0 : Option (Grid 12) := box11654_3_gram3_run0Rows.map Grid.ofRows
private theorem box11654_3_gram3_run0_eq : (box11654_3_gram1_right.bind (run row11654Orientation.signs 5 0x938090b860b890b6b380)) = box11654_3_gram3_run0 := by decide +kernel

private theorem box11654_3_gram3_run : box11654_3_gram1_right.bind (run row11654Orientation.signs 5 0x938090b860b890b6b380) = box11654_3_gram3_run0 :=
  box11654_3_gram3_run0_eq

private def box11654_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram3_run0 0 0 3 11 (70334697496749) false).map Grid.toRows)
private def box11654_3_gram3_left : Option (Grid 12) := box11654_3_gram3_leftRows.map Grid.ofRows
private theorem box11654_3_gram3_left_eq : splitChild? row11654Orientation.signs box11654_3_gram3_run0 0 0 3 11 (70334697496749) false = box11654_3_gram3_left := by decide +kernel

private def box11654_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram3_run0 0 0 3 11 (70334697496749) true).map Grid.toRows)
private def box11654_3_gram3_right : Option (Grid 12) := box11654_3_gram3_rightRows.map Grid.ofRows
private theorem box11654_3_gram3_right_eq : splitChild? row11654Orientation.signs box11654_3_gram3_run0 0 0 3 11 (70334697496749) true = box11654_3_gram3_right := by decide +kernel

private def box11654_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram3_left.bind (run row11654Orientation.signs 16 0xb04340914361903140319130613063984398619881939183903193b881b3b130))).map Grid.toRows)
private def box11654_3_gram4_run0 : Option (Grid 12) := box11654_3_gram4_run0Rows.map Grid.ofRows
private theorem box11654_3_gram4_run0_eq : (box11654_3_gram3_left.bind (run row11654Orientation.signs 16 0xb04340914361903140319130613063984398619881939183903193b881b3b130)) = box11654_3_gram4_run0 := by decide +kernel

private theorem box11654_3_gram4_run : box11654_3_gram3_left.bind (run row11654Orientation.signs 16 0xb04340914361903140319130613063984398619881939183903193b881b3b130) = box11654_3_gram4_run0 :=
  box11654_3_gram4_run0_eq

def box11654_3_gram4 : Tree 12 := .close 16 0xb04340914361903140319130613063984398619881939183903193b881b3b130
private theorem box11654_3_gram4_checked : box11654_3_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_3_gram4_run (by decide +kernel)

private def box11654_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram3_right.bind (run row11654Orientation.signs 6 0x9031913093b890b880b3b083))).map Grid.toRows)
private def box11654_3_gram5_run0 : Option (Grid 12) := box11654_3_gram5_run0Rows.map Grid.ofRows
private theorem box11654_3_gram5_run0_eq : (box11654_3_gram3_right.bind (run row11654Orientation.signs 6 0x9031913093b890b880b3b083)) = box11654_3_gram5_run0 := by decide +kernel

private theorem box11654_3_gram5_run : box11654_3_gram3_right.bind (run row11654Orientation.signs 6 0x9031913093b890b880b3b083) = box11654_3_gram5_run0 :=
  box11654_3_gram5_run0_eq

def box11654_3_gram5 : Tree 12 := .close 6 0x9031913093b890b880b3b083
private theorem box11654_3_gram5_checked : box11654_3_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_3_gram5_run (by decide +kernel)

def box11654_3_gram3 : Tree 12 := .split 5 0x938090b860b890b6b380 3 11 (70334697496749) box11654_3_gram4 box11654_3_gram5
private theorem box11654_3_gram3_checked : box11654_3_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_3_gram3_run box11654_3_gram3_left_eq box11654_3_gram3_right_eq box11654_3_gram4_checked box11654_3_gram5_checked

def box11654_3_gram1 : Tree 12 := .split 0 0x0 0 11 (-5663543637209) box11654_3_gram2 box11654_3_gram3
private theorem box11654_3_gram1_checked : box11654_3_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_3_gram1_run box11654_3_gram1_left_eq box11654_3_gram1_right_eq box11654_3_gram2_checked box11654_3_gram3_checked

private theorem box11654_3_gram6_run : box11654_3_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_3_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_3_gram0_right

private def box11654_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram0_right 0 0 3 11 (95568913303728) false).map Grid.toRows)
private def box11654_3_gram6_left : Option (Grid 12) := box11654_3_gram6_leftRows.map Grid.ofRows
private theorem box11654_3_gram6_left_eq : splitChild? row11654Orientation.signs box11654_3_gram0_right 0 0 3 11 (95568913303728) false = box11654_3_gram6_left := by decide +kernel

private def box11654_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram0_right 0 0 3 11 (95568913303728) true).map Grid.toRows)
private def box11654_3_gram6_right : Option (Grid 12) := box11654_3_gram6_rightRows.map Grid.ofRows
private theorem box11654_3_gram6_right_eq : splitChild? row11654Orientation.signs box11654_3_gram0_right 0 0 3 11 (95568913303728) true = box11654_3_gram6_right := by decide +kernel

private def box11654_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram6_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_3_gram7_run0 : Option (Grid 12) := box11654_3_gram7_run0Rows.map Grid.ofRows
private theorem box11654_3_gram7_run0_eq : (box11654_3_gram6_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_3_gram7_run0 := by decide +kernel

private theorem box11654_3_gram7_run : box11654_3_gram6_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_3_gram7_run0 :=
  box11654_3_gram7_run0_eq

private def box11654_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram7_run0 0 0 0 11 (134955903298427) false).map Grid.toRows)
private def box11654_3_gram7_left : Option (Grid 12) := box11654_3_gram7_leftRows.map Grid.ofRows
private theorem box11654_3_gram7_left_eq : splitChild? row11654Orientation.signs box11654_3_gram7_run0 0 0 0 11 (134955903298427) false = box11654_3_gram7_left := by decide +kernel

private def box11654_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram7_run0 0 0 0 11 (134955903298427) true).map Grid.toRows)
private def box11654_3_gram7_right : Option (Grid 12) := box11654_3_gram7_rightRows.map Grid.ofRows
private theorem box11654_3_gram7_right_eq : splitChild? row11654Orientation.signs box11654_3_gram7_run0 0 0 0 11 (134955903298427) true = box11654_3_gram7_right := by decide +kernel

private def box11654_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram7_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6))).map Grid.toRows)
private def box11654_3_gram8_run0 : Option (Grid 12) := box11654_3_gram8_run0Rows.map Grid.ofRows
private theorem box11654_3_gram8_run0_eq : (box11654_3_gram7_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6)) = box11654_3_gram8_run0 := by decide +kernel

private theorem box11654_3_gram8_run : box11654_3_gram7_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6) = box11654_3_gram8_run0 :=
  box11654_3_gram8_run0_eq

private def box11654_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram8_run0 0 0 3 11 (56198589230185) false).map Grid.toRows)
private def box11654_3_gram8_left : Option (Grid 12) := box11654_3_gram8_leftRows.map Grid.ofRows
private theorem box11654_3_gram8_left_eq : splitChild? row11654Orientation.signs box11654_3_gram8_run0 0 0 3 11 (56198589230185) false = box11654_3_gram8_left := by decide +kernel

private def box11654_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram8_run0 0 0 3 11 (56198589230185) true).map Grid.toRows)
private def box11654_3_gram8_right : Option (Grid 12) := box11654_3_gram8_rightRows.map Grid.ofRows
private theorem box11654_3_gram8_right_eq : splitChild? row11654Orientation.signs box11654_3_gram8_run0 0 0 3 11 (56198589230185) true = box11654_3_gram8_right := by decide +kernel

private def box11654_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram8_left.bind (run row11654Orientation.signs 14 0x64316130639843986198819391838163613093b863b8603232b0b230))).map Grid.toRows)
private def box11654_3_gram9_run0 : Option (Grid 12) := box11654_3_gram9_run0Rows.map Grid.ofRows
private theorem box11654_3_gram9_run0_eq : (box11654_3_gram8_left.bind (run row11654Orientation.signs 14 0x64316130639843986198819391838163613093b863b8603232b0b230)) = box11654_3_gram9_run0 := by decide +kernel

private theorem box11654_3_gram9_run : box11654_3_gram8_left.bind (run row11654Orientation.signs 14 0x64316130639843986198819391838163613093b863b8603232b0b230) = box11654_3_gram9_run0 :=
  box11654_3_gram9_run0_eq

def box11654_3_gram9 : Tree 12 := .close 14 0x64316130639843986198819391838163613093b863b8603232b0b230
private theorem box11654_3_gram9_checked : box11654_3_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_3_gram9_run (by decide +kernel)

private def box11654_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram8_right.bind (run row11654Orientation.signs 24 0x92319321213092b6b29632962193923132b0913021303210639821939183b263816332606130213093b863b8603232b0))).map Grid.toRows)
private def box11654_3_gram10_run0 : Option (Grid 12) := box11654_3_gram10_run0Rows.map Grid.ofRows
private theorem box11654_3_gram10_run0_eq : (box11654_3_gram8_right.bind (run row11654Orientation.signs 24 0x92319321213092b6b29632962193923132b0913021303210639821939183b263816332606130213093b863b8603232b0)) = box11654_3_gram10_run0 := by decide +kernel

private theorem box11654_3_gram10_run : box11654_3_gram8_right.bind (run row11654Orientation.signs 24 0x92319321213092b6b29632962193923132b0913021303210639821939183b263816332606130213093b863b8603232b0) = box11654_3_gram10_run0 :=
  box11654_3_gram10_run0_eq

def box11654_3_gram10 : Tree 12 := .close 24 0x92319321213092b6b29632962193923132b0913021303210639821939183b263816332606130213093b863b8603232b0
private theorem box11654_3_gram10_checked : box11654_3_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_3_gram10_run (by decide +kernel)

def box11654_3_gram8 : Tree 12 := .split 4 0xb26090b860b890b6 3 11 (56198589230185) box11654_3_gram9 box11654_3_gram10
private theorem box11654_3_gram8_checked : box11654_3_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_3_gram8_run box11654_3_gram8_left_eq box11654_3_gram8_right_eq box11654_3_gram9_checked box11654_3_gram10_checked

private def box11654_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram7_right.bind (run row11654Orientation.signs 15 0xb08282b1b230b1302130b32032b882b6b082b230b32032b882b682b9b230))).map Grid.toRows)
private def box11654_3_gram11_run0 : Option (Grid 12) := box11654_3_gram11_run0Rows.map Grid.ofRows
private theorem box11654_3_gram11_run0_eq : (box11654_3_gram7_right.bind (run row11654Orientation.signs 15 0xb08282b1b230b1302130b32032b882b6b082b230b32032b882b682b9b230)) = box11654_3_gram11_run0 := by decide +kernel

private theorem box11654_3_gram11_run : box11654_3_gram7_right.bind (run row11654Orientation.signs 15 0xb08282b1b230b1302130b32032b882b6b082b230b32032b882b682b9b230) = box11654_3_gram11_run0 :=
  box11654_3_gram11_run0_eq

def box11654_3_gram11 : Tree 12 := .close 15 0xb08282b1b230b1302130b32032b882b6b082b230b32032b882b682b9b230
private theorem box11654_3_gram11_checked : box11654_3_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11654_3_gram11_run (by decide +kernel)

def box11654_3_gram7 : Tree 12 := .split 1 0x93b6 0 11 (134955903298427) box11654_3_gram8 box11654_3_gram11
private theorem box11654_3_gram7_checked : box11654_3_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_3_gram7_run box11654_3_gram7_left_eq box11654_3_gram7_right_eq box11654_3_gram8_checked box11654_3_gram11_checked

private def box11654_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram6_right.bind (run row11654Orientation.signs 4 0x908382b993b8b263))).map Grid.toRows)
private def box11654_3_gram12_run0 : Option (Grid 12) := box11654_3_gram12_run0Rows.map Grid.ofRows
private theorem box11654_3_gram12_run0_eq : (box11654_3_gram6_right.bind (run row11654Orientation.signs 4 0x908382b993b8b263)) = box11654_3_gram12_run0 := by decide +kernel

private theorem box11654_3_gram12_run : box11654_3_gram6_right.bind (run row11654Orientation.signs 4 0x908382b993b8b263) = box11654_3_gram12_run0 :=
  box11654_3_gram12_run0_eq

private def box11654_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram12_run0 0 0 0 11 (134955903298427) false).map Grid.toRows)
private def box11654_3_gram12_left : Option (Grid 12) := box11654_3_gram12_leftRows.map Grid.ofRows
private theorem box11654_3_gram12_left_eq : splitChild? row11654Orientation.signs box11654_3_gram12_run0 0 0 0 11 (134955903298427) false = box11654_3_gram12_left := by decide +kernel

private def box11654_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram12_run0 0 0 0 11 (134955903298427) true).map Grid.toRows)
private def box11654_3_gram12_right : Option (Grid 12) := box11654_3_gram12_rightRows.map Grid.ofRows
private theorem box11654_3_gram12_right_eq : splitChild? row11654Orientation.signs box11654_3_gram12_run0 0 0 0 11 (134955903298427) true = box11654_3_gram12_right := by decide +kernel

private def box11654_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram12_left.bind (run row11654Orientation.signs 9 0x913082b643919380b260913090b860b890b6))).map Grid.toRows)
private def box11654_3_gram13_run0 : Option (Grid 12) := box11654_3_gram13_run0Rows.map Grid.ofRows
private theorem box11654_3_gram13_run0_eq : (box11654_3_gram12_left.bind (run row11654Orientation.signs 9 0x913082b643919380b260913090b860b890b6)) = box11654_3_gram13_run0 := by decide +kernel

private theorem box11654_3_gram13_run : box11654_3_gram12_left.bind (run row11654Orientation.signs 9 0x913082b643919380b260913090b860b890b6) = box11654_3_gram13_run0 :=
  box11654_3_gram13_run0_eq

private def box11654_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram13_run0 0 0 3 11 (132006349303241) false).map Grid.toRows)
private def box11654_3_gram13_left : Option (Grid 12) := box11654_3_gram13_leftRows.map Grid.ofRows
private theorem box11654_3_gram13_left_eq : splitChild? row11654Orientation.signs box11654_3_gram13_run0 0 0 3 11 (132006349303241) false = box11654_3_gram13_left := by decide +kernel

private def box11654_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram13_run0 0 0 3 11 (132006349303241) true).map Grid.toRows)
private def box11654_3_gram13_right : Option (Grid 12) := box11654_3_gram13_rightRows.map Grid.ofRows
private theorem box11654_3_gram13_right_eq : splitChild? row11654Orientation.signs box11654_3_gram13_run0 0 0 3 11 (132006349303241) true = box11654_3_gram13_right := by decide +kernel

private def box11654_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram13_left.bind (run row11654Orientation.signs 6 0x40314361619881b361b3b130))).map Grid.toRows)
private def box11654_3_gram14_run0 : Option (Grid 12) := box11654_3_gram14_run0Rows.map Grid.ofRows
private theorem box11654_3_gram14_run0_eq : (box11654_3_gram13_left.bind (run row11654Orientation.signs 6 0x40314361619881b361b3b130)) = box11654_3_gram14_run0 := by decide +kernel

private theorem box11654_3_gram14_run : box11654_3_gram13_left.bind (run row11654Orientation.signs 6 0x40314361619881b361b3b130) = box11654_3_gram14_run0 :=
  box11654_3_gram14_run0_eq

private def box11654_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram14_run0 0 0 0 11 (99801041564518) false).map Grid.toRows)
private def box11654_3_gram14_left : Option (Grid 12) := box11654_3_gram14_leftRows.map Grid.ofRows
private theorem box11654_3_gram14_left_eq : splitChild? row11654Orientation.signs box11654_3_gram14_run0 0 0 0 11 (99801041564518) false = box11654_3_gram14_left := by decide +kernel

private def box11654_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram14_run0 0 0 0 11 (99801041564518) true).map Grid.toRows)
private def box11654_3_gram14_right : Option (Grid 12) := box11654_3_gram14_rightRows.map Grid.ofRows
private theorem box11654_3_gram14_right_eq : splitChild? row11654Orientation.signs box11654_3_gram14_run0 0 0 0 11 (99801041564518) true = box11654_3_gram14_right := by decide +kernel

private def box11654_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram14_left.bind (run row11654Orientation.signs 8 0xb0988093903193809130931090b880b3))).map Grid.toRows)
private def box11654_3_gram15_run0 : Option (Grid 12) := box11654_3_gram15_run0Rows.map Grid.ofRows
private theorem box11654_3_gram15_run0_eq : (box11654_3_gram14_left.bind (run row11654Orientation.signs 8 0xb0988093903193809130931090b880b3)) = box11654_3_gram15_run0 := by decide +kernel

private theorem box11654_3_gram15_run : box11654_3_gram14_left.bind (run row11654Orientation.signs 8 0xb0988093903193809130931090b880b3) = box11654_3_gram15_run0 :=
  box11654_3_gram15_run0_eq

def box11654_3_gram15 : Tree 12 := .close 8 0xb0988093903193809130931090b880b3
private theorem box11654_3_gram15_checked : box11654_3_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box11654_3_gram15_run (by decide +kernel)

private def box11654_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram14_right.bind (run row11654Orientation.signs 32 0xa2544263a452a490a2903290a980431063b890b642a56384a2934293a0934093a483a392a092603290414031932132b02130431084b9a0b8b2869286a29340934361403182b032b0b480938061b8619890b680b6b2866032436182b032b08490b260913090b860b8619884b681b3b430b130))).map Grid.toRows)
private def box11654_3_gram16_run0 : Option (Grid 12) := box11654_3_gram16_run0Rows.map Grid.ofRows
private theorem box11654_3_gram16_run0_eq : (box11654_3_gram14_right.bind (run row11654Orientation.signs 32 0xa2544263a452a490a2903290a980431063b890b642a56384a2934293a0934093a483a392a092603290414031932132b02130431084b9a0b8b2869286a29340934361403182b032b0b480938061b8619890b680b6b2866032436182b032b08490b260913090b860b8619884b681b3b430b130)) = box11654_3_gram16_run0 := by decide +kernel

private def box11654_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram16_run0.bind (run row11654Orientation.signs 25 0xa2544263a452a490a2903290a980431063b890b642a56384a2934293a0934093a483a392a092603290414031932132b02130))).map Grid.toRows)
private def box11654_3_gram16_run32 : Option (Grid 12) := box11654_3_gram16_run32Rows.map Grid.ofRows
private theorem box11654_3_gram16_run32_eq : (box11654_3_gram16_run0.bind (run row11654Orientation.signs 25 0xa2544263a452a490a2903290a980431063b890b642a56384a2934293a0934093a483a392a092603290414031932132b02130)) = box11654_3_gram16_run32 := by decide +kernel

private theorem box11654_3_gram16_run : box11654_3_gram14_right.bind (run row11654Orientation.signs 57 0xa2544263a452a490a2903290a980431063b890b642a56384a2934293a0934093a483a392a092603290414031932132b02130431084b9a0b8b2869286a29340934361403182b032b0b480938061b8619890b680b6b2866032436182b032b08490b260913090b860b8619884b681b3b430b130) = box11654_3_gram16_run32 :=
  run_from_eq row11654Orientation.signs 32 25 0xa2544263a452a490a2903290a980431063b890b642a56384a2934293a0934093a483a392a092603290414031932132b02130431084b9a0b8b2869286a29340934361403182b032b0b480938061b8619890b680b6b2866032436182b032b08490b260913090b860b8619884b681b3b430b130 box11654_3_gram16_run0_eq (box11654_3_gram16_run32_eq)

def box11654_3_gram16 : Tree 12 := .close 57 0xa2544263a452a490a2903290a980431063b890b642a56384a2934293a0934093a483a392a092603290414031932132b02130431084b9a0b8b2869286a29340934361403182b032b0b480938061b8619890b680b6b2866032436182b032b08490b260913090b860b8619884b681b3b430b130
private theorem box11654_3_gram16_checked : box11654_3_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box11654_3_gram16_run (by decide +kernel)

def box11654_3_gram14 : Tree 12 := .split 6 0x40314361619881b361b3b130 0 11 (99801041564518) box11654_3_gram15 box11654_3_gram16
private theorem box11654_3_gram14_checked : box11654_3_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box11654_3_gram14_run box11654_3_gram14_left_eq box11654_3_gram14_right_eq box11654_3_gram15_checked box11654_3_gram16_checked

private def box11654_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram13_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_3_gram17_run0 : Option (Grid 12) := box11654_3_gram17_run0Rows.map Grid.ofRows
private theorem box11654_3_gram17_run0_eq : (box11654_3_gram13_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_3_gram17_run0 := by decide +kernel

private theorem box11654_3_gram17_run : box11654_3_gram13_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_3_gram17_run0 :=
  box11654_3_gram17_run0_eq

def box11654_3_gram17 : Tree 12 := .close 1 0xb083
private theorem box11654_3_gram17_checked : box11654_3_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box11654_3_gram17_run (by decide +kernel)

def box11654_3_gram13 : Tree 12 := .split 9 0x913082b643919380b260913090b860b890b6 3 11 (132006349303241) box11654_3_gram14 box11654_3_gram17
private theorem box11654_3_gram13_checked : box11654_3_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box11654_3_gram13_run box11654_3_gram13_left_eq box11654_3_gram13_right_eq box11654_3_gram14_checked box11654_3_gram17_checked

private theorem box11654_3_gram18_run : box11654_3_gram12_right.bind (run row11654Orientation.signs 0 0x0) = box11654_3_gram12_right :=
  run_from_zero row11654Orientation.signs 0 box11654_3_gram12_right

private def box11654_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram12_right 0 0 3 11 (134939237377271) false).map Grid.toRows)
private def box11654_3_gram18_left : Option (Grid 12) := box11654_3_gram18_leftRows.map Grid.ofRows
private theorem box11654_3_gram18_left_eq : splitChild? row11654Orientation.signs box11654_3_gram12_right 0 0 3 11 (134939237377271) false = box11654_3_gram18_left := by decide +kernel

private def box11654_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram12_right 0 0 3 11 (134939237377271) true).map Grid.toRows)
private def box11654_3_gram18_right : Option (Grid 12) := box11654_3_gram18_rightRows.map Grid.ofRows
private theorem box11654_3_gram18_right_eq : splitChild? row11654Orientation.signs box11654_3_gram12_right 0 0 3 11 (134939237377271) true = box11654_3_gram18_right := by decide +kernel

private def box11654_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram18_left.bind (run row11654Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11654_3_gram19_run0 : Option (Grid 12) := box11654_3_gram19_run0Rows.map Grid.ofRows
private theorem box11654_3_gram19_run0_eq : (box11654_3_gram18_left.bind (run row11654Orientation.signs 1 0xb230)) = box11654_3_gram19_run0 := by decide +kernel

private theorem box11654_3_gram19_run : box11654_3_gram18_left.bind (run row11654Orientation.signs 1 0xb230) = box11654_3_gram19_run0 :=
  box11654_3_gram19_run0_eq

private def box11654_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram19_run0 0 0 0 11 (170110765032336) false).map Grid.toRows)
private def box11654_3_gram19_left : Option (Grid 12) := box11654_3_gram19_leftRows.map Grid.ofRows
private theorem box11654_3_gram19_left_eq : splitChild? row11654Orientation.signs box11654_3_gram19_run0 0 0 0 11 (170110765032336) false = box11654_3_gram19_left := by decide +kernel

private def box11654_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_3_gram19_run0 0 0 0 11 (170110765032336) true).map Grid.toRows)
private def box11654_3_gram19_right : Option (Grid 12) := box11654_3_gram19_rightRows.map Grid.ofRows
private theorem box11654_3_gram19_right_eq : splitChild? row11654Orientation.signs box11654_3_gram19_run0 0 0 0 11 (170110765032336) true = box11654_3_gram19_right := by decide +kernel

private def box11654_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram19_left.bind (run row11654Orientation.signs 32 0x42a5a4834263a392436132b08490a290619890b680b6b2869286b086a07370634063a3926032403132b08290913081306130632090b860b892b682b690b680b6b0866032436132b0b2606130632060b8609890b681b370b3b130))).map Grid.toRows)
private def box11654_3_gram20_run0 : Option (Grid 12) := box11654_3_gram20_run0Rows.map Grid.ofRows
private theorem box11654_3_gram20_run0_eq : (box11654_3_gram19_left.bind (run row11654Orientation.signs 32 0x42a5a4834263a392436132b08490a290619890b680b6b2869286b086a07370634063a3926032403132b08290913081306130632090b860b892b682b690b680b6b0866032436132b0b2606130632060b8609890b681b370b3b130)) = box11654_3_gram20_run0 := by decide +kernel

private def box11654_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram20_run0.bind (run row11654Orientation.signs 13 0x42a5a4834263a392436132b08490a290619890b680b6b2869286))).map Grid.toRows)
private def box11654_3_gram20_run32 : Option (Grid 12) := box11654_3_gram20_run32Rows.map Grid.ofRows
private theorem box11654_3_gram20_run32_eq : (box11654_3_gram20_run0.bind (run row11654Orientation.signs 13 0x42a5a4834263a392436132b08490a290619890b680b6b2869286)) = box11654_3_gram20_run32 := by decide +kernel

private theorem box11654_3_gram20_run : box11654_3_gram19_left.bind (run row11654Orientation.signs 45 0x42a5a4834263a392436132b08490a290619890b680b6b2869286b086a07370634063a3926032403132b08290913081306130632090b860b892b682b690b680b6b0866032436132b0b2606130632060b8609890b681b370b3b130) = box11654_3_gram20_run32 :=
  run_from_eq row11654Orientation.signs 32 13 0x42a5a4834263a392436132b08490a290619890b680b6b2869286b086a07370634063a3926032403132b08290913081306130632090b860b892b682b690b680b6b0866032436132b0b2606130632060b8609890b681b370b3b130 box11654_3_gram20_run0_eq (box11654_3_gram20_run32_eq)

def box11654_3_gram20 : Tree 12 := .close 45 0x42a5a4834263a392436132b08490a290619890b680b6b2869286b086a07370634063a3926032403132b08290913081306130632090b860b892b682b690b680b6b0866032436132b0b2606130632060b8609890b681b370b3b130
private theorem box11654_3_gram20_checked : box11654_3_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box11654_3_gram20_run (by decide +kernel)

private def box11654_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram19_right.bind (run row11654Orientation.signs 21 0x9086906380b29382603282b0b280b2603260632060b8609890b890b66092908290b882b6603232b0b230))).map Grid.toRows)
private def box11654_3_gram21_run0 : Option (Grid 12) := box11654_3_gram21_run0Rows.map Grid.ofRows
private theorem box11654_3_gram21_run0_eq : (box11654_3_gram19_right.bind (run row11654Orientation.signs 21 0x9086906380b29382603282b0b280b2603260632060b8609890b890b66092908290b882b6603232b0b230)) = box11654_3_gram21_run0 := by decide +kernel

private theorem box11654_3_gram21_run : box11654_3_gram19_right.bind (run row11654Orientation.signs 21 0x9086906380b29382603282b0b280b2603260632060b8609890b890b66092908290b882b6603232b0b230) = box11654_3_gram21_run0 :=
  box11654_3_gram21_run0_eq

def box11654_3_gram21 : Tree 12 := .close 21 0x9086906380b29382603282b0b280b2603260632060b8609890b890b66092908290b882b6603232b0b230
private theorem box11654_3_gram21_checked : box11654_3_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box11654_3_gram21_run (by decide +kernel)

def box11654_3_gram19 : Tree 12 := .split 1 0xb230 0 11 (170110765032336) box11654_3_gram20 box11654_3_gram21
private theorem box11654_3_gram19_checked : box11654_3_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box11654_3_gram19_run box11654_3_gram19_left_eq box11654_3_gram19_right_eq box11654_3_gram20_checked box11654_3_gram21_checked

private def box11654_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_3_gram18_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_3_gram22_run0 : Option (Grid 12) := box11654_3_gram22_run0Rows.map Grid.ofRows
private theorem box11654_3_gram22_run0_eq : (box11654_3_gram18_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_3_gram22_run0 := by decide +kernel

private theorem box11654_3_gram22_run : box11654_3_gram18_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_3_gram22_run0 :=
  box11654_3_gram22_run0_eq

def box11654_3_gram22 : Tree 12 := .close 1 0x63b7
private theorem box11654_3_gram22_checked : box11654_3_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box11654_3_gram22_run (by decide +kernel)

def box11654_3_gram18 : Tree 12 := .split 0 0x0 3 11 (134939237377271) box11654_3_gram19 box11654_3_gram22
private theorem box11654_3_gram18_checked : box11654_3_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box11654_3_gram18_run box11654_3_gram18_left_eq box11654_3_gram18_right_eq box11654_3_gram19_checked box11654_3_gram22_checked

def box11654_3_gram12 : Tree 12 := .split 4 0x908382b993b8b263 0 11 (134955903298427) box11654_3_gram13 box11654_3_gram18
private theorem box11654_3_gram12_checked : box11654_3_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_3_gram12_run box11654_3_gram12_left_eq box11654_3_gram12_right_eq box11654_3_gram13_checked box11654_3_gram18_checked

def box11654_3_gram6 : Tree 12 := .split 0 0x0 3 11 (95568913303728) box11654_3_gram7 box11654_3_gram12
private theorem box11654_3_gram6_checked : box11654_3_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_3_gram6_run box11654_3_gram6_left_eq box11654_3_gram6_right_eq box11654_3_gram7_checked box11654_3_gram12_checked

def box11654_3_gram0 : Tree 12 := .split 3 0xb06360323260 0 11 (64646179830609) box11654_3_gram1 box11654_3_gram6
private theorem box11654_3_gram0_checked : box11654_3_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_3_start = true :=
  Tree.checkToFrom_split_eq box11654_3_gram0_run box11654_3_gram0_left_eq box11654_3_gram0_right_eq box11654_3_gram1_checked box11654_3_gram6_checked

def box11654_3 : CoherenceTree 12 := .box box11654_3_gram0

theorem box11654_3_checked : box11654_3.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11654_3_gram0)
    box11654_3_start_eq box11654_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
