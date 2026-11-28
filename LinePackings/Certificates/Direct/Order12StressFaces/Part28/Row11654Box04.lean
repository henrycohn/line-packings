module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11654_4_start : Option (Grid 12) := box11654_4_startRows.map Grid.ofRows
private theorem box11654_4_start_eq : (some (angleStart row11654Pattern row11654Cuts (205265626766245, 205635062673177))) = box11654_4_start := by decide +kernel

private def box11654_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_start.bind (run row11654Orientation.signs 4 0x93b8b08360323260))).map Grid.toRows)
private def box11654_4_gram0_run0 : Option (Grid 12) := box11654_4_gram0_run0Rows.map Grid.ofRows
private theorem box11654_4_gram0_run0_eq : (box11654_4_start.bind (run row11654Orientation.signs 4 0x93b8b08360323260)) = box11654_4_gram0_run0 := by decide +kernel

private theorem box11654_4_gram0_run : box11654_4_start.bind (run row11654Orientation.signs 4 0x93b8b08360323260) = box11654_4_gram0_run0 :=
  box11654_4_gram0_run0_eq

private def box11654_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram0_run0 0 0 0 11 (66206439190649) false).map Grid.toRows)
private def box11654_4_gram0_left : Option (Grid 12) := box11654_4_gram0_leftRows.map Grid.ofRows
private theorem box11654_4_gram0_left_eq : splitChild? row11654Orientation.signs box11654_4_gram0_run0 0 0 0 11 (66206439190649) false = box11654_4_gram0_left := by decide +kernel

private def box11654_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram0_run0 0 0 0 11 (66206439190649) true).map Grid.toRows)
private def box11654_4_gram0_right : Option (Grid 12) := box11654_4_gram0_rightRows.map Grid.ofRows
private theorem box11654_4_gram0_right_eq : splitChild? row11654Orientation.signs box11654_4_gram0_run0 0 0 0 11 (66206439190649) true = box11654_4_gram0_right := by decide +kernel

private theorem box11654_4_gram1_run : box11654_4_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_4_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_4_gram0_left

private def box11654_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram0_left 0 0 0 11 (-3507872550615) false).map Grid.toRows)
private def box11654_4_gram1_left : Option (Grid 12) := box11654_4_gram1_leftRows.map Grid.ofRows
private theorem box11654_4_gram1_left_eq : splitChild? row11654Orientation.signs box11654_4_gram0_left 0 0 0 11 (-3507872550615) false = box11654_4_gram1_left := by decide +kernel

private def box11654_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram0_left 0 0 0 11 (-3507872550615) true).map Grid.toRows)
private def box11654_4_gram1_right : Option (Grid 12) := box11654_4_gram1_rightRows.map Grid.ofRows
private theorem box11654_4_gram1_right_eq : splitChild? row11654Orientation.signs box11654_4_gram0_left 0 0 0 11 (-3507872550615) true = box11654_4_gram1_right := by decide +kernel

private def box11654_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram1_left.bind (run row11654Orientation.signs 13 0x931090b880b3918381639031613093b860b893b690b660b3b380))).map Grid.toRows)
private def box11654_4_gram2_run0 : Option (Grid 12) := box11654_4_gram2_run0Rows.map Grid.ofRows
private theorem box11654_4_gram2_run0_eq : (box11654_4_gram1_left.bind (run row11654Orientation.signs 13 0x931090b880b3918381639031613093b860b893b690b660b3b380)) = box11654_4_gram2_run0 := by decide +kernel

private theorem box11654_4_gram2_run : box11654_4_gram1_left.bind (run row11654Orientation.signs 13 0x931090b880b3918381639031613093b860b893b690b660b3b380) = box11654_4_gram2_run0 :=
  box11654_4_gram2_run0_eq

def box11654_4_gram2 : Tree 12 := .close 13 0x931090b880b3918381639031613093b860b893b690b660b3b380
private theorem box11654_4_gram2_checked : box11654_4_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_4_gram2_run (by decide +kernel)

private def box11654_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380))).map Grid.toRows)
private def box11654_4_gram3_run0 : Option (Grid 12) := box11654_4_gram3_run0Rows.map Grid.ofRows
private theorem box11654_4_gram3_run0_eq : (box11654_4_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380)) = box11654_4_gram3_run0 := by decide +kernel

private theorem box11654_4_gram3_run : box11654_4_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380) = box11654_4_gram3_run0 :=
  box11654_4_gram3_run0_eq

private def box11654_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram3_run0 0 0 3 11 (71033680386472) false).map Grid.toRows)
private def box11654_4_gram3_left : Option (Grid 12) := box11654_4_gram3_leftRows.map Grid.ofRows
private theorem box11654_4_gram3_left_eq : splitChild? row11654Orientation.signs box11654_4_gram3_run0 0 0 3 11 (71033680386472) false = box11654_4_gram3_left := by decide +kernel

private def box11654_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram3_run0 0 0 3 11 (71033680386472) true).map Grid.toRows)
private def box11654_4_gram3_right : Option (Grid 12) := box11654_4_gram3_rightRows.map Grid.ofRows
private theorem box11654_4_gram3_right_eq : splitChild? row11654Orientation.signs box11654_4_gram3_run0 0 0 3 11 (71033680386472) true = box11654_4_gram3_right := by decide +kernel

private def box11654_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram3_left.bind (run row11654Orientation.signs 18 0xb08440b38493b4634091436190314031913061b86398439861988193918393b881b3b130))).map Grid.toRows)
private def box11654_4_gram4_run0 : Option (Grid 12) := box11654_4_gram4_run0Rows.map Grid.ofRows
private theorem box11654_4_gram4_run0_eq : (box11654_4_gram3_left.bind (run row11654Orientation.signs 18 0xb08440b38493b4634091436190314031913061b86398439861988193918393b881b3b130)) = box11654_4_gram4_run0 := by decide +kernel

private theorem box11654_4_gram4_run : box11654_4_gram3_left.bind (run row11654Orientation.signs 18 0xb08440b38493b4634091436190314031913061b86398439861988193918393b881b3b130) = box11654_4_gram4_run0 :=
  box11654_4_gram4_run0_eq

def box11654_4_gram4 : Tree 12 := .close 18 0xb08440b38493b4634091436190314031913061b86398439861988193918393b881b3b130
private theorem box11654_4_gram4_checked : box11654_4_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_4_gram4_run (by decide +kernel)

private def box11654_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram3_right.bind (run row11654Orientation.signs 7 0xb09880b39031913093b890b8b083))).map Grid.toRows)
private def box11654_4_gram5_run0 : Option (Grid 12) := box11654_4_gram5_run0Rows.map Grid.ofRows
private theorem box11654_4_gram5_run0_eq : (box11654_4_gram3_right.bind (run row11654Orientation.signs 7 0xb09880b39031913093b890b8b083)) = box11654_4_gram5_run0 := by decide +kernel

private theorem box11654_4_gram5_run : box11654_4_gram3_right.bind (run row11654Orientation.signs 7 0xb09880b39031913093b890b8b083) = box11654_4_gram5_run0 :=
  box11654_4_gram5_run0_eq

def box11654_4_gram5 : Tree 12 := .close 7 0xb09880b39031913093b890b8b083
private theorem box11654_4_gram5_checked : box11654_4_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_4_gram5_run (by decide +kernel)

def box11654_4_gram3 : Tree 12 := .split 4 0x938090b890b6b380 3 11 (71033680386472) box11654_4_gram4 box11654_4_gram5
private theorem box11654_4_gram3_checked : box11654_4_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_4_gram3_run box11654_4_gram3_left_eq box11654_4_gram3_right_eq box11654_4_gram4_checked box11654_4_gram5_checked

def box11654_4_gram1 : Tree 12 := .split 0 0x0 0 11 (-3507872550615) box11654_4_gram2 box11654_4_gram3
private theorem box11654_4_gram1_checked : box11654_4_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_4_gram1_run box11654_4_gram1_left_eq box11654_4_gram1_right_eq box11654_4_gram2_checked box11654_4_gram3_checked

private theorem box11654_4_gram6_run : box11654_4_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_4_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_4_gram0_right

private def box11654_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram0_right 0 0 3 11 (95446481652429) false).map Grid.toRows)
private def box11654_4_gram6_left : Option (Grid 12) := box11654_4_gram6_leftRows.map Grid.ofRows
private theorem box11654_4_gram6_left_eq : splitChild? row11654Orientation.signs box11654_4_gram0_right 0 0 3 11 (95446481652429) false = box11654_4_gram6_left := by decide +kernel

private def box11654_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram0_right 0 0 3 11 (95446481652429) true).map Grid.toRows)
private def box11654_4_gram6_right : Option (Grid 12) := box11654_4_gram6_rightRows.map Grid.ofRows
private theorem box11654_4_gram6_right_eq : splitChild? row11654Orientation.signs box11654_4_gram0_right 0 0 3 11 (95446481652429) true = box11654_4_gram6_right := by decide +kernel

private def box11654_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram6_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_4_gram7_run0 : Option (Grid 12) := box11654_4_gram7_run0Rows.map Grid.ofRows
private theorem box11654_4_gram7_run0_eq : (box11654_4_gram6_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_4_gram7_run0 := by decide +kernel

private theorem box11654_4_gram7_run : box11654_4_gram6_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_4_gram7_run0 :=
  box11654_4_gram7_run0_eq

private def box11654_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram7_run0 0 0 0 11 (135920750931913) false).map Grid.toRows)
private def box11654_4_gram7_left : Option (Grid 12) := box11654_4_gram7_leftRows.map Grid.ofRows
private theorem box11654_4_gram7_left_eq : splitChild? row11654Orientation.signs box11654_4_gram7_run0 0 0 0 11 (135920750931913) false = box11654_4_gram7_left := by decide +kernel

private def box11654_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram7_run0 0 0 0 11 (135920750931913) true).map Grid.toRows)
private def box11654_4_gram7_right : Option (Grid 12) := box11654_4_gram7_rightRows.map Grid.ofRows
private theorem box11654_4_gram7_right_eq : splitChild? row11654Orientation.signs box11654_4_gram7_run0 0 0 0 11 (135920750931913) true = box11654_4_gram7_right := by decide +kernel

private def box11654_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram7_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6))).map Grid.toRows)
private def box11654_4_gram8_run0 : Option (Grid 12) := box11654_4_gram8_run0Rows.map Grid.ofRows
private theorem box11654_4_gram8_run0_eq : (box11654_4_gram7_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6)) = box11654_4_gram8_run0 := by decide +kernel

private theorem box11654_4_gram8_run : box11654_4_gram7_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6) = box11654_4_gram8_run0 :=
  box11654_4_gram8_run0_eq

private def box11654_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram8_run0 0 0 3 11 (56675710790169) false).map Grid.toRows)
private def box11654_4_gram8_left : Option (Grid 12) := box11654_4_gram8_leftRows.map Grid.ofRows
private theorem box11654_4_gram8_left_eq : splitChild? row11654Orientation.signs box11654_4_gram8_run0 0 0 3 11 (56675710790169) false = box11654_4_gram8_left := by decide +kernel

private def box11654_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram8_run0 0 0 3 11 (56675710790169) true).map Grid.toRows)
private def box11654_4_gram8_right : Option (Grid 12) := box11654_4_gram8_rightRows.map Grid.ofRows
private theorem box11654_4_gram8_right_eq : splitChild? row11654Orientation.signs box11654_4_gram8_run0 0 0 3 11 (56675710790169) true = box11654_4_gram8_right := by decide +kernel

private def box11654_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram8_left.bind (run row11654Orientation.signs 15 0x6431613063984398619881939183816360323260613093b863b8639893b6))).map Grid.toRows)
private def box11654_4_gram9_run0 : Option (Grid 12) := box11654_4_gram9_run0Rows.map Grid.ofRows
private theorem box11654_4_gram9_run0_eq : (box11654_4_gram8_left.bind (run row11654Orientation.signs 15 0x6431613063984398619881939183816360323260613093b863b8639893b6)) = box11654_4_gram9_run0 := by decide +kernel

private theorem box11654_4_gram9_run : box11654_4_gram8_left.bind (run row11654Orientation.signs 15 0x6431613063984398619881939183816360323260613093b863b8639893b6) = box11654_4_gram9_run0 :=
  box11654_4_gram9_run0_eq

def box11654_4_gram9 : Tree 12 := .close 15 0x6431613063984398619881939183816360323260613093b863b8639893b6
private theorem box11654_4_gram9_checked : box11654_4_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_4_gram9_run (by decide +kernel)

private def box11654_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram8_right.bind (run row11654Orientation.signs 32 0x906290419231403121303210609892b6b2962193b26391634063603243619231903132b091302130321063986198819321939183b263816332606130213093b863b8603232b0))).map Grid.toRows)
private def box11654_4_gram10_run0 : Option (Grid 12) := box11654_4_gram10_run0Rows.map Grid.ofRows
private theorem box11654_4_gram10_run0_eq : (box11654_4_gram8_right.bind (run row11654Orientation.signs 32 0x906290419231403121303210609892b6b2962193b26391634063603243619231903132b091302130321063986198819321939183b263816332606130213093b863b8603232b0)) = box11654_4_gram10_run0 := by decide +kernel

private def box11654_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram10_run0.bind (run row11654Orientation.signs 3 0x906290419231))).map Grid.toRows)
private def box11654_4_gram10_run32 : Option (Grid 12) := box11654_4_gram10_run32Rows.map Grid.ofRows
private theorem box11654_4_gram10_run32_eq : (box11654_4_gram10_run0.bind (run row11654Orientation.signs 3 0x906290419231)) = box11654_4_gram10_run32 := by decide +kernel

private theorem box11654_4_gram10_run : box11654_4_gram8_right.bind (run row11654Orientation.signs 35 0x906290419231403121303210609892b6b2962193b26391634063603243619231903132b091302130321063986198819321939183b263816332606130213093b863b8603232b0) = box11654_4_gram10_run32 :=
  run_from_eq row11654Orientation.signs 32 3 0x906290419231403121303210609892b6b2962193b26391634063603243619231903132b091302130321063986198819321939183b263816332606130213093b863b8603232b0 box11654_4_gram10_run0_eq (box11654_4_gram10_run32_eq)

def box11654_4_gram10 : Tree 12 := .close 35 0x906290419231403121303210609892b6b2962193b26391634063603243619231903132b091302130321063986198819321939183b263816332606130213093b863b8603232b0
private theorem box11654_4_gram10_checked : box11654_4_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box11654_4_gram10_run (by decide +kernel)

def box11654_4_gram8 : Tree 12 := .split 4 0xb26090b860b890b6 3 11 (56675710790169) box11654_4_gram9 box11654_4_gram10
private theorem box11654_4_gram8_checked : box11654_4_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_4_gram8_run box11654_4_gram8_left_eq box11654_4_gram8_right_eq box11654_4_gram9_checked box11654_4_gram10_checked

private def box11654_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram7_right.bind (run row11654Orientation.signs 14 0xb063b082603232b0b230b32032b882b6b230b32032b882b682b9b230))).map Grid.toRows)
private def box11654_4_gram11_run0 : Option (Grid 12) := box11654_4_gram11_run0Rows.map Grid.ofRows
private theorem box11654_4_gram11_run0_eq : (box11654_4_gram7_right.bind (run row11654Orientation.signs 14 0xb063b082603232b0b230b32032b882b6b230b32032b882b682b9b230)) = box11654_4_gram11_run0 := by decide +kernel

private theorem box11654_4_gram11_run : box11654_4_gram7_right.bind (run row11654Orientation.signs 14 0xb063b082603232b0b230b32032b882b6b230b32032b882b682b9b230) = box11654_4_gram11_run0 :=
  box11654_4_gram11_run0_eq

def box11654_4_gram11 : Tree 12 := .close 14 0xb063b082603232b0b230b32032b882b6b230b32032b882b682b9b230
private theorem box11654_4_gram11_checked : box11654_4_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11654_4_gram11_run (by decide +kernel)

def box11654_4_gram7 : Tree 12 := .split 1 0x93b6 0 11 (135920750931913) box11654_4_gram8 box11654_4_gram11
private theorem box11654_4_gram7_checked : box11654_4_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_4_gram7_run box11654_4_gram7_left_eq box11654_4_gram7_right_eq box11654_4_gram8_checked box11654_4_gram11_checked

private def box11654_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram6_right.bind (run row11654Orientation.signs 3 0x9083a3b893b8))).map Grid.toRows)
private def box11654_4_gram12_run0 : Option (Grid 12) := box11654_4_gram12_run0Rows.map Grid.ofRows
private theorem box11654_4_gram12_run0_eq : (box11654_4_gram6_right.bind (run row11654Orientation.signs 3 0x9083a3b893b8)) = box11654_4_gram12_run0 := by decide +kernel

private theorem box11654_4_gram12_run : box11654_4_gram6_right.bind (run row11654Orientation.signs 3 0x9083a3b893b8) = box11654_4_gram12_run0 :=
  box11654_4_gram12_run0_eq

private def box11654_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram12_run0 0 0 0 11 (135920750931913) false).map Grid.toRows)
private def box11654_4_gram12_left : Option (Grid 12) := box11654_4_gram12_leftRows.map Grid.ofRows
private theorem box11654_4_gram12_left_eq : splitChild? row11654Orientation.signs box11654_4_gram12_run0 0 0 0 11 (135920750931913) false = box11654_4_gram12_left := by decide +kernel

private def box11654_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram12_run0 0 0 0 11 (135920750931913) true).map Grid.toRows)
private def box11654_4_gram12_right : Option (Grid 12) := box11654_4_gram12_rightRows.map Grid.ofRows
private theorem box11654_4_gram12_right_eq : splitChild? row11654Orientation.signs box11654_4_gram12_run0 0 0 0 11 (135920750931913) true = box11654_4_gram12_right := by decide +kernel

private def box11654_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram12_left.bind (run row11654Orientation.signs 5 0x9130938090b860b890b6))).map Grid.toRows)
private def box11654_4_gram13_run0 : Option (Grid 12) := box11654_4_gram13_run0Rows.map Grid.ofRows
private theorem box11654_4_gram13_run0_eq : (box11654_4_gram12_left.bind (run row11654Orientation.signs 5 0x9130938090b860b890b6)) = box11654_4_gram13_run0 := by decide +kernel

private theorem box11654_4_gram13_run : box11654_4_gram12_left.bind (run row11654Orientation.signs 5 0x9130938090b860b890b6) = box11654_4_gram13_run0 :=
  box11654_4_gram13_run0_eq

private def box11654_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram13_run0 0 0 3 11 (131872174733121) false).map Grid.toRows)
private def box11654_4_gram13_left : Option (Grid 12) := box11654_4_gram13_leftRows.map Grid.ofRows
private theorem box11654_4_gram13_left_eq : splitChild? row11654Orientation.signs box11654_4_gram13_run0 0 0 3 11 (131872174733121) false = box11654_4_gram13_left := by decide +kernel

private def box11654_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram13_run0 0 0 3 11 (131872174733121) true).map Grid.toRows)
private def box11654_4_gram13_right : Option (Grid 12) := box11654_4_gram13_rightRows.map Grid.ofRows
private theorem box11654_4_gram13_right_eq : splitChild? row11654Orientation.signs box11654_4_gram13_run0 0 0 3 11 (131872174733121) true = box11654_4_gram13_right := by decide +kernel

private def box11654_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram13_left.bind (run row11654Orientation.signs 1 0x70b3))).map Grid.toRows)
private def box11654_4_gram14_run0 : Option (Grid 12) := box11654_4_gram14_run0Rows.map Grid.ofRows
private theorem box11654_4_gram14_run0_eq : (box11654_4_gram13_left.bind (run row11654Orientation.signs 1 0x70b3)) = box11654_4_gram14_run0 := by decide +kernel

private theorem box11654_4_gram14_run : box11654_4_gram13_left.bind (run row11654Orientation.signs 1 0x70b3) = box11654_4_gram14_run0 :=
  box11654_4_gram14_run0_eq

private def box11654_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram14_run0 0 0 0 11 (101063595061281) false).map Grid.toRows)
private def box11654_4_gram14_left : Option (Grid 12) := box11654_4_gram14_leftRows.map Grid.ofRows
private theorem box11654_4_gram14_left_eq : splitChild? row11654Orientation.signs box11654_4_gram14_run0 0 0 0 11 (101063595061281) false = box11654_4_gram14_left := by decide +kernel

private def box11654_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram14_run0 0 0 0 11 (101063595061281) true).map Grid.toRows)
private def box11654_4_gram14_right : Option (Grid 12) := box11654_4_gram14_rightRows.map Grid.ofRows
private theorem box11654_4_gram14_right_eq : splitChild? row11654Orientation.signs box11654_4_gram14_run0 0 0 0 11 (101063595061281) true = box11654_4_gram14_right := by decide +kernel

private def box11654_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram14_left.bind (run row11654Orientation.signs 8 0x80b98093903193809130931090b880b3))).map Grid.toRows)
private def box11654_4_gram15_run0 : Option (Grid 12) := box11654_4_gram15_run0Rows.map Grid.ofRows
private theorem box11654_4_gram15_run0_eq : (box11654_4_gram14_left.bind (run row11654Orientation.signs 8 0x80b98093903193809130931090b880b3)) = box11654_4_gram15_run0 := by decide +kernel

private theorem box11654_4_gram15_run : box11654_4_gram14_left.bind (run row11654Orientation.signs 8 0x80b98093903193809130931090b880b3) = box11654_4_gram15_run0 :=
  box11654_4_gram15_run0_eq

def box11654_4_gram15 : Tree 12 := .close 8 0x80b98093903193809130931090b880b3
private theorem box11654_4_gram15_checked : box11654_4_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box11654_4_gram15_run (by decide +kernel)

private def box11654_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram14_right.bind (run row11654Orientation.signs 32 0x42a5a2544263a490a2903290934063204310609880b6a495a09290414031a2934093a073436161b8a0b8619890b67063603232b06170b260913090b860b8619890b680b681b3603276b032b0b260b130))).map Grid.toRows)
private def box11654_4_gram16_run0 : Option (Grid 12) := box11654_4_gram16_run0Rows.map Grid.ofRows
private theorem box11654_4_gram16_run0_eq : (box11654_4_gram14_right.bind (run row11654Orientation.signs 32 0x42a5a2544263a490a2903290934063204310609880b6a495a09290414031a2934093a073436161b8a0b8619890b67063603232b06170b260913090b860b8619890b680b681b3603276b032b0b260b130)) = box11654_4_gram16_run0 := by decide +kernel

private def box11654_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram16_run0.bind (run row11654Orientation.signs 8 0x42a5a2544263a490a290329093406320))).map Grid.toRows)
private def box11654_4_gram16_run32 : Option (Grid 12) := box11654_4_gram16_run32Rows.map Grid.ofRows
private theorem box11654_4_gram16_run32_eq : (box11654_4_gram16_run0.bind (run row11654Orientation.signs 8 0x42a5a2544263a490a290329093406320)) = box11654_4_gram16_run32 := by decide +kernel

private theorem box11654_4_gram16_run : box11654_4_gram14_right.bind (run row11654Orientation.signs 40 0x42a5a2544263a490a2903290934063204310609880b6a495a09290414031a2934093a073436161b8a0b8619890b67063603232b06170b260913090b860b8619890b680b681b3603276b032b0b260b130) = box11654_4_gram16_run32 :=
  run_from_eq row11654Orientation.signs 32 8 0x42a5a2544263a490a2903290934063204310609880b6a495a09290414031a2934093a073436161b8a0b8619890b67063603232b06170b260913090b860b8619890b680b681b3603276b032b0b260b130 box11654_4_gram16_run0_eq (box11654_4_gram16_run32_eq)

def box11654_4_gram16 : Tree 12 := .close 40 0x42a5a2544263a490a2903290934063204310609880b6a495a09290414031a2934093a073436161b8a0b8619890b67063603232b06170b260913090b860b8619890b680b681b3603276b032b0b260b130
private theorem box11654_4_gram16_checked : box11654_4_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box11654_4_gram16_run (by decide +kernel)

def box11654_4_gram14 : Tree 12 := .split 1 0x70b3 0 11 (101063595061281) box11654_4_gram15 box11654_4_gram16
private theorem box11654_4_gram14_checked : box11654_4_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box11654_4_gram14_run box11654_4_gram14_left_eq box11654_4_gram14_right_eq box11654_4_gram15_checked box11654_4_gram16_checked

private def box11654_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram13_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_4_gram17_run0 : Option (Grid 12) := box11654_4_gram17_run0Rows.map Grid.ofRows
private theorem box11654_4_gram17_run0_eq : (box11654_4_gram13_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_4_gram17_run0 := by decide +kernel

private theorem box11654_4_gram17_run : box11654_4_gram13_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_4_gram17_run0 :=
  box11654_4_gram17_run0_eq

def box11654_4_gram17 : Tree 12 := .close 1 0xb083
private theorem box11654_4_gram17_checked : box11654_4_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box11654_4_gram17_run (by decide +kernel)

def box11654_4_gram13 : Tree 12 := .split 5 0x9130938090b860b890b6 3 11 (131872174733121) box11654_4_gram14 box11654_4_gram17
private theorem box11654_4_gram13_checked : box11654_4_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box11654_4_gram13_run box11654_4_gram13_left_eq box11654_4_gram13_right_eq box11654_4_gram14_checked box11654_4_gram17_checked

private def box11654_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram12_right.bind (run row11654Orientation.signs 1 0xa0b8))).map Grid.toRows)
private def box11654_4_gram18_run0 : Option (Grid 12) := box11654_4_gram18_run0Rows.map Grid.ofRows
private theorem box11654_4_gram18_run0_eq : (box11654_4_gram12_right.bind (run row11654Orientation.signs 1 0xa0b8)) = box11654_4_gram18_run0 := by decide +kernel

private theorem box11654_4_gram18_run : box11654_4_gram12_right.bind (run row11654Orientation.signs 1 0xa0b8) = box11654_4_gram18_run0 :=
  box11654_4_gram18_run0_eq

private def box11654_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram18_run0 0 0 3 11 (134217252514689) false).map Grid.toRows)
private def box11654_4_gram18_left : Option (Grid 12) := box11654_4_gram18_leftRows.map Grid.ofRows
private theorem box11654_4_gram18_left_eq : splitChild? row11654Orientation.signs box11654_4_gram18_run0 0 0 3 11 (134217252514689) false = box11654_4_gram18_left := by decide +kernel

private def box11654_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram18_run0 0 0 3 11 (134217252514689) true).map Grid.toRows)
private def box11654_4_gram18_right : Option (Grid 12) := box11654_4_gram18_rightRows.map Grid.ofRows
private theorem box11654_4_gram18_right_eq : splitChild? row11654Orientation.signs box11654_4_gram18_run0 0 0 3 11 (134217252514689) true = box11654_4_gram18_right := by decide +kernel

private def box11654_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram18_left.bind (run row11654Orientation.signs 2 0x82b9b230))).map Grid.toRows)
private def box11654_4_gram19_run0 : Option (Grid 12) := box11654_4_gram19_run0Rows.map Grid.ofRows
private theorem box11654_4_gram19_run0_eq : (box11654_4_gram18_left.bind (run row11654Orientation.signs 2 0x82b9b230)) = box11654_4_gram19_run0 := by decide +kernel

private theorem box11654_4_gram19_run : box11654_4_gram18_left.bind (run row11654Orientation.signs 2 0x82b9b230) = box11654_4_gram19_run0 :=
  box11654_4_gram19_run0_eq

private def box11654_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram19_run0 0 0 0 11 (170777906802545) false).map Grid.toRows)
private def box11654_4_gram19_left : Option (Grid 12) := box11654_4_gram19_leftRows.map Grid.ofRows
private theorem box11654_4_gram19_left_eq : splitChild? row11654Orientation.signs box11654_4_gram19_run0 0 0 0 11 (170777906802545) false = box11654_4_gram19_left := by decide +kernel

private def box11654_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_4_gram19_run0 0 0 0 11 (170777906802545) true).map Grid.toRows)
private def box11654_4_gram19_right : Option (Grid 12) := box11654_4_gram19_rightRows.map Grid.ofRows
private theorem box11654_4_gram19_right_eq : splitChild? row11654Orientation.signs box11654_4_gram19_run0 0 0 0 11 (170777906802545) true = box11654_4_gram19_right := by decide +kernel

private def box11654_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram19_left.bind (run row11654Orientation.signs 32 0x42a5426332b0a490a290632090b860b890b680b6b086a0737063a0926032403132b090b860b892b680b6b0866032436132b0b2606130632060b8609890b670b3a293603232b0))).map Grid.toRows)
private def box11654_4_gram20_run0 : Option (Grid 12) := box11654_4_gram20_run0Rows.map Grid.ofRows
private theorem box11654_4_gram20_run0_eq : (box11654_4_gram19_left.bind (run row11654Orientation.signs 32 0x42a5426332b0a490a290632090b860b890b680b6b086a0737063a0926032403132b090b860b892b680b6b0866032436132b0b2606130632060b8609890b670b3a293603232b0)) = box11654_4_gram20_run0 := by decide +kernel

private def box11654_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram20_run0.bind (run row11654Orientation.signs 3 0x42a5426332b0))).map Grid.toRows)
private def box11654_4_gram20_run32 : Option (Grid 12) := box11654_4_gram20_run32Rows.map Grid.ofRows
private theorem box11654_4_gram20_run32_eq : (box11654_4_gram20_run0.bind (run row11654Orientation.signs 3 0x42a5426332b0)) = box11654_4_gram20_run32 := by decide +kernel

private theorem box11654_4_gram20_run : box11654_4_gram19_left.bind (run row11654Orientation.signs 35 0x42a5426332b0a490a290632090b860b890b680b6b086a0737063a0926032403132b090b860b892b680b6b0866032436132b0b2606130632060b8609890b670b3a293603232b0) = box11654_4_gram20_run32 :=
  run_from_eq row11654Orientation.signs 32 3 0x42a5426332b0a490a290632090b860b890b680b6b086a0737063a0926032403132b090b860b892b680b6b0866032436132b0b2606130632060b8609890b670b3a293603232b0 box11654_4_gram20_run0_eq (box11654_4_gram20_run32_eq)

def box11654_4_gram20 : Tree 12 := .close 35 0x42a5426332b0a490a290632090b860b890b680b6b086a0737063a0926032403132b090b860b892b680b6b0866032436132b0b2606130632060b8609890b670b3a293603232b0
private theorem box11654_4_gram20_checked : box11654_4_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box11654_4_gram20_run (by decide +kernel)

private def box11654_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram19_right.bind (run row11654Orientation.signs 24 0x209882b69086906380b293826032b280b2603260632060b8609890b890b6609890b66092908290b882b6603232b0b230))).map Grid.toRows)
private def box11654_4_gram21_run0 : Option (Grid 12) := box11654_4_gram21_run0Rows.map Grid.ofRows
private theorem box11654_4_gram21_run0_eq : (box11654_4_gram19_right.bind (run row11654Orientation.signs 24 0x209882b69086906380b293826032b280b2603260632060b8609890b890b6609890b66092908290b882b6603232b0b230)) = box11654_4_gram21_run0 := by decide +kernel

private theorem box11654_4_gram21_run : box11654_4_gram19_right.bind (run row11654Orientation.signs 24 0x209882b69086906380b293826032b280b2603260632060b8609890b890b6609890b66092908290b882b6603232b0b230) = box11654_4_gram21_run0 :=
  box11654_4_gram21_run0_eq

def box11654_4_gram21 : Tree 12 := .close 24 0x209882b69086906380b293826032b280b2603260632060b8609890b890b6609890b66092908290b882b6603232b0b230
private theorem box11654_4_gram21_checked : box11654_4_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box11654_4_gram21_run (by decide +kernel)

def box11654_4_gram19 : Tree 12 := .split 2 0x82b9b230 0 11 (170777906802545) box11654_4_gram20 box11654_4_gram21
private theorem box11654_4_gram19_checked : box11654_4_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box11654_4_gram19_run box11654_4_gram19_left_eq box11654_4_gram19_right_eq box11654_4_gram20_checked box11654_4_gram21_checked

private def box11654_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_4_gram18_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_4_gram22_run0 : Option (Grid 12) := box11654_4_gram22_run0Rows.map Grid.ofRows
private theorem box11654_4_gram22_run0_eq : (box11654_4_gram18_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_4_gram22_run0 := by decide +kernel

private theorem box11654_4_gram22_run : box11654_4_gram18_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_4_gram22_run0 :=
  box11654_4_gram22_run0_eq

def box11654_4_gram22 : Tree 12 := .close 1 0x63b7
private theorem box11654_4_gram22_checked : box11654_4_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box11654_4_gram22_run (by decide +kernel)

def box11654_4_gram18 : Tree 12 := .split 1 0xa0b8 3 11 (134217252514689) box11654_4_gram19 box11654_4_gram22
private theorem box11654_4_gram18_checked : box11654_4_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box11654_4_gram18_run box11654_4_gram18_left_eq box11654_4_gram18_right_eq box11654_4_gram19_checked box11654_4_gram22_checked

def box11654_4_gram12 : Tree 12 := .split 3 0x9083a3b893b8 0 11 (135920750931913) box11654_4_gram13 box11654_4_gram18
private theorem box11654_4_gram12_checked : box11654_4_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_4_gram12_run box11654_4_gram12_left_eq box11654_4_gram12_right_eq box11654_4_gram13_checked box11654_4_gram18_checked

def box11654_4_gram6 : Tree 12 := .split 0 0x0 3 11 (95446481652429) box11654_4_gram7 box11654_4_gram12
private theorem box11654_4_gram6_checked : box11654_4_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_4_gram6_run box11654_4_gram6_left_eq box11654_4_gram6_right_eq box11654_4_gram7_checked box11654_4_gram12_checked

def box11654_4_gram0 : Tree 12 := .split 4 0x93b8b08360323260 0 11 (66206439190649) box11654_4_gram1 box11654_4_gram6
private theorem box11654_4_gram0_checked : box11654_4_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_4_start = true :=
  Tree.checkToFrom_split_eq box11654_4_gram0_run box11654_4_gram0_left_eq box11654_4_gram0_right_eq box11654_4_gram1_checked box11654_4_gram6_checked

def box11654_4 : CoherenceTree 12 := .box box11654_4_gram0

theorem box11654_4_checked : box11654_4.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11654_4_gram0)
    box11654_4_start_eq box11654_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
