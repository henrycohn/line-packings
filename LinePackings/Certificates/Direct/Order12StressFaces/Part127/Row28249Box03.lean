module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box28249_3_start : Option (Grid 12) := box28249_3_startRows.map Grid.ofRows
private theorem box28249_3_start_eq : (some (angleStart row28249Pattern row28249Cuts (204896190859312, 205265626766245))) = box28249_3_start := by decide +kernel

private def box28249_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230))).map Grid.toRows)
private def box28249_3_gram0_run0 : Option (Grid 12) := box28249_3_gram0_run0Rows.map Grid.ofRows
private theorem box28249_3_gram0_run0_eq : (box28249_3_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230)) = box28249_3_gram0_run0 := by decide +kernel

private theorem box28249_3_gram0_run : box28249_3_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230) = box28249_3_gram0_run0 :=
  box28249_3_gram0_run0_eq

private def box28249_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram0_run0 0 0 0 10 (-85631645291902) false).map Grid.toRows)
private def box28249_3_gram0_left : Option (Grid 12) := box28249_3_gram0_leftRows.map Grid.ofRows
private theorem box28249_3_gram0_left_eq : splitChild? row28249Orientation.signs box28249_3_gram0_run0 0 0 0 10 (-85631645291902) false = box28249_3_gram0_left := by decide +kernel

private def box28249_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram0_run0 0 0 0 10 (-85631645291902) true).map Grid.toRows)
private def box28249_3_gram0_right : Option (Grid 12) := box28249_3_gram0_rightRows.map Grid.ofRows
private theorem box28249_3_gram0_right_eq : splitChild? row28249Orientation.signs box28249_3_gram0_run0 0 0 0 10 (-85631645291902) true = box28249_3_gram0_right := by decide +kernel

private def box28249_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram0_left.bind (run row28249Orientation.signs 1 0xa091))).map Grid.toRows)
private def box28249_3_gram1_run0 : Option (Grid 12) := box28249_3_gram1_run0Rows.map Grid.ofRows
private theorem box28249_3_gram1_run0_eq : (box28249_3_gram0_left.bind (run row28249Orientation.signs 1 0xa091)) = box28249_3_gram1_run0 := by decide +kernel

private theorem box28249_3_gram1_run : box28249_3_gram0_left.bind (run row28249Orientation.signs 1 0xa091) = box28249_3_gram1_run0 :=
  box28249_3_gram1_run0_eq

private def box28249_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram1_run0 0 0 0 7 (77890455522366) false).map Grid.toRows)
private def box28249_3_gram1_left : Option (Grid 12) := box28249_3_gram1_leftRows.map Grid.ofRows
private theorem box28249_3_gram1_left_eq : splitChild? row28249Orientation.signs box28249_3_gram1_run0 0 0 0 7 (77890455522366) false = box28249_3_gram1_left := by decide +kernel

private def box28249_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram1_run0 0 0 0 7 (77890455522366) true).map Grid.toRows)
private def box28249_3_gram1_right : Option (Grid 12) := box28249_3_gram1_rightRows.map Grid.ofRows
private theorem box28249_3_gram1_right_eq : splitChild? row28249Orientation.signs box28249_3_gram1_run0 0 0 0 7 (77890455522366) true = box28249_3_gram1_right := by decide +kernel

private def box28249_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram1_left.bind (run row28249Orientation.signs 14 0x70a880a7a091a971a19097407140713070a88793a972a27092709740))).map Grid.toRows)
private def box28249_3_gram2_run0 : Option (Grid 12) := box28249_3_gram2_run0Rows.map Grid.ofRows
private theorem box28249_3_gram2_run0_eq : (box28249_3_gram1_left.bind (run row28249Orientation.signs 14 0x70a880a7a091a971a19097407140713070a88793a972a27092709740)) = box28249_3_gram2_run0 := by decide +kernel

private theorem box28249_3_gram2_run : box28249_3_gram1_left.bind (run row28249Orientation.signs 14 0x70a880a7a091a971a19097407140713070a88793a972a27092709740) = box28249_3_gram2_run0 :=
  box28249_3_gram2_run0_eq

def box28249_3_gram2 : Tree 12 := .close 14 0x70a880a7a091a971a19097407140713070a88793a972a27092709740
private theorem box28249_3_gram2_checked : box28249_3_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_3_gram2_run (by decide +kernel)

private def box28249_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram1_right.bind (run row28249Orientation.signs 2 0x70323270))).map Grid.toRows)
private def box28249_3_gram3_run0 : Option (Grid 12) := box28249_3_gram3_run0Rows.map Grid.ofRows
private theorem box28249_3_gram3_run0_eq : (box28249_3_gram1_right.bind (run row28249Orientation.signs 2 0x70323270)) = box28249_3_gram3_run0 := by decide +kernel

private theorem box28249_3_gram3_run : box28249_3_gram1_right.bind (run row28249Orientation.signs 2 0x70323270) = box28249_3_gram3_run0 :=
  box28249_3_gram3_run0_eq

private def box28249_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram3_run0 0 0 0 10 (-138279119140428) false).map Grid.toRows)
private def box28249_3_gram3_left : Option (Grid 12) := box28249_3_gram3_leftRows.map Grid.ofRows
private theorem box28249_3_gram3_left_eq : splitChild? row28249Orientation.signs box28249_3_gram3_run0 0 0 0 10 (-138279119140428) false = box28249_3_gram3_left := by decide +kernel

private def box28249_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram3_run0 0 0 0 10 (-138279119140428) true).map Grid.toRows)
private def box28249_3_gram3_right : Option (Grid 12) := box28249_3_gram3_rightRows.map Grid.ofRows
private theorem box28249_3_gram3_right_eq : splitChild? row28249Orientation.signs box28249_3_gram3_run0 0 0 0 10 (-138279119140428) true = box28249_3_gram3_right := by decide +kernel

private def box28249_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram3_left.bind (run row28249Orientation.signs 5 0xa091a190a981a190a940))).map Grid.toRows)
private def box28249_3_gram4_run0 : Option (Grid 12) := box28249_3_gram4_run0Rows.map Grid.ofRows
private theorem box28249_3_gram4_run0_eq : (box28249_3_gram3_left.bind (run row28249Orientation.signs 5 0xa091a190a981a190a940)) = box28249_3_gram4_run0 := by decide +kernel

private theorem box28249_3_gram4_run : box28249_3_gram3_left.bind (run row28249Orientation.signs 5 0xa091a190a981a190a940) = box28249_3_gram4_run0 :=
  box28249_3_gram4_run0_eq

private def box28249_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram4_run0 0 0 0 7 (107286513619157) false).map Grid.toRows)
private def box28249_3_gram4_left : Option (Grid 12) := box28249_3_gram4_leftRows.map Grid.ofRows
private theorem box28249_3_gram4_left_eq : splitChild? row28249Orientation.signs box28249_3_gram4_run0 0 0 0 7 (107286513619157) false = box28249_3_gram4_left := by decide +kernel

private def box28249_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram4_run0 0 0 0 7 (107286513619157) true).map Grid.toRows)
private def box28249_3_gram4_right : Option (Grid 12) := box28249_3_gram4_rightRows.map Grid.ofRows
private theorem box28249_3_gram4_right_eq : splitChild? row28249Orientation.signs box28249_3_gram4_run0 0 0 0 7 (107286513619157) true = box28249_3_gram4_right := by decide +kernel

private def box28249_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130))).map Grid.toRows)
private def box28249_3_gram5_run0 : Option (Grid 12) := box28249_3_gram5_run0Rows.map Grid.ofRows
private theorem box28249_3_gram5_run0_eq : (box28249_3_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130)) = box28249_3_gram5_run0 := by decide +kernel

private theorem box28249_3_gram5_run : box28249_3_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130) = box28249_3_gram5_run0 :=
  box28249_3_gram5_run0_eq

def box28249_3_gram5 : Tree 12 := .close 7 0xa981a971a190a970974071407130
private theorem box28249_3_gram5_checked : box28249_3_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_3_gram5_run (by decide +kernel)

private def box28249_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram4_right.bind (run row28249Orientation.signs 30 0xa981a9719871a190a970974081307130732070947184978380739743703287a1a190a9703270734071849743703287a1a97187a03270974071407320))).map Grid.toRows)
private def box28249_3_gram6_run0 : Option (Grid 12) := box28249_3_gram6_run0Rows.map Grid.ofRows
private theorem box28249_3_gram6_run0_eq : (box28249_3_gram4_right.bind (run row28249Orientation.signs 30 0xa981a9719871a190a970974081307130732070947184978380739743703287a1a190a9703270734071849743703287a1a97187a03270974071407320)) = box28249_3_gram6_run0 := by decide +kernel

private theorem box28249_3_gram6_run : box28249_3_gram4_right.bind (run row28249Orientation.signs 30 0xa981a9719871a190a970974081307130732070947184978380739743703287a1a190a9703270734071849743703287a1a97187a03270974071407320) = box28249_3_gram6_run0 :=
  box28249_3_gram6_run0_eq

def box28249_3_gram6 : Tree 12 := .close 30 0xa981a9719871a190a970974081307130732070947184978380739743703287a1a190a9703270734071849743703287a1a97187a03270974071407320
private theorem box28249_3_gram6_checked : box28249_3_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_3_gram6_run (by decide +kernel)

def box28249_3_gram4 : Tree 12 := .split 5 0xa091a190a981a190a940 0 7 (107286513619157) box28249_3_gram5 box28249_3_gram6
private theorem box28249_3_gram4_checked : box28249_3_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_3_gram4_run box28249_3_gram4_left_eq box28249_3_gram4_right_eq box28249_3_gram5_checked box28249_3_gram6_checked

private def box28249_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram3_right.bind (run row28249Orientation.signs 2 0xa981a480))).map Grid.toRows)
private def box28249_3_gram7_run0 : Option (Grid 12) := box28249_3_gram7_run0Rows.map Grid.ofRows
private theorem box28249_3_gram7_run0_eq : (box28249_3_gram3_right.bind (run row28249Orientation.signs 2 0xa981a480)) = box28249_3_gram7_run0 := by decide +kernel

private theorem box28249_3_gram7_run : box28249_3_gram3_right.bind (run row28249Orientation.signs 2 0xa981a480) = box28249_3_gram7_run0 :=
  box28249_3_gram7_run0_eq

private def box28249_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram7_run0 0 0 0 7 (107286513619157) false).map Grid.toRows)
private def box28249_3_gram7_left : Option (Grid 12) := box28249_3_gram7_leftRows.map Grid.ofRows
private theorem box28249_3_gram7_left_eq : splitChild? row28249Orientation.signs box28249_3_gram7_run0 0 0 0 7 (107286513619157) false = box28249_3_gram7_left := by decide +kernel

private def box28249_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram7_run0 0 0 0 7 (107286513619157) true).map Grid.toRows)
private def box28249_3_gram7_right : Option (Grid 12) := box28249_3_gram7_rightRows.map Grid.ofRows
private theorem box28249_3_gram7_right_eq : splitChild? row28249Orientation.signs box28249_3_gram7_run0 0 0 0 7 (107286513619157) true = box28249_3_gram7_right := by decide +kernel

private def box28249_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram7_left.bind (run row28249Orientation.signs 9 0xa084a074a083a481a490a390a190a9709740))).map Grid.toRows)
private def box28249_3_gram8_run0 : Option (Grid 12) := box28249_3_gram8_run0Rows.map Grid.ofRows
private theorem box28249_3_gram8_run0_eq : (box28249_3_gram7_left.bind (run row28249Orientation.signs 9 0xa084a074a083a481a490a390a190a9709740)) = box28249_3_gram8_run0 := by decide +kernel

private theorem box28249_3_gram8_run : box28249_3_gram7_left.bind (run row28249Orientation.signs 9 0xa084a074a083a481a490a390a190a9709740) = box28249_3_gram8_run0 :=
  box28249_3_gram8_run0_eq

def box28249_3_gram8 : Tree 12 := .close 9 0xa084a074a083a481a490a390a190a9709740
private theorem box28249_3_gram8_checked : box28249_3_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_3_gram8_run (by decide +kernel)

private def box28249_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram7_right.bind (run row28249Orientation.signs 13 0x7032a490a9703270739497409743703232707340703232707320))).map Grid.toRows)
private def box28249_3_gram9_run0 : Option (Grid 12) := box28249_3_gram9_run0Rows.map Grid.ofRows
private theorem box28249_3_gram9_run0_eq : (box28249_3_gram7_right.bind (run row28249Orientation.signs 13 0x7032a490a9703270739497409743703232707340703232707320)) = box28249_3_gram9_run0 := by decide +kernel

private theorem box28249_3_gram9_run : box28249_3_gram7_right.bind (run row28249Orientation.signs 13 0x7032a490a9703270739497409743703232707340703232707320) = box28249_3_gram9_run0 :=
  box28249_3_gram9_run0_eq

private def box28249_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram9_run0 0 0 0 10 (-111955382216165) false).map Grid.toRows)
private def box28249_3_gram9_left : Option (Grid 12) := box28249_3_gram9_leftRows.map Grid.ofRows
private theorem box28249_3_gram9_left_eq : splitChild? row28249Orientation.signs box28249_3_gram9_run0 0 0 0 10 (-111955382216165) false = box28249_3_gram9_left := by decide +kernel

private def box28249_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram9_run0 0 0 0 10 (-111955382216165) true).map Grid.toRows)
private def box28249_3_gram9_right : Option (Grid 12) := box28249_3_gram9_rightRows.map Grid.ofRows
private theorem box28249_3_gram9_right_eq : splitChild? row28249Orientation.signs box28249_3_gram9_run0 0 0 0 10 (-111955382216165) true = box28249_3_gram9_right := by decide +kernel

private def box28249_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram9_left.bind (run row28249Orientation.signs 14 0x80a480a3a493a983a38282a182a0a490a390a190a970a27097402130))).map Grid.toRows)
private def box28249_3_gram10_run0 : Option (Grid 12) := box28249_3_gram10_run0Rows.map Grid.ofRows
private theorem box28249_3_gram10_run0_eq : (box28249_3_gram9_left.bind (run row28249Orientation.signs 14 0x80a480a3a493a983a38282a182a0a490a390a190a970a27097402130)) = box28249_3_gram10_run0 := by decide +kernel

private theorem box28249_3_gram10_run : box28249_3_gram9_left.bind (run row28249Orientation.signs 14 0x80a480a3a493a983a38282a182a0a490a390a190a970a27097402130) = box28249_3_gram10_run0 :=
  box28249_3_gram10_run0_eq

def box28249_3_gram10 : Tree 12 := .close 14 0x80a480a3a493a983a38282a182a0a490a390a190a970a27097402130
private theorem box28249_3_gram10_checked : box28249_3_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box28249_3_gram10_run (by decide +kernel)

private def box28249_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram9_right.bind (run row28249Orientation.signs 31 0xa08480a384939873a38287a132a0a490a190a970a470a2709740a340823080a47194a983a3827032a48187a082a032a0a390a190a970a470a370a2709740))).map Grid.toRows)
private def box28249_3_gram11_run0 : Option (Grid 12) := box28249_3_gram11_run0Rows.map Grid.ofRows
private theorem box28249_3_gram11_run0_eq : (box28249_3_gram9_right.bind (run row28249Orientation.signs 31 0xa08480a384939873a38287a132a0a490a190a970a470a2709740a340823080a47194a983a3827032a48187a082a032a0a390a190a970a470a370a2709740)) = box28249_3_gram11_run0 := by decide +kernel

private theorem box28249_3_gram11_run : box28249_3_gram9_right.bind (run row28249Orientation.signs 31 0xa08480a384939873a38287a132a0a490a190a970a470a2709740a340823080a47194a983a3827032a48187a082a032a0a390a190a970a470a370a2709740) = box28249_3_gram11_run0 :=
  box28249_3_gram11_run0_eq

def box28249_3_gram11 : Tree 12 := .close 31 0xa08480a384939873a38287a132a0a490a190a970a470a2709740a340823080a47194a983a3827032a48187a082a032a0a390a190a970a470a370a2709740
private theorem box28249_3_gram11_checked : box28249_3_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box28249_3_gram11_run (by decide +kernel)

def box28249_3_gram9 : Tree 12 := .split 13 0x7032a490a9703270739497409743703232707340703232707320 0 10 (-111955382216165) box28249_3_gram10 box28249_3_gram11
private theorem box28249_3_gram9_checked : box28249_3_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box28249_3_gram9_run box28249_3_gram9_left_eq box28249_3_gram9_right_eq box28249_3_gram10_checked box28249_3_gram11_checked

def box28249_3_gram7 : Tree 12 := .split 2 0xa981a480 0 7 (107286513619157) box28249_3_gram8 box28249_3_gram9
private theorem box28249_3_gram7_checked : box28249_3_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_3_gram7_run box28249_3_gram7_left_eq box28249_3_gram7_right_eq box28249_3_gram8_checked box28249_3_gram9_checked

def box28249_3_gram3 : Tree 12 := .split 2 0x70323270 0 10 (-138279119140428) box28249_3_gram4 box28249_3_gram7
private theorem box28249_3_gram3_checked : box28249_3_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_3_gram3_run box28249_3_gram3_left_eq box28249_3_gram3_right_eq box28249_3_gram4_checked box28249_3_gram7_checked

def box28249_3_gram1 : Tree 12 := .split 1 0xa091 0 7 (77890455522366) box28249_3_gram2 box28249_3_gram3
private theorem box28249_3_gram1_checked : box28249_3_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_3_gram1_run box28249_3_gram1_left_eq box28249_3_gram1_right_eq box28249_3_gram2_checked box28249_3_gram3_checked

private def box28249_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_3_gram12_run0 : Option (Grid 12) := box28249_3_gram12_run0Rows.map Grid.ofRows
private theorem box28249_3_gram12_run0_eq : (box28249_3_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_3_gram12_run0 := by decide +kernel

private theorem box28249_3_gram12_run : box28249_3_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_3_gram12_run0 :=
  box28249_3_gram12_run0_eq

private def box28249_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram12_run0 0 0 0 7 (77890455522366) false).map Grid.toRows)
private def box28249_3_gram12_left : Option (Grid 12) := box28249_3_gram12_leftRows.map Grid.ofRows
private theorem box28249_3_gram12_left_eq : splitChild? row28249Orientation.signs box28249_3_gram12_run0 0 0 0 7 (77890455522366) false = box28249_3_gram12_left := by decide +kernel

private def box28249_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram12_run0 0 0 0 7 (77890455522366) true).map Grid.toRows)
private def box28249_3_gram12_right : Option (Grid 12) := box28249_3_gram12_rightRows.map Grid.ofRows
private theorem box28249_3_gram12_right_eq : splitChild? row28249Orientation.signs box28249_3_gram12_run0 0 0 0 7 (77890455522366) true = box28249_3_gram12_right := by decide +kernel

private def box28249_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram12_left.bind (run row28249Orientation.signs 10 0xb051951087939573b7818741a4907190a9709740))).map Grid.toRows)
private def box28249_3_gram13_run0 : Option (Grid 12) := box28249_3_gram13_run0Rows.map Grid.ofRows
private theorem box28249_3_gram13_run0_eq : (box28249_3_gram12_left.bind (run row28249Orientation.signs 10 0xb051951087939573b7818741a4907190a9709740)) = box28249_3_gram13_run0 := by decide +kernel

private theorem box28249_3_gram13_run : box28249_3_gram12_left.bind (run row28249Orientation.signs 10 0xb051951087939573b7818741a4907190a9709740) = box28249_3_gram13_run0 :=
  box28249_3_gram13_run0_eq

private def box28249_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram13_run0 0 0 0 10 (-32285383890911) false).map Grid.toRows)
private def box28249_3_gram13_left : Option (Grid 12) := box28249_3_gram13_leftRows.map Grid.ofRows
private theorem box28249_3_gram13_left_eq : splitChild? row28249Orientation.signs box28249_3_gram13_run0 0 0 0 10 (-32285383890911) false = box28249_3_gram13_left := by decide +kernel

private def box28249_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram13_run0 0 0 0 10 (-32285383890911) true).map Grid.toRows)
private def box28249_3_gram13_right : Option (Grid 12) := box28249_3_gram13_rightRows.map Grid.ofRows
private theorem box28249_3_gram13_right_eq : splitChild? row28249Orientation.signs box28249_3_gram13_run0 0 0 0 10 (-32285383890911) true = box28249_3_gram13_right := by decide +kernel

private def box28249_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram13_left.bind (run row28249Orientation.signs 5 0xa084a083a390a970a470))).map Grid.toRows)
private def box28249_3_gram14_run0 : Option (Grid 12) := box28249_3_gram14_run0Rows.map Grid.ofRows
private theorem box28249_3_gram14_run0_eq : (box28249_3_gram13_left.bind (run row28249Orientation.signs 5 0xa084a083a390a970a470)) = box28249_3_gram14_run0 := by decide +kernel

private theorem box28249_3_gram14_run : box28249_3_gram13_left.bind (run row28249Orientation.signs 5 0xa084a083a390a970a470) = box28249_3_gram14_run0 :=
  box28249_3_gram14_run0_eq

def box28249_3_gram14 : Tree 12 := .close 5 0xa084a083a390a970a470
private theorem box28249_3_gram14_checked : box28249_3_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box28249_3_gram14_run (by decide +kernel)

private def box28249_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram13_right.bind (run row28249Orientation.signs 32 0xa1b5b1a5ba95ba848493b483b4a0ba90a490b9709830951050a9a9b8b398b198b4a55491ba81b051a190b970a470984084308130951050a9b7a8b0a887a380a3a983ba81a190a940a340))).map Grid.toRows)
private def box28249_3_gram15_run0 : Option (Grid 12) := box28249_3_gram15_run0Rows.map Grid.ofRows
private theorem box28249_3_gram15_run0_eq : (box28249_3_gram13_right.bind (run row28249Orientation.signs 32 0xa1b5b1a5ba95ba848493b483b4a0ba90a490b9709830951050a9a9b8b398b198b4a55491ba81b051a190b970a470984084308130951050a9b7a8b0a887a380a3a983ba81a190a940a340)) = box28249_3_gram15_run0 := by decide +kernel

private def box28249_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram15_run0.bind (run row28249Orientation.signs 5 0xa1b5b1a5ba95ba848493))).map Grid.toRows)
private def box28249_3_gram15_run32 : Option (Grid 12) := box28249_3_gram15_run32Rows.map Grid.ofRows
private theorem box28249_3_gram15_run32_eq : (box28249_3_gram15_run0.bind (run row28249Orientation.signs 5 0xa1b5b1a5ba95ba848493)) = box28249_3_gram15_run32 := by decide +kernel

private theorem box28249_3_gram15_run : box28249_3_gram13_right.bind (run row28249Orientation.signs 37 0xa1b5b1a5ba95ba848493b483b4a0ba90a490b9709830951050a9a9b8b398b198b4a55491ba81b051a190b970a470984084308130951050a9b7a8b0a887a380a3a983ba81a190a940a340) = box28249_3_gram15_run32 :=
  run_from_eq row28249Orientation.signs 32 5 0xa1b5b1a5ba95ba848493b483b4a0ba90a490b9709830951050a9a9b8b398b198b4a55491ba81b051a190b970a470984084308130951050a9b7a8b0a887a380a3a983ba81a190a940a340 box28249_3_gram15_run0_eq (box28249_3_gram15_run32_eq)

def box28249_3_gram15 : Tree 12 := .close 37 0xa1b5b1a5ba95ba848493b483b4a0ba90a490b9709830951050a9a9b8b398b198b4a55491ba81b051a190b970a470984084308130951050a9b7a8b0a887a380a3a983ba81a190a940a340
private theorem box28249_3_gram15_checked : box28249_3_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box28249_3_gram15_run (by decide +kernel)

def box28249_3_gram13 : Tree 12 := .split 10 0xb051951087939573b7818741a4907190a9709740 0 10 (-32285383890911) box28249_3_gram14 box28249_3_gram15
private theorem box28249_3_gram13_checked : box28249_3_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box28249_3_gram13_run box28249_3_gram13_left_eq box28249_3_gram13_right_eq box28249_3_gram14_checked box28249_3_gram15_checked

private def box28249_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram12_right.bind (run row28249Orientation.signs 2 0x70323270))).map Grid.toRows)
private def box28249_3_gram16_run0 : Option (Grid 12) := box28249_3_gram16_run0Rows.map Grid.ofRows
private theorem box28249_3_gram16_run0_eq : (box28249_3_gram12_right.bind (run row28249Orientation.signs 2 0x70323270)) = box28249_3_gram16_run0 := by decide +kernel

private theorem box28249_3_gram16_run : box28249_3_gram12_right.bind (run row28249Orientation.signs 2 0x70323270) = box28249_3_gram16_run0 :=
  box28249_3_gram16_run0_eq

private def box28249_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram16_run0 0 0 0 10 (-32285383890911) false).map Grid.toRows)
private def box28249_3_gram16_left : Option (Grid 12) := box28249_3_gram16_leftRows.map Grid.ofRows
private theorem box28249_3_gram16_left_eq : splitChild? row28249Orientation.signs box28249_3_gram16_run0 0 0 0 10 (-32285383890911) false = box28249_3_gram16_left := by decide +kernel

private def box28249_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram16_run0 0 0 0 10 (-32285383890911) true).map Grid.toRows)
private def box28249_3_gram16_right : Option (Grid 12) := box28249_3_gram16_rightRows.map Grid.ofRows
private theorem box28249_3_gram16_right_eq : splitChild? row28249Orientation.signs box28249_3_gram16_run0 0 0 0 10 (-32285383890911) true = box28249_3_gram16_right := by decide +kernel

private def box28249_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram16_left.bind (run row28249Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box28249_3_gram17_run0 : Option (Grid 12) := box28249_3_gram17_run0Rows.map Grid.ofRows
private theorem box28249_3_gram17_run0_eq : (box28249_3_gram16_left.bind (run row28249Orientation.signs 1 0xb0a8)) = box28249_3_gram17_run0 := by decide +kernel

private theorem box28249_3_gram17_run : box28249_3_gram16_left.bind (run row28249Orientation.signs 1 0xb0a8) = box28249_3_gram17_run0 :=
  box28249_3_gram17_run0_eq

private def box28249_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram17_run0 0 0 0 7 (107286513619157) false).map Grid.toRows)
private def box28249_3_gram17_left : Option (Grid 12) := box28249_3_gram17_leftRows.map Grid.ofRows
private theorem box28249_3_gram17_left_eq : splitChild? row28249Orientation.signs box28249_3_gram17_run0 0 0 0 7 (107286513619157) false = box28249_3_gram17_left := by decide +kernel

private def box28249_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram17_run0 0 0 0 7 (107286513619157) true).map Grid.toRows)
private def box28249_3_gram17_right : Option (Grid 12) := box28249_3_gram17_rightRows.map Grid.ofRows
private theorem box28249_3_gram17_right_eq : splitChild? row28249Orientation.signs box28249_3_gram17_run0 0 0 0 7 (107286513619157) true = box28249_3_gram17_right := by decide +kernel

private def box28249_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram17_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340))).map Grid.toRows)
private def box28249_3_gram18_run0 : Option (Grid 12) := box28249_3_gram18_run0Rows.map Grid.ofRows
private theorem box28249_3_gram18_run0_eq : (box28249_3_gram17_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340)) = box28249_3_gram18_run0 := by decide +kernel

private theorem box28249_3_gram18_run : box28249_3_gram17_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340) = box28249_3_gram18_run0 :=
  box28249_3_gram18_run0_eq

def box28249_3_gram18 : Tree 12 := .close 6 0x73a88793a390a97097407340
private theorem box28249_3_gram18_checked : box28249_3_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box28249_3_gram18_run (by decide +kernel)

private def box28249_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram17_right.bind (run row28249Orientation.signs 32 0x6397b296b06276327032ba81327097407140639760977394719476327032927032709740639773947632703232709740a620639760977394769270329270327097407340974370326390a190a970a270327097407340703232707320))).map Grid.toRows)
private def box28249_3_gram19_run0 : Option (Grid 12) := box28249_3_gram19_run0Rows.map Grid.ofRows
private theorem box28249_3_gram19_run0_eq : (box28249_3_gram17_right.bind (run row28249Orientation.signs 32 0x6397b296b06276327032ba81327097407140639760977394719476327032927032709740639773947632703232709740a620639760977394769270329270327097407340974370326390a190a970a270327097407340703232707320)) = box28249_3_gram19_run0 := by decide +kernel

private def box28249_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram19_run0.bind (run row28249Orientation.signs 14 0x6397b296b06276327032ba8132709740714063976097739471947632))).map Grid.toRows)
private def box28249_3_gram19_run32 : Option (Grid 12) := box28249_3_gram19_run32Rows.map Grid.ofRows
private theorem box28249_3_gram19_run32_eq : (box28249_3_gram19_run0.bind (run row28249Orientation.signs 14 0x6397b296b06276327032ba8132709740714063976097739471947632)) = box28249_3_gram19_run32 := by decide +kernel

private theorem box28249_3_gram19_run : box28249_3_gram17_right.bind (run row28249Orientation.signs 46 0x6397b296b06276327032ba81327097407140639760977394719476327032927032709740639773947632703232709740a620639760977394769270329270327097407340974370326390a190a970a270327097407340703232707320) = box28249_3_gram19_run32 :=
  run_from_eq row28249Orientation.signs 32 14 0x6397b296b06276327032ba81327097407140639760977394719476327032927032709740639773947632703232709740a620639760977394769270329270327097407340974370326390a190a970a270327097407340703232707320 box28249_3_gram19_run0_eq (box28249_3_gram19_run32_eq)

private def box28249_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram19_run32 0 0 0 10 (-58958514591407) false).map Grid.toRows)
private def box28249_3_gram19_left : Option (Grid 12) := box28249_3_gram19_leftRows.map Grid.ofRows
private theorem box28249_3_gram19_left_eq : splitChild? row28249Orientation.signs box28249_3_gram19_run32 0 0 0 10 (-58958514591407) false = box28249_3_gram19_left := by decide +kernel

private def box28249_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_3_gram19_run32 0 0 0 10 (-58958514591407) true).map Grid.toRows)
private def box28249_3_gram19_right : Option (Grid 12) := box28249_3_gram19_rightRows.map Grid.ofRows
private theorem box28249_3_gram19_right_eq : splitChild? row28249Orientation.signs box28249_3_gram19_run32 0 0 0 10 (-58958514591407) true = box28249_3_gram19_right := by decide +kernel

private def box28249_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram19_left.bind (run row28249Orientation.signs 32 0xa983a963a3b263a2a362a63232a0a970a2709740b3a86397ba96b296a296a376a6b5739465737563a382a63276327032b97182a032a0ba90a970a270974071409210b7a8b0a86397b1a5739487a375a387932173a382b7627632703275a182a032a0ba90a190a970a370a27097402130))).map Grid.toRows)
private def box28249_3_gram20_run0 : Option (Grid 12) := box28249_3_gram20_run0Rows.map Grid.ofRows
private theorem box28249_3_gram20_run0_eq : (box28249_3_gram19_left.bind (run row28249Orientation.signs 32 0xa983a963a3b263a2a362a63232a0a970a2709740b3a86397ba96b296a296a376a6b5739465737563a382a63276327032b97182a032a0ba90a970a270974071409210b7a8b0a86397b1a5739487a375a387932173a382b7627632703275a182a032a0ba90a190a970a370a27097402130)) = box28249_3_gram20_run0 := by decide +kernel

private def box28249_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram20_run0.bind (run row28249Orientation.signs 24 0xa983a963a3b263a2a362a63232a0a970a2709740b3a86397ba96b296a296a376a6b5739465737563a382a63276327032))).map Grid.toRows)
private def box28249_3_gram20_run32 : Option (Grid 12) := box28249_3_gram20_run32Rows.map Grid.ofRows
private theorem box28249_3_gram20_run32_eq : (box28249_3_gram20_run0.bind (run row28249Orientation.signs 24 0xa983a963a3b263a2a362a63232a0a970a2709740b3a86397ba96b296a296a376a6b5739465737563a382a63276327032)) = box28249_3_gram20_run32 := by decide +kernel

private theorem box28249_3_gram20_run : box28249_3_gram19_left.bind (run row28249Orientation.signs 56 0xa983a963a3b263a2a362a63232a0a970a2709740b3a86397ba96b296a296a376a6b5739465737563a382a63276327032b97182a032a0ba90a970a270974071409210b7a8b0a86397b1a5739487a375a387932173a382b7627632703275a182a032a0ba90a190a970a370a27097402130) = box28249_3_gram20_run32 :=
  run_from_eq row28249Orientation.signs 32 24 0xa983a963a3b263a2a362a63232a0a970a2709740b3a86397ba96b296a296a376a6b5739465737563a382a63276327032b97182a032a0ba90a970a270974071409210b7a8b0a86397b1a5739487a375a387932173a382b7627632703275a182a032a0ba90a190a970a370a27097402130 box28249_3_gram20_run0_eq (box28249_3_gram20_run32_eq)

def box28249_3_gram20 : Tree 12 := .close 56 0xa983a963a3b263a2a362a63232a0a970a2709740b3a86397ba96b296a296a376a6b5739465737563a382a63276327032b97182a032a0ba90a970a270974071409210b7a8b0a86397b1a5739487a375a387932173a382b7627632703275a182a032a0ba90a190a970a370a27097402130
private theorem box28249_3_gram20_checked : box28249_3_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_3_gram20_run (by decide +kernel)

private def box28249_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram19_right.bind (run row28249Orientation.signs 26 0xa632a391a2903290a190a9709740a92063a992a6a296a376a6b565737563a6327632703275a192a032a0ba90a190a970a370a270))).map Grid.toRows)
private def box28249_3_gram21_run0 : Option (Grid 12) := box28249_3_gram21_run0Rows.map Grid.ofRows
private theorem box28249_3_gram21_run0_eq : (box28249_3_gram19_right.bind (run row28249Orientation.signs 26 0xa632a391a2903290a190a9709740a92063a992a6a296a376a6b565737563a6327632703275a192a032a0ba90a190a970a370a270)) = box28249_3_gram21_run0 := by decide +kernel

private theorem box28249_3_gram21_run : box28249_3_gram19_right.bind (run row28249Orientation.signs 26 0xa632a391a2903290a190a9709740a92063a992a6a296a376a6b565737563a6327632703275a192a032a0ba90a190a970a370a270) = box28249_3_gram21_run0 :=
  box28249_3_gram21_run0_eq

def box28249_3_gram21 : Tree 12 := .close 26 0xa632a391a2903290a190a9709740a92063a992a6a296a376a6b565737563a6327632703275a192a032a0ba90a190a970a370a270
private theorem box28249_3_gram21_checked : box28249_3_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box28249_3_gram21_run (by decide +kernel)

def box28249_3_gram19 : Tree 12 := .split 46 0x6397b296b06276327032ba81327097407140639760977394719476327032927032709740639773947632703232709740a620639760977394769270329270327097407340974370326390a190a970a270327097407340703232707320 0 10 (-58958514591407) box28249_3_gram20 box28249_3_gram21
private theorem box28249_3_gram19_checked : box28249_3_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box28249_3_gram19_run box28249_3_gram19_left_eq box28249_3_gram19_right_eq box28249_3_gram20_checked box28249_3_gram21_checked

def box28249_3_gram17 : Tree 12 := .split 1 0xb0a8 0 7 (107286513619157) box28249_3_gram18 box28249_3_gram19
private theorem box28249_3_gram17_checked : box28249_3_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box28249_3_gram17_run box28249_3_gram17_left_eq box28249_3_gram17_right_eq box28249_3_gram18_checked box28249_3_gram19_checked

private def box28249_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_3_gram16_right.bind (run row28249Orientation.signs 30 0xb891b981b9a0b910b0a8b1a5ba90b0a8ba90b0a8ba90b0a8ba81b081a19098308130b1a580a3a983ba81a190a9409840a34080a3a470a370a430a130))).map Grid.toRows)
private def box28249_3_gram22_run0 : Option (Grid 12) := box28249_3_gram22_run0Rows.map Grid.ofRows
private theorem box28249_3_gram22_run0_eq : (box28249_3_gram16_right.bind (run row28249Orientation.signs 30 0xb891b981b9a0b910b0a8b1a5ba90b0a8ba90b0a8ba90b0a8ba81b081a19098308130b1a580a3a983ba81a190a9409840a34080a3a470a370a430a130)) = box28249_3_gram22_run0 := by decide +kernel

private theorem box28249_3_gram22_run : box28249_3_gram16_right.bind (run row28249Orientation.signs 30 0xb891b981b9a0b910b0a8b1a5ba90b0a8ba90b0a8ba90b0a8ba81b081a19098308130b1a580a3a983ba81a190a9409840a34080a3a470a370a430a130) = box28249_3_gram22_run0 :=
  box28249_3_gram22_run0_eq

def box28249_3_gram22 : Tree 12 := .close 30 0xb891b981b9a0b910b0a8b1a5ba90b0a8ba90b0a8ba90b0a8ba81b081a19098308130b1a580a3a983ba81a190a9409840a34080a3a470a370a430a130
private theorem box28249_3_gram22_checked : box28249_3_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box28249_3_gram22_run (by decide +kernel)

def box28249_3_gram16 : Tree 12 := .split 2 0x70323270 0 10 (-32285383890911) box28249_3_gram17 box28249_3_gram22
private theorem box28249_3_gram16_checked : box28249_3_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box28249_3_gram16_run box28249_3_gram16_left_eq box28249_3_gram16_right_eq box28249_3_gram17_checked box28249_3_gram22_checked

def box28249_3_gram12 : Tree 12 := .split 1 0xa930 0 7 (77890455522366) box28249_3_gram13 box28249_3_gram16
private theorem box28249_3_gram12_checked : box28249_3_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_3_gram12_run box28249_3_gram12_left_eq box28249_3_gram12_right_eq box28249_3_gram13_checked box28249_3_gram16_checked

def box28249_3_gram0 : Tree 12 := .split 5 0xa083a273904395318230 0 10 (-85631645291902) box28249_3_gram1 box28249_3_gram12
private theorem box28249_3_gram0_checked : box28249_3_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_3_start = true :=
  Tree.checkToFrom_split_eq box28249_3_gram0_run box28249_3_gram0_left_eq box28249_3_gram0_right_eq box28249_3_gram1_checked box28249_3_gram12_checked

def box28249_3 : CoherenceTree 12 := .box box28249_3_gram0

theorem box28249_3_checked : box28249_3.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box28249_3_gram0)
    box28249_3_start_eq box28249_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
