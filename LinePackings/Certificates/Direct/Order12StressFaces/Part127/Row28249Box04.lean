module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box28249_4_start : Option (Grid 12) := box28249_4_startRows.map Grid.ofRows
private theorem box28249_4_start_eq : (some (angleStart row28249Pattern row28249Cuts (205265626766245, 205635062673177))) = box28249_4_start := by decide +kernel

private def box28249_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_start.bind (run row28249Orientation.signs 4 0xa083904395318230))).map Grid.toRows)
private def box28249_4_gram0_run0 : Option (Grid 12) := box28249_4_gram0_run0Rows.map Grid.ofRows
private theorem box28249_4_gram0_run0_eq : (box28249_4_start.bind (run row28249Orientation.signs 4 0xa083904395318230)) = box28249_4_gram0_run0 := by decide +kernel

private theorem box28249_4_gram0_run : box28249_4_start.bind (run row28249Orientation.signs 4 0xa083904395318230) = box28249_4_gram0_run0 :=
  box28249_4_gram0_run0_eq

private def box28249_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram0_run0 0 0 0 10 (-85166286464492) false).map Grid.toRows)
private def box28249_4_gram0_left : Option (Grid 12) := box28249_4_gram0_leftRows.map Grid.ofRows
private theorem box28249_4_gram0_left_eq : splitChild? row28249Orientation.signs box28249_4_gram0_run0 0 0 0 10 (-85166286464492) false = box28249_4_gram0_left := by decide +kernel

private def box28249_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram0_run0 0 0 0 10 (-85166286464492) true).map Grid.toRows)
private def box28249_4_gram0_right : Option (Grid 12) := box28249_4_gram0_rightRows.map Grid.ofRows
private theorem box28249_4_gram0_right_eq : splitChild? row28249Orientation.signs box28249_4_gram0_run0 0 0 0 10 (-85166286464492) true = box28249_4_gram0_right := by decide +kernel

private def box28249_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981))).map Grid.toRows)
private def box28249_4_gram1_run0 : Option (Grid 12) := box28249_4_gram1_run0Rows.map Grid.ofRows
private theorem box28249_4_gram1_run0_eq : (box28249_4_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981)) = box28249_4_gram1_run0 := by decide +kernel

private theorem box28249_4_gram1_run : box28249_4_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981) = box28249_4_gram1_run0 :=
  box28249_4_gram1_run0_eq

private def box28249_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram1_run0 0 0 0 7 (78329575373334) false).map Grid.toRows)
private def box28249_4_gram1_left : Option (Grid 12) := box28249_4_gram1_leftRows.map Grid.ofRows
private theorem box28249_4_gram1_left_eq : splitChild? row28249Orientation.signs box28249_4_gram1_run0 0 0 0 7 (78329575373334) false = box28249_4_gram1_left := by decide +kernel

private def box28249_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram1_run0 0 0 0 7 (78329575373334) true).map Grid.toRows)
private def box28249_4_gram1_right : Option (Grid 12) := box28249_4_gram1_rightRows.map Grid.ofRows
private theorem box28249_4_gram1_right_eq : splitChild? row28249Orientation.signs box28249_4_gram1_run0 0 0 0 7 (78329575373334) true = box28249_4_gram1_right := by decide +kernel

private def box28249_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram1_left.bind (run row28249Orientation.signs 12 0x70a880a78793a091a931a190a3709740734070a887939740))).map Grid.toRows)
private def box28249_4_gram2_run0 : Option (Grid 12) := box28249_4_gram2_run0Rows.map Grid.ofRows
private theorem box28249_4_gram2_run0_eq : (box28249_4_gram1_left.bind (run row28249Orientation.signs 12 0x70a880a78793a091a931a190a3709740734070a887939740)) = box28249_4_gram2_run0 := by decide +kernel

private theorem box28249_4_gram2_run : box28249_4_gram1_left.bind (run row28249Orientation.signs 12 0x70a880a78793a091a931a190a3709740734070a887939740) = box28249_4_gram2_run0 :=
  box28249_4_gram2_run0_eq

def box28249_4_gram2 : Tree 12 := .close 12 0x70a880a78793a091a931a190a3709740734070a887939740
private theorem box28249_4_gram2_checked : box28249_4_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_4_gram2_run (by decide +kernel)

private def box28249_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram1_right.bind (run row28249Orientation.signs 2 0x70323270))).map Grid.toRows)
private def box28249_4_gram3_run0 : Option (Grid 12) := box28249_4_gram3_run0Rows.map Grid.ofRows
private theorem box28249_4_gram3_run0_eq : (box28249_4_gram1_right.bind (run row28249Orientation.signs 2 0x70323270)) = box28249_4_gram3_run0 := by decide +kernel

private theorem box28249_4_gram3_run : box28249_4_gram1_right.bind (run row28249Orientation.signs 2 0x70323270) = box28249_4_gram3_run0 :=
  box28249_4_gram3_run0_eq

private def box28249_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram3_run0 0 0 0 10 (-137365314078529) false).map Grid.toRows)
private def box28249_4_gram3_left : Option (Grid 12) := box28249_4_gram3_leftRows.map Grid.ofRows
private theorem box28249_4_gram3_left_eq : splitChild? row28249Orientation.signs box28249_4_gram3_run0 0 0 0 10 (-137365314078529) false = box28249_4_gram3_left := by decide +kernel

private def box28249_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram3_run0 0 0 0 10 (-137365314078529) true).map Grid.toRows)
private def box28249_4_gram3_right : Option (Grid 12) := box28249_4_gram3_rightRows.map Grid.ofRows
private theorem box28249_4_gram3_right_eq : splitChild? row28249Orientation.signs box28249_4_gram3_run0 0 0 0 10 (-137365314078529) true = box28249_4_gram3_right := by decide +kernel

private def box28249_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram3_left.bind (run row28249Orientation.signs 7 0xa190a091a981a190a981a190a940))).map Grid.toRows)
private def box28249_4_gram4_run0 : Option (Grid 12) := box28249_4_gram4_run0Rows.map Grid.ofRows
private theorem box28249_4_gram4_run0_eq : (box28249_4_gram3_left.bind (run row28249Orientation.signs 7 0xa190a091a981a190a981a190a940)) = box28249_4_gram4_run0 := by decide +kernel

private theorem box28249_4_gram4_run : box28249_4_gram3_left.bind (run row28249Orientation.signs 7 0xa190a091a981a190a981a190a940) = box28249_4_gram4_run0 :=
  box28249_4_gram4_run0_eq

private def box28249_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram4_run0 0 0 0 7 (107413761685303) false).map Grid.toRows)
private def box28249_4_gram4_left : Option (Grid 12) := box28249_4_gram4_leftRows.map Grid.ofRows
private theorem box28249_4_gram4_left_eq : splitChild? row28249Orientation.signs box28249_4_gram4_run0 0 0 0 7 (107413761685303) false = box28249_4_gram4_left := by decide +kernel

private def box28249_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram4_run0 0 0 0 7 (107413761685303) true).map Grid.toRows)
private def box28249_4_gram4_right : Option (Grid 12) := box28249_4_gram4_rightRows.map Grid.ofRows
private theorem box28249_4_gram4_right_eq : splitChild? row28249Orientation.signs box28249_4_gram4_run0 0 0 0 7 (107413761685303) true = box28249_4_gram4_right := by decide +kernel

private def box28249_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130))).map Grid.toRows)
private def box28249_4_gram5_run0 : Option (Grid 12) := box28249_4_gram5_run0Rows.map Grid.ofRows
private theorem box28249_4_gram5_run0_eq : (box28249_4_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130)) = box28249_4_gram5_run0 := by decide +kernel

private theorem box28249_4_gram5_run : box28249_4_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130) = box28249_4_gram5_run0 :=
  box28249_4_gram5_run0_eq

def box28249_4_gram5 : Tree 12 := .close 7 0xa981a971a190a970974071407130
private theorem box28249_4_gram5_checked : box28249_4_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_4_gram5_run (by decide +kernel)

private def box28249_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram4_right.bind (run row28249Orientation.signs 32 0x847287a182a1a2714231a1907190a970a2709740324021408130213042103210428721877094718497838273817380739743703287a1a091a971a190a97032707340213071849743703287a1a091a97187a03270974071407320))).map Grid.toRows)
private def box28249_4_gram6_run0 : Option (Grid 12) := box28249_4_gram6_run0Rows.map Grid.ofRows
private theorem box28249_4_gram6_run0_eq : (box28249_4_gram4_right.bind (run row28249Orientation.signs 32 0x847287a182a1a2714231a1907190a970a2709740324021408130213042103210428721877094718497838273817380739743703287a1a091a971a190a97032707340213071849743703287a1a091a97187a03270974071407320)) = box28249_4_gram6_run0 := by decide +kernel

private def box28249_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram6_run0.bind (run row28249Orientation.signs 13 0x847287a182a1a2714231a1907190a970a2709740324021408130))).map Grid.toRows)
private def box28249_4_gram6_run32 : Option (Grid 12) := box28249_4_gram6_run32Rows.map Grid.ofRows
private theorem box28249_4_gram6_run32_eq : (box28249_4_gram6_run0.bind (run row28249Orientation.signs 13 0x847287a182a1a2714231a1907190a970a2709740324021408130)) = box28249_4_gram6_run32 := by decide +kernel

private theorem box28249_4_gram6_run : box28249_4_gram4_right.bind (run row28249Orientation.signs 45 0x847287a182a1a2714231a1907190a970a2709740324021408130213042103210428721877094718497838273817380739743703287a1a091a971a190a97032707340213071849743703287a1a091a97187a03270974071407320) = box28249_4_gram6_run32 :=
  run_from_eq row28249Orientation.signs 32 13 0x847287a182a1a2714231a1907190a970a2709740324021408130213042103210428721877094718497838273817380739743703287a1a091a971a190a97032707340213071849743703287a1a091a97187a03270974071407320 box28249_4_gram6_run0_eq (box28249_4_gram6_run32_eq)

def box28249_4_gram6 : Tree 12 := .close 45 0x847287a182a1a2714231a1907190a970a2709740324021408130213042103210428721877094718497838273817380739743703287a1a091a971a190a97032707340213071849743703287a1a091a97187a03270974071407320
private theorem box28249_4_gram6_checked : box28249_4_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_4_gram6_run (by decide +kernel)

def box28249_4_gram4 : Tree 12 := .split 7 0xa190a091a981a190a981a190a940 0 7 (107413761685303) box28249_4_gram5 box28249_4_gram6
private theorem box28249_4_gram4_checked : box28249_4_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_4_gram4_run box28249_4_gram4_left_eq box28249_4_gram4_right_eq box28249_4_gram5_checked box28249_4_gram6_checked

private def box28249_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram3_right.bind (run row28249Orientation.signs 2 0xa340a480))).map Grid.toRows)
private def box28249_4_gram7_run0 : Option (Grid 12) := box28249_4_gram7_run0Rows.map Grid.ofRows
private theorem box28249_4_gram7_run0_eq : (box28249_4_gram3_right.bind (run row28249Orientation.signs 2 0xa340a480)) = box28249_4_gram7_run0 := by decide +kernel

private theorem box28249_4_gram7_run : box28249_4_gram3_right.bind (run row28249Orientation.signs 2 0xa340a480) = box28249_4_gram7_run0 :=
  box28249_4_gram7_run0_eq

private def box28249_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram7_run0 0 0 0 7 (107413761685303) false).map Grid.toRows)
private def box28249_4_gram7_left : Option (Grid 12) := box28249_4_gram7_leftRows.map Grid.ofRows
private theorem box28249_4_gram7_left_eq : splitChild? row28249Orientation.signs box28249_4_gram7_run0 0 0 0 7 (107413761685303) false = box28249_4_gram7_left := by decide +kernel

private def box28249_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram7_run0 0 0 0 7 (107413761685303) true).map Grid.toRows)
private def box28249_4_gram7_right : Option (Grid 12) := box28249_4_gram7_rightRows.map Grid.ofRows
private theorem box28249_4_gram7_right_eq : splitChild? row28249Orientation.signs box28249_4_gram7_run0 0 0 0 7 (107413761685303) true = box28249_4_gram7_right := by decide +kernel

private def box28249_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram7_left.bind (run row28249Orientation.signs 9 0xa097a074a983a481a490a390a190a9709740))).map Grid.toRows)
private def box28249_4_gram8_run0 : Option (Grid 12) := box28249_4_gram8_run0Rows.map Grid.ofRows
private theorem box28249_4_gram8_run0_eq : (box28249_4_gram7_left.bind (run row28249Orientation.signs 9 0xa097a074a983a481a490a390a190a9709740)) = box28249_4_gram8_run0 := by decide +kernel

private theorem box28249_4_gram8_run : box28249_4_gram7_left.bind (run row28249Orientation.signs 9 0xa097a074a983a481a490a390a190a9709740) = box28249_4_gram8_run0 :=
  box28249_4_gram8_run0_eq

def box28249_4_gram8 : Tree 12 := .close 9 0xa097a074a983a481a490a390a190a9709740
private theorem box28249_4_gram8_checked : box28249_4_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_4_gram8_run (by decide +kernel)

private def box28249_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram7_right.bind (run row28249Orientation.signs 14 0x71407032a490a9703270739497409743703232707340703232707320))).map Grid.toRows)
private def box28249_4_gram9_run0 : Option (Grid 12) := box28249_4_gram9_run0Rows.map Grid.ofRows
private theorem box28249_4_gram9_run0_eq : (box28249_4_gram7_right.bind (run row28249Orientation.signs 14 0x71407032a490a9703270739497409743703232707340703232707320)) = box28249_4_gram9_run0 := by decide +kernel

private theorem box28249_4_gram9_run : box28249_4_gram7_right.bind (run row28249Orientation.signs 14 0x71407032a490a9703270739497409743703232707340703232707320) = box28249_4_gram9_run0 :=
  box28249_4_gram9_run0_eq

private def box28249_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram9_run0 0 0 0 10 (-111265800271511) false).map Grid.toRows)
private def box28249_4_gram9_left : Option (Grid 12) := box28249_4_gram9_leftRows.map Grid.ofRows
private theorem box28249_4_gram9_left_eq : splitChild? row28249Orientation.signs box28249_4_gram9_run0 0 0 0 10 (-111265800271511) false = box28249_4_gram9_left := by decide +kernel

private def box28249_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram9_run0 0 0 0 10 (-111265800271511) true).map Grid.toRows)
private def box28249_4_gram9_right : Option (Grid 12) := box28249_4_gram9_rightRows.map Grid.ofRows
private theorem box28249_4_gram9_right_eq : splitChild? row28249Orientation.signs box28249_4_gram9_run0 0 0 0 10 (-111265800271511) true = box28249_4_gram9_right := by decide +kernel

private def box28249_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram9_left.bind (run row28249Orientation.signs 21 0x40a880a7a09780a387938493a9839873a38287a182a187a082a0a490a390a190a970a270327097402130))).map Grid.toRows)
private def box28249_4_gram10_run0 : Option (Grid 12) := box28249_4_gram10_run0Rows.map Grid.ofRows
private theorem box28249_4_gram10_run0_eq : (box28249_4_gram9_left.bind (run row28249Orientation.signs 21 0x40a880a7a09780a387938493a9839873a38287a182a187a082a0a490a390a190a970a270327097402130)) = box28249_4_gram10_run0 := by decide +kernel

private theorem box28249_4_gram10_run : box28249_4_gram9_left.bind (run row28249Orientation.signs 21 0x40a880a7a09780a387938493a9839873a38287a182a187a082a0a490a390a190a970a270327097402130) = box28249_4_gram10_run0 :=
  box28249_4_gram10_run0_eq

def box28249_4_gram10 : Tree 12 := .close 21 0x40a880a7a09780a387938493a9839873a38287a182a187a082a0a490a390a190a970a270327097402130
private theorem box28249_4_gram10_checked : box28249_4_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box28249_4_gram10_run (by decide +kernel)

private def box28249_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram9_right.bind (run row28249Orientation.signs 32 0x40a880a4a08480a3a4938493a9839873a38287a182a132a0a470a270a340a13021307194a27382732173a382703287a187a082a032a0a390a190a970a470a370a2709740))).map Grid.toRows)
private def box28249_4_gram11_run0 : Option (Grid 12) := box28249_4_gram11_run0Rows.map Grid.ofRows
private theorem box28249_4_gram11_run0_eq : (box28249_4_gram9_right.bind (run row28249Orientation.signs 32 0x40a880a4a08480a3a4938493a9839873a38287a182a132a0a470a270a340a13021307194a27382732173a382703287a187a082a032a0a390a190a970a470a370a2709740)) = box28249_4_gram11_run0 := by decide +kernel

private def box28249_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram11_run0.bind (run row28249Orientation.signs 2 0x40a880a4))).map Grid.toRows)
private def box28249_4_gram11_run32 : Option (Grid 12) := box28249_4_gram11_run32Rows.map Grid.ofRows
private theorem box28249_4_gram11_run32_eq : (box28249_4_gram11_run0.bind (run row28249Orientation.signs 2 0x40a880a4)) = box28249_4_gram11_run32 := by decide +kernel

private theorem box28249_4_gram11_run : box28249_4_gram9_right.bind (run row28249Orientation.signs 34 0x40a880a4a08480a3a4938493a9839873a38287a182a132a0a470a270a340a13021307194a27382732173a382703287a187a082a032a0a390a190a970a470a370a2709740) = box28249_4_gram11_run32 :=
  run_from_eq row28249Orientation.signs 32 2 0x40a880a4a08480a3a4938493a9839873a38287a182a132a0a470a270a340a13021307194a27382732173a382703287a187a082a032a0a390a190a970a470a370a2709740 box28249_4_gram11_run0_eq (box28249_4_gram11_run32_eq)

def box28249_4_gram11 : Tree 12 := .close 34 0x40a880a4a08480a3a4938493a9839873a38287a182a132a0a470a270a340a13021307194a27382732173a382703287a187a082a032a0a390a190a970a470a370a2709740
private theorem box28249_4_gram11_checked : box28249_4_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box28249_4_gram11_run (by decide +kernel)

def box28249_4_gram9 : Tree 12 := .split 14 0x71407032a490a9703270739497409743703232707340703232707320 0 10 (-111265800271511) box28249_4_gram10 box28249_4_gram11
private theorem box28249_4_gram9_checked : box28249_4_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box28249_4_gram9_run box28249_4_gram9_left_eq box28249_4_gram9_right_eq box28249_4_gram10_checked box28249_4_gram11_checked

def box28249_4_gram7 : Tree 12 := .split 2 0xa340a480 0 7 (107413761685303) box28249_4_gram8 box28249_4_gram9
private theorem box28249_4_gram7_checked : box28249_4_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_4_gram7_run box28249_4_gram7_left_eq box28249_4_gram7_right_eq box28249_4_gram8_checked box28249_4_gram9_checked

def box28249_4_gram3 : Tree 12 := .split 2 0x70323270 0 10 (-137365314078529) box28249_4_gram4 box28249_4_gram7
private theorem box28249_4_gram3_checked : box28249_4_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_4_gram3_run box28249_4_gram3_left_eq box28249_4_gram3_right_eq box28249_4_gram4_checked box28249_4_gram7_checked

def box28249_4_gram1 : Tree 12 := .split 2 0xa091a981 0 7 (78329575373334) box28249_4_gram2 box28249_4_gram3
private theorem box28249_4_gram1_checked : box28249_4_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_4_gram1_run box28249_4_gram1_left_eq box28249_4_gram1_right_eq box28249_4_gram2_checked box28249_4_gram3_checked

private def box28249_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_4_gram12_run0 : Option (Grid 12) := box28249_4_gram12_run0Rows.map Grid.ofRows
private theorem box28249_4_gram12_run0_eq : (box28249_4_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_4_gram12_run0 := by decide +kernel

private theorem box28249_4_gram12_run : box28249_4_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_4_gram12_run0 :=
  box28249_4_gram12_run0_eq

private def box28249_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram12_run0 0 0 0 7 (78329575373334) false).map Grid.toRows)
private def box28249_4_gram12_left : Option (Grid 12) := box28249_4_gram12_leftRows.map Grid.ofRows
private theorem box28249_4_gram12_left_eq : splitChild? row28249Orientation.signs box28249_4_gram12_run0 0 0 0 7 (78329575373334) false = box28249_4_gram12_left := by decide +kernel

private def box28249_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram12_run0 0 0 0 7 (78329575373334) true).map Grid.toRows)
private def box28249_4_gram12_right : Option (Grid 12) := box28249_4_gram12_rightRows.map Grid.ofRows
private theorem box28249_4_gram12_right_eq : splitChild? row28249Orientation.signs box28249_4_gram12_run0 0 0 0 7 (78329575373334) true = box28249_4_gram12_right := by decide +kernel

private def box28249_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram12_left.bind (run row28249Orientation.signs 9 0xb0515091b78195738741a4907190a9709740))).map Grid.toRows)
private def box28249_4_gram13_run0 : Option (Grid 12) := box28249_4_gram13_run0Rows.map Grid.ofRows
private theorem box28249_4_gram13_run0_eq : (box28249_4_gram12_left.bind (run row28249Orientation.signs 9 0xb0515091b78195738741a4907190a9709740)) = box28249_4_gram13_run0 := by decide +kernel

private theorem box28249_4_gram13_run : box28249_4_gram12_left.bind (run row28249Orientation.signs 9 0xb0515091b78195738741a4907190a9709740) = box28249_4_gram13_run0 :=
  box28249_4_gram13_run0_eq

private def box28249_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram13_run0 0 0 0 10 (-32306749729602) false).map Grid.toRows)
private def box28249_4_gram13_left : Option (Grid 12) := box28249_4_gram13_leftRows.map Grid.ofRows
private theorem box28249_4_gram13_left_eq : splitChild? row28249Orientation.signs box28249_4_gram13_run0 0 0 0 10 (-32306749729602) false = box28249_4_gram13_left := by decide +kernel

private def box28249_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram13_run0 0 0 0 10 (-32306749729602) true).map Grid.toRows)
private def box28249_4_gram13_right : Option (Grid 12) := box28249_4_gram13_rightRows.map Grid.ofRows
private theorem box28249_4_gram13_right_eq : splitChild? row28249Orientation.signs box28249_4_gram13_run0 0 0 0 10 (-32306749729602) true = box28249_4_gram13_right := by decide +kernel

private def box28249_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram13_left.bind (run row28249Orientation.signs 5 0xa084a083a390a970a470))).map Grid.toRows)
private def box28249_4_gram14_run0 : Option (Grid 12) := box28249_4_gram14_run0Rows.map Grid.ofRows
private theorem box28249_4_gram14_run0_eq : (box28249_4_gram13_left.bind (run row28249Orientation.signs 5 0xa084a083a390a970a470)) = box28249_4_gram14_run0 := by decide +kernel

private theorem box28249_4_gram14_run : box28249_4_gram13_left.bind (run row28249Orientation.signs 5 0xa084a083a390a970a470) = box28249_4_gram14_run0 :=
  box28249_4_gram14_run0_eq

def box28249_4_gram14 : Tree 12 := .close 5 0xa084a083a390a970a470
private theorem box28249_4_gram14_checked : box28249_4_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box28249_4_gram14_run (by decide +kernel)

private def box28249_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram13_right.bind (run row28249Orientation.signs 32 0xa1b5b1a5ba95ba90a190b970951050a9a9b8b7a8b198ba81b051874187a0a190b9709840843081309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340))).map Grid.toRows)
private def box28249_4_gram15_run0 : Option (Grid 12) := box28249_4_gram15_run0Rows.map Grid.ofRows
private theorem box28249_4_gram15_run0_eq : (box28249_4_gram13_right.bind (run row28249Orientation.signs 32 0xa1b5b1a5ba95ba90a190b970951050a9a9b8b7a8b198ba81b051874187a0a190b9709840843081309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340)) = box28249_4_gram15_run0 := by decide +kernel

private def box28249_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram15_run0.bind (run row28249Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box28249_4_gram15_run32 : Option (Grid 12) := box28249_4_gram15_run32Rows.map Grid.ofRows
private theorem box28249_4_gram15_run32_eq : (box28249_4_gram15_run0.bind (run row28249Orientation.signs 1 0xa1b5)) = box28249_4_gram15_run32 := by decide +kernel

private theorem box28249_4_gram15_run : box28249_4_gram13_right.bind (run row28249Orientation.signs 33 0xa1b5b1a5ba95ba90a190b970951050a9a9b8b7a8b198ba81b051874187a0a190b9709840843081309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340) = box28249_4_gram15_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0xa1b5b1a5ba95ba90a190b970951050a9a9b8b7a8b198ba81b051874187a0a190b9709840843081309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340 box28249_4_gram15_run0_eq (box28249_4_gram15_run32_eq)

def box28249_4_gram15 : Tree 12 := .close 33 0xa1b5b1a5ba95ba90a190b970951050a9a9b8b7a8b198ba81b051874187a0a190b9709840843081309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340
private theorem box28249_4_gram15_checked : box28249_4_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box28249_4_gram15_run (by decide +kernel)

def box28249_4_gram13 : Tree 12 := .split 9 0xb0515091b78195738741a4907190a9709740 0 10 (-32306749729602) box28249_4_gram14 box28249_4_gram15
private theorem box28249_4_gram13_checked : box28249_4_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box28249_4_gram13_run box28249_4_gram13_left_eq box28249_4_gram13_right_eq box28249_4_gram14_checked box28249_4_gram15_checked

private def box28249_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram12_right.bind (run row28249Orientation.signs 5 0x70323270714070323270))).map Grid.toRows)
private def box28249_4_gram16_run0 : Option (Grid 12) := box28249_4_gram16_run0Rows.map Grid.ofRows
private theorem box28249_4_gram16_run0_eq : (box28249_4_gram12_right.bind (run row28249Orientation.signs 5 0x70323270714070323270)) = box28249_4_gram16_run0 := by decide +kernel

private theorem box28249_4_gram16_run : box28249_4_gram12_right.bind (run row28249Orientation.signs 5 0x70323270714070323270) = box28249_4_gram16_run0 :=
  box28249_4_gram16_run0_eq

private def box28249_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram16_run0 0 0 0 10 (-32306749729602) false).map Grid.toRows)
private def box28249_4_gram16_left : Option (Grid 12) := box28249_4_gram16_leftRows.map Grid.ofRows
private theorem box28249_4_gram16_left_eq : splitChild? row28249Orientation.signs box28249_4_gram16_run0 0 0 0 10 (-32306749729602) false = box28249_4_gram16_left := by decide +kernel

private def box28249_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram16_run0 0 0 0 10 (-32306749729602) true).map Grid.toRows)
private def box28249_4_gram16_right : Option (Grid 12) := box28249_4_gram16_rightRows.map Grid.ofRows
private theorem box28249_4_gram16_right_eq : splitChild? row28249Orientation.signs box28249_4_gram16_run0 0 0 0 10 (-32306749729602) true = box28249_4_gram16_right := by decide +kernel

private def box28249_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram16_left.bind (run row28249Orientation.signs 2 0xb0a8a430))).map Grid.toRows)
private def box28249_4_gram17_run0 : Option (Grid 12) := box28249_4_gram17_run0Rows.map Grid.ofRows
private theorem box28249_4_gram17_run0_eq : (box28249_4_gram16_left.bind (run row28249Orientation.signs 2 0xb0a8a430)) = box28249_4_gram17_run0 := by decide +kernel

private theorem box28249_4_gram17_run : box28249_4_gram16_left.bind (run row28249Orientation.signs 2 0xb0a8a430) = box28249_4_gram17_run0 :=
  box28249_4_gram17_run0_eq

private def box28249_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram17_run0 0 0 0 7 (107413761685303) false).map Grid.toRows)
private def box28249_4_gram17_left : Option (Grid 12) := box28249_4_gram17_leftRows.map Grid.ofRows
private theorem box28249_4_gram17_left_eq : splitChild? row28249Orientation.signs box28249_4_gram17_run0 0 0 0 7 (107413761685303) false = box28249_4_gram17_left := by decide +kernel

private def box28249_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_4_gram17_run0 0 0 0 7 (107413761685303) true).map Grid.toRows)
private def box28249_4_gram17_right : Option (Grid 12) := box28249_4_gram17_rightRows.map Grid.ofRows
private theorem box28249_4_gram17_right_eq : splitChild? row28249Orientation.signs box28249_4_gram17_run0 0 0 0 7 (107413761685303) true = box28249_4_gram17_right := by decide +kernel

private def box28249_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram17_left.bind (run row28249Orientation.signs 12 0xa08480a3a083a470a37073a880a78793a390a97097407340))).map Grid.toRows)
private def box28249_4_gram18_run0 : Option (Grid 12) := box28249_4_gram18_run0Rows.map Grid.ofRows
private theorem box28249_4_gram18_run0_eq : (box28249_4_gram17_left.bind (run row28249Orientation.signs 12 0xa08480a3a083a470a37073a880a78793a390a97097407340)) = box28249_4_gram18_run0 := by decide +kernel

private theorem box28249_4_gram18_run : box28249_4_gram17_left.bind (run row28249Orientation.signs 12 0xa08480a3a083a470a37073a880a78793a390a97097407340) = box28249_4_gram18_run0 :=
  box28249_4_gram18_run0_eq

def box28249_4_gram18 : Tree 12 := .close 12 0xa08480a3a083a470a37073a880a78793a390a97097407340
private theorem box28249_4_gram18_checked : box28249_4_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box28249_4_gram18_run (by decide +kernel)

private def box28249_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram17_right.bind (run row28249Orientation.signs 32 0x972092b6b983b3a2a2703270a3b8b296b983b3a2ba327032a370a27032709210b2967394b971b7967632b9719740714021309210b7a86397b1a5719487a387932173b76276327032ba90a190a970a370327071402130b2967394b0626397609776929270974097437032ba816390a190a970327097407340703232707320))).map Grid.toRows)
private def box28249_4_gram19_run0 : Option (Grid 12) := box28249_4_gram19_run0Rows.map Grid.ofRows
private theorem box28249_4_gram19_run0_eq : (box28249_4_gram17_right.bind (run row28249Orientation.signs 32 0x972092b6b983b3a2a2703270a3b8b296b983b3a2ba327032a370a27032709210b2967394b971b7967632b9719740714021309210b7a86397b1a5719487a387932173b76276327032ba90a190a970a370327071402130b2967394b0626397609776929270974097437032ba816390a190a970327097407340703232707320)) = box28249_4_gram19_run0 := by decide +kernel

private def box28249_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram19_run0.bind (run row28249Orientation.signs 31 0x972092b6b983b3a2a2703270a3b8b296b983b3a2ba327032a370a27032709210b2967394b971b7967632b9719740714021309210b7a86397b1a5719487a3))).map Grid.toRows)
private def box28249_4_gram19_run32 : Option (Grid 12) := box28249_4_gram19_run32Rows.map Grid.ofRows
private theorem box28249_4_gram19_run32_eq : (box28249_4_gram19_run0.bind (run row28249Orientation.signs 31 0x972092b6b983b3a2a2703270a3b8b296b983b3a2ba327032a370a27032709210b2967394b971b7967632b9719740714021309210b7a86397b1a5719487a3)) = box28249_4_gram19_run32 := by decide +kernel

private theorem box28249_4_gram19_run : box28249_4_gram17_right.bind (run row28249Orientation.signs 63 0x972092b6b983b3a2a2703270a3b8b296b983b3a2ba327032a370a27032709210b2967394b971b7967632b9719740714021309210b7a86397b1a5719487a387932173b76276327032ba90a190a970a370327071402130b2967394b0626397609776929270974097437032ba816390a190a970327097407340703232707320) = box28249_4_gram19_run32 :=
  run_from_eq row28249Orientation.signs 32 31 0x972092b6b983b3a2a2703270a3b8b296b983b3a2ba327032a370a27032709210b2967394b971b7967632b9719740714021309210b7a86397b1a5719487a387932173b76276327032ba90a190a970a370327071402130b2967394b0626397609776929270974097437032ba816390a190a970327097407340703232707320 box28249_4_gram19_run0_eq (box28249_4_gram19_run32_eq)

def box28249_4_gram19 : Tree 12 := .close 63 0x972092b6b983b3a2a2703270a3b8b296b983b3a2ba327032a370a27032709210b2967394b971b7967632b9719740714021309210b7a86397b1a5719487a387932173b76276327032ba90a190a970a370327071402130b2967394b0626397609776929270974097437032ba816390a190a970327097407340703232707320
private theorem box28249_4_gram19_checked : box28249_4_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box28249_4_gram19_run (by decide +kernel)

def box28249_4_gram17 : Tree 12 := .split 2 0xb0a8a430 0 7 (107413761685303) box28249_4_gram18 box28249_4_gram19
private theorem box28249_4_gram17_checked : box28249_4_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box28249_4_gram17_run box28249_4_gram17_left_eq box28249_4_gram17_right_eq box28249_4_gram18_checked box28249_4_gram19_checked

private def box28249_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram16_right.bind (run row28249Orientation.signs 32 0x84b0b4a0ba90b490a490b910b410a9b8b0a8b1a5b091b971b451ba90b0a8b1a5b781b081b971ba90b7a8b0a8b1a5b781b08187a0ba908130b0a8b1a5719487a380a354a1ba81a190a94098409740a34080a397a0a470a940a430a130))).map Grid.toRows)
private def box28249_4_gram20_run0 : Option (Grid 12) := box28249_4_gram20_run0Rows.map Grid.ofRows
private theorem box28249_4_gram20_run0_eq : (box28249_4_gram16_right.bind (run row28249Orientation.signs 32 0x84b0b4a0ba90b490a490b910b410a9b8b0a8b1a5b091b971b451ba90b0a8b1a5b781b081b971ba90b7a8b0a8b1a5b781b08187a0ba908130b0a8b1a5719487a380a354a1ba81a190a94098409740a34080a397a0a470a940a430a130)) = box28249_4_gram20_run0 := by decide +kernel

private def box28249_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_4_gram20_run0.bind (run row28249Orientation.signs 14 0x84b0b4a0ba90b490a490b910b410a9b8b0a8b1a5b091b971b451ba90))).map Grid.toRows)
private def box28249_4_gram20_run32 : Option (Grid 12) := box28249_4_gram20_run32Rows.map Grid.ofRows
private theorem box28249_4_gram20_run32_eq : (box28249_4_gram20_run0.bind (run row28249Orientation.signs 14 0x84b0b4a0ba90b490a490b910b410a9b8b0a8b1a5b091b971b451ba90)) = box28249_4_gram20_run32 := by decide +kernel

private theorem box28249_4_gram20_run : box28249_4_gram16_right.bind (run row28249Orientation.signs 46 0x84b0b4a0ba90b490a490b910b410a9b8b0a8b1a5b091b971b451ba90b0a8b1a5b781b081b971ba90b7a8b0a8b1a5b781b08187a0ba908130b0a8b1a5719487a380a354a1ba81a190a94098409740a34080a397a0a470a940a430a130) = box28249_4_gram20_run32 :=
  run_from_eq row28249Orientation.signs 32 14 0x84b0b4a0ba90b490a490b910b410a9b8b0a8b1a5b091b971b451ba90b0a8b1a5b781b081b971ba90b7a8b0a8b1a5b781b08187a0ba908130b0a8b1a5719487a380a354a1ba81a190a94098409740a34080a397a0a470a940a430a130 box28249_4_gram20_run0_eq (box28249_4_gram20_run32_eq)

def box28249_4_gram20 : Tree 12 := .close 46 0x84b0b4a0ba90b490a490b910b410a9b8b0a8b1a5b091b971b451ba90b0a8b1a5b781b081b971ba90b7a8b0a8b1a5b781b08187a0ba908130b0a8b1a5719487a380a354a1ba81a190a94098409740a34080a397a0a470a940a430a130
private theorem box28249_4_gram20_checked : box28249_4_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box28249_4_gram20_run (by decide +kernel)

def box28249_4_gram16 : Tree 12 := .split 5 0x70323270714070323270 0 10 (-32306749729602) box28249_4_gram17 box28249_4_gram20
private theorem box28249_4_gram16_checked : box28249_4_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box28249_4_gram16_run box28249_4_gram16_left_eq box28249_4_gram16_right_eq box28249_4_gram17_checked box28249_4_gram20_checked

def box28249_4_gram12 : Tree 12 := .split 1 0xa930 0 7 (78329575373334) box28249_4_gram13 box28249_4_gram16
private theorem box28249_4_gram12_checked : box28249_4_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_4_gram12_run box28249_4_gram12_left_eq box28249_4_gram12_right_eq box28249_4_gram13_checked box28249_4_gram16_checked

def box28249_4_gram0 : Tree 12 := .split 4 0xa083904395318230 0 10 (-85166286464492) box28249_4_gram1 box28249_4_gram12
private theorem box28249_4_gram0_checked : box28249_4_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_4_start = true :=
  Tree.checkToFrom_split_eq box28249_4_gram0_run box28249_4_gram0_left_eq box28249_4_gram0_right_eq box28249_4_gram1_checked box28249_4_gram12_checked

def box28249_4 : CoherenceTree 12 := .box box28249_4_gram0

theorem box28249_4_checked : box28249_4.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box28249_4_gram0)
    box28249_4_start_eq box28249_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
