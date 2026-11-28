module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box28249_5_start : Option (Grid 12) := box28249_5_startRows.map Grid.ofRows
private theorem box28249_5_start_eq : (some (angleStart row28249Pattern row28249Cuts (205635062673177, 206004498580110))) = box28249_5_start := by decide +kernel

private def box28249_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230))).map Grid.toRows)
private def box28249_5_gram0_run0 : Option (Grid 12) := box28249_5_gram0_run0Rows.map Grid.ofRows
private theorem box28249_5_gram0_run0_eq : (box28249_5_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230)) = box28249_5_gram0_run0 := by decide +kernel

private theorem box28249_5_gram0_run : box28249_5_start.bind (run row28249Orientation.signs 5 0xa083a273904395318230) = box28249_5_gram0_run0 :=
  box28249_5_gram0_run0_eq

private def box28249_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram0_run0 0 0 0 10 (-84699885323463) false).map Grid.toRows)
private def box28249_5_gram0_left : Option (Grid 12) := box28249_5_gram0_leftRows.map Grid.ofRows
private theorem box28249_5_gram0_left_eq : splitChild? row28249Orientation.signs box28249_5_gram0_run0 0 0 0 10 (-84699885323463) false = box28249_5_gram0_left := by decide +kernel

private def box28249_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram0_run0 0 0 0 10 (-84699885323463) true).map Grid.toRows)
private def box28249_5_gram0_right : Option (Grid 12) := box28249_5_gram0_rightRows.map Grid.ofRows
private theorem box28249_5_gram0_right_eq : splitChild? row28249Orientation.signs box28249_5_gram0_run0 0 0 0 10 (-84699885323463) true = box28249_5_gram0_right := by decide +kernel

private def box28249_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981))).map Grid.toRows)
private def box28249_5_gram1_run0 : Option (Grid 12) := box28249_5_gram1_run0Rows.map Grid.ofRows
private theorem box28249_5_gram1_run0_eq : (box28249_5_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981)) = box28249_5_gram1_run0 := by decide +kernel

private theorem box28249_5_gram1_run : box28249_5_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981) = box28249_5_gram1_run0 :=
  box28249_5_gram1_run0_eq

private def box28249_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram1_run0 0 0 0 7 (78765876866771) false).map Grid.toRows)
private def box28249_5_gram1_left : Option (Grid 12) := box28249_5_gram1_leftRows.map Grid.ofRows
private theorem box28249_5_gram1_left_eq : splitChild? row28249Orientation.signs box28249_5_gram1_run0 0 0 0 7 (78765876866771) false = box28249_5_gram1_left := by decide +kernel

private def box28249_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram1_run0 0 0 0 7 (78765876866771) true).map Grid.toRows)
private def box28249_5_gram1_right : Option (Grid 12) := box28249_5_gram1_rightRows.map Grid.ofRows
private theorem box28249_5_gram1_right_eq : splitChild? row28249Orientation.signs box28249_5_gram1_run0 0 0 0 7 (78765876866771) true = box28249_5_gram1_right := by decide +kernel

private def box28249_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram1_left.bind (run row28249Orientation.signs 14 0x70a88793a091a971a931a190a370974073407140713070a887939740))).map Grid.toRows)
private def box28249_5_gram2_run0 : Option (Grid 12) := box28249_5_gram2_run0Rows.map Grid.ofRows
private theorem box28249_5_gram2_run0_eq : (box28249_5_gram1_left.bind (run row28249Orientation.signs 14 0x70a88793a091a971a931a190a370974073407140713070a887939740)) = box28249_5_gram2_run0 := by decide +kernel

private theorem box28249_5_gram2_run : box28249_5_gram1_left.bind (run row28249Orientation.signs 14 0x70a88793a091a971a931a190a370974073407140713070a887939740) = box28249_5_gram2_run0 :=
  box28249_5_gram2_run0_eq

def box28249_5_gram2 : Tree 12 := .close 14 0x70a88793a091a971a931a190a370974073407140713070a887939740
private theorem box28249_5_gram2_checked : box28249_5_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_5_gram2_run (by decide +kernel)

private def box28249_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram1_right.bind (run row28249Orientation.signs 5 0x70323270703232707032))).map Grid.toRows)
private def box28249_5_gram3_run0 : Option (Grid 12) := box28249_5_gram3_run0Rows.map Grid.ofRows
private theorem box28249_5_gram3_run0_eq : (box28249_5_gram1_right.bind (run row28249Orientation.signs 5 0x70323270703232707032)) = box28249_5_gram3_run0 := by decide +kernel

private theorem box28249_5_gram3_run : box28249_5_gram1_right.bind (run row28249Orientation.signs 5 0x70323270703232707032) = box28249_5_gram3_run0 :=
  box28249_5_gram3_run0_eq

private def box28249_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram3_run0 0 0 0 10 (-136445483180345) false).map Grid.toRows)
private def box28249_5_gram3_left : Option (Grid 12) := box28249_5_gram3_leftRows.map Grid.ofRows
private theorem box28249_5_gram3_left_eq : splitChild? row28249Orientation.signs box28249_5_gram3_run0 0 0 0 10 (-136445483180345) false = box28249_5_gram3_left := by decide +kernel

private def box28249_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram3_run0 0 0 0 10 (-136445483180345) true).map Grid.toRows)
private def box28249_5_gram3_right : Option (Grid 12) := box28249_5_gram3_rightRows.map Grid.ofRows
private theorem box28249_5_gram3_right_eq : splitChild? row28249Orientation.signs box28249_5_gram3_run0 0 0 0 10 (-136445483180345) true = box28249_5_gram3_right := by decide +kernel

private def box28249_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram3_left.bind (run row28249Orientation.signs 6 0xa190a981a190a940a981a190))).map Grid.toRows)
private def box28249_5_gram4_run0 : Option (Grid 12) := box28249_5_gram4_run0Rows.map Grid.ofRows
private theorem box28249_5_gram4_run0_eq : (box28249_5_gram3_left.bind (run row28249Orientation.signs 6 0xa190a981a190a940a981a190)) = box28249_5_gram4_run0 := by decide +kernel

private theorem box28249_5_gram4_run : box28249_5_gram3_left.bind (run row28249Orientation.signs 6 0xa190a981a190a940a981a190) = box28249_5_gram4_run0 :=
  box28249_5_gram4_run0_eq

private def box28249_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram4_run0 0 0 0 7 (107582478968937) false).map Grid.toRows)
private def box28249_5_gram4_left : Option (Grid 12) := box28249_5_gram4_leftRows.map Grid.ofRows
private theorem box28249_5_gram4_left_eq : splitChild? row28249Orientation.signs box28249_5_gram4_run0 0 0 0 7 (107582478968937) false = box28249_5_gram4_left := by decide +kernel

private def box28249_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram4_run0 0 0 0 7 (107582478968937) true).map Grid.toRows)
private def box28249_5_gram4_right : Option (Grid 12) := box28249_5_gram4_rightRows.map Grid.ofRows
private theorem box28249_5_gram4_right_eq : splitChild? row28249Orientation.signs box28249_5_gram4_run0 0 0 0 7 (107582478968937) true = box28249_5_gram4_right := by decide +kernel

private def box28249_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130))).map Grid.toRows)
private def box28249_5_gram5_run0 : Option (Grid 12) := box28249_5_gram5_run0Rows.map Grid.ofRows
private theorem box28249_5_gram5_run0_eq : (box28249_5_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130)) = box28249_5_gram5_run0 := by decide +kernel

private theorem box28249_5_gram5_run : box28249_5_gram4_left.bind (run row28249Orientation.signs 7 0xa981a971a190a970974071407130) = box28249_5_gram5_run0 :=
  box28249_5_gram5_run0_eq

def box28249_5_gram5 : Tree 12 := .close 7 0xa981a971a190a970974071407130
private theorem box28249_5_gram5_checked : box28249_5_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_5_gram5_run (by decide +kernel)

private def box28249_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram4_right.bind (run row28249Orientation.signs 32 0x40212140213042103210428787a1a190a970214081302130421032104287218771848273817380739743703287a14231a190a97032707340213071849743703287a1a091a97187a03270974071407320))).map Grid.toRows)
private def box28249_5_gram6_run0 : Option (Grid 12) := box28249_5_gram6_run0Rows.map Grid.ofRows
private theorem box28249_5_gram6_run0_eq : (box28249_5_gram4_right.bind (run row28249Orientation.signs 32 0x40212140213042103210428787a1a190a970214081302130421032104287218771848273817380739743703287a14231a190a97032707340213071849743703287a1a091a97187a03270974071407320)) = box28249_5_gram6_run0 := by decide +kernel

private def box28249_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram6_run0.bind (run row28249Orientation.signs 8 0x40212140213042103210428787a1a190))).map Grid.toRows)
private def box28249_5_gram6_run32 : Option (Grid 12) := box28249_5_gram6_run32Rows.map Grid.ofRows
private theorem box28249_5_gram6_run32_eq : (box28249_5_gram6_run0.bind (run row28249Orientation.signs 8 0x40212140213042103210428787a1a190)) = box28249_5_gram6_run32 := by decide +kernel

private theorem box28249_5_gram6_run : box28249_5_gram4_right.bind (run row28249Orientation.signs 40 0x40212140213042103210428787a1a190a970214081302130421032104287218771848273817380739743703287a14231a190a97032707340213071849743703287a1a091a97187a03270974071407320) = box28249_5_gram6_run32 :=
  run_from_eq row28249Orientation.signs 32 8 0x40212140213042103210428787a1a190a970214081302130421032104287218771848273817380739743703287a14231a190a97032707340213071849743703287a1a091a97187a03270974071407320 box28249_5_gram6_run0_eq (box28249_5_gram6_run32_eq)

def box28249_5_gram6 : Tree 12 := .close 40 0x40212140213042103210428787a1a190a970214081302130421032104287218771848273817380739743703287a14231a190a97032707340213071849743703287a1a091a97187a03270974071407320
private theorem box28249_5_gram6_checked : box28249_5_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_5_gram6_run (by decide +kernel)

def box28249_5_gram4 : Tree 12 := .split 6 0xa190a981a190a940a981a190 0 7 (107582478968937) box28249_5_gram5 box28249_5_gram6
private theorem box28249_5_gram4_checked : box28249_5_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_5_gram4_run box28249_5_gram4_left_eq box28249_5_gram4_right_eq box28249_5_gram5_checked box28249_5_gram6_checked

private theorem box28249_5_gram7_run : box28249_5_gram3_right.bind (run row28249Orientation.signs 0 0x0) = box28249_5_gram3_right :=
  run_from_zero row28249Orientation.signs 0 box28249_5_gram3_right

private def box28249_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram3_right 0 0 0 7 (107582478968937) false).map Grid.toRows)
private def box28249_5_gram7_left : Option (Grid 12) := box28249_5_gram7_leftRows.map Grid.ofRows
private theorem box28249_5_gram7_left_eq : splitChild? row28249Orientation.signs box28249_5_gram3_right 0 0 0 7 (107582478968937) false = box28249_5_gram7_left := by decide +kernel

private def box28249_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram3_right 0 0 0 7 (107582478968937) true).map Grid.toRows)
private def box28249_5_gram7_right : Option (Grid 12) := box28249_5_gram7_rightRows.map Grid.ofRows
private theorem box28249_5_gram7_right_eq : splitChild? row28249Orientation.signs box28249_5_gram3_right 0 0 0 7 (107582478968937) true = box28249_5_gram7_right := by decide +kernel

private def box28249_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram7_left.bind (run row28249Orientation.signs 9 0x30a880a78793a083a390a970a37097407340))).map Grid.toRows)
private def box28249_5_gram8_run0 : Option (Grid 12) := box28249_5_gram8_run0Rows.map Grid.ofRows
private theorem box28249_5_gram8_run0_eq : (box28249_5_gram7_left.bind (run row28249Orientation.signs 9 0x30a880a78793a083a390a970a37097407340)) = box28249_5_gram8_run0 := by decide +kernel

private theorem box28249_5_gram8_run : box28249_5_gram7_left.bind (run row28249Orientation.signs 9 0x30a880a78793a083a390a970a37097407340) = box28249_5_gram8_run0 :=
  box28249_5_gram8_run0_eq

def box28249_5_gram8 : Tree 12 := .close 9 0x30a880a78793a083a390a970a37097407340
private theorem box28249_5_gram8_checked : box28249_5_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_5_gram8_run (by decide +kernel)

private def box28249_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram7_right.bind (run row28249Orientation.signs 32 0x639760977194a27376327032a490a390a970a27032706397739476927632703292703270974092102173974370323270734071402130703263903270703232707320))).map Grid.toRows)
private def box28249_5_gram9_run0 : Option (Grid 12) := box28249_5_gram9_run0Rows.map Grid.ofRows
private theorem box28249_5_gram9_run0_eq : (box28249_5_gram7_right.bind (run row28249Orientation.signs 32 0x639760977194a27376327032a490a390a970a27032706397739476927632703292703270974092102173974370323270734071402130703263903270703232707320)) = box28249_5_gram9_run0 := by decide +kernel

private def box28249_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram9_run0.bind (run row28249Orientation.signs 1 0x6397))).map Grid.toRows)
private def box28249_5_gram9_run32 : Option (Grid 12) := box28249_5_gram9_run32Rows.map Grid.ofRows
private theorem box28249_5_gram9_run32_eq : (box28249_5_gram9_run0.bind (run row28249Orientation.signs 1 0x6397)) = box28249_5_gram9_run32 := by decide +kernel

private theorem box28249_5_gram9_run : box28249_5_gram7_right.bind (run row28249Orientation.signs 33 0x639760977194a27376327032a490a390a970a27032706397739476927632703292703270974092102173974370323270734071402130703263903270703232707320) = box28249_5_gram9_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0x639760977194a27376327032a490a390a970a27032706397739476927632703292703270974092102173974370323270734071402130703263903270703232707320 box28249_5_gram9_run0_eq (box28249_5_gram9_run32_eq)

private def box28249_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram9_run32 0 0 0 10 (-110572684251904) false).map Grid.toRows)
private def box28249_5_gram9_left : Option (Grid 12) := box28249_5_gram9_leftRows.map Grid.ofRows
private theorem box28249_5_gram9_left_eq : splitChild? row28249Orientation.signs box28249_5_gram9_run32 0 0 0 10 (-110572684251904) false = box28249_5_gram9_left := by decide +kernel

private def box28249_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram9_run32 0 0 0 10 (-110572684251904) true).map Grid.toRows)
private def box28249_5_gram9_right : Option (Grid 12) := box28249_5_gram9_rightRows.map Grid.ofRows
private theorem box28249_5_gram9_right_eq : splitChild? row28249Orientation.signs box28249_5_gram9_run32 0 0 0 10 (-110572684251904) true = box28249_5_gram9_right := by decide +kernel

private def box28249_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram9_left.bind (run row28249Orientation.signs 24 0x8074849398738073703287a132a0a190718487938193a983a2839873a38287a182a187a082a0a390a190a970a2709740))).map Grid.toRows)
private def box28249_5_gram10_run0 : Option (Grid 12) := box28249_5_gram10_run0Rows.map Grid.ofRows
private theorem box28249_5_gram10_run0_eq : (box28249_5_gram9_left.bind (run row28249Orientation.signs 24 0x8074849398738073703287a132a0a190718487938193a983a2839873a38287a182a187a082a0a390a190a970a2709740)) = box28249_5_gram10_run0 := by decide +kernel

private theorem box28249_5_gram10_run : box28249_5_gram9_left.bind (run row28249Orientation.signs 24 0x8074849398738073703287a132a0a190718487938193a983a2839873a38287a182a187a082a0a390a190a970a2709740) = box28249_5_gram10_run0 :=
  box28249_5_gram10_run0_eq

def box28249_5_gram10 : Tree 12 := .close 24 0x8074849398738073703287a132a0a190718487938193a983a2839873a38287a182a187a082a0a390a190a970a2709740
private theorem box28249_5_gram10_checked : box28249_5_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box28249_5_gram10_run (by decide +kernel)

private def box28249_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram9_right.bind (run row28249Orientation.signs 32 0xa6b5a6736573ba637563a3827632537182a032a0a270a340714063a9b3a8a296a6b5739475a380a3a9836573a382a6327632703275a182a132a0ba90a190a970a470a2709740a340714021309210b0a86397739475a3a983a273827321738073a382b0627632703287a187a082a032a0a390a190a970a470a370a270974071402130a620))).map Grid.toRows)
private def box28249_5_gram11_run0 : Option (Grid 12) := box28249_5_gram11_run0Rows.map Grid.ofRows
private theorem box28249_5_gram11_run0_eq : (box28249_5_gram9_right.bind (run row28249Orientation.signs 32 0xa6b5a6736573ba637563a3827632537182a032a0a270a340714063a9b3a8a296a6b5739475a380a3a9836573a382a6327632703275a182a132a0ba90a190a970a470a2709740a340714021309210b0a86397739475a3a983a273827321738073a382b0627632703287a187a082a032a0a390a190a970a470a370a270974071402130a620)) = box28249_5_gram11_run0 := by decide +kernel

private def box28249_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram11_run0.bind (run row28249Orientation.signs 32 0xa6b5a6736573ba637563a3827632537182a032a0a270a340714063a9b3a8a296a6b5739475a380a3a9836573a382a6327632703275a182a132a0ba90a190a970a470a270))).map Grid.toRows)
private def box28249_5_gram11_run32 : Option (Grid 12) := box28249_5_gram11_run32Rows.map Grid.ofRows
private theorem box28249_5_gram11_run32_eq : (box28249_5_gram11_run0.bind (run row28249Orientation.signs 32 0xa6b5a6736573ba637563a3827632537182a032a0a270a340714063a9b3a8a296a6b5739475a380a3a9836573a382a6327632703275a182a132a0ba90a190a970a470a270)) = box28249_5_gram11_run32 := by decide +kernel

private def box28249_5_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram11_run32.bind (run row28249Orientation.signs 2 0xa6b5a673))).map Grid.toRows)
private def box28249_5_gram11_run64 : Option (Grid 12) := box28249_5_gram11_run64Rows.map Grid.ofRows
private theorem box28249_5_gram11_run64_eq : (box28249_5_gram11_run32.bind (run row28249Orientation.signs 2 0xa6b5a673)) = box28249_5_gram11_run64 := by decide +kernel

private theorem box28249_5_gram11_run : box28249_5_gram9_right.bind (run row28249Orientation.signs 66 0xa6b5a6736573ba637563a3827632537182a032a0a270a340714063a9b3a8a296a6b5739475a380a3a9836573a382a6327632703275a182a132a0ba90a190a970a470a2709740a340714021309210b0a86397739475a3a983a273827321738073a382b0627632703287a187a082a032a0a390a190a970a470a370a270974071402130a620) = box28249_5_gram11_run64 :=
  run_from_eq row28249Orientation.signs 32 34 0xa6b5a6736573ba637563a3827632537182a032a0a270a340714063a9b3a8a296a6b5739475a380a3a9836573a382a6327632703275a182a132a0ba90a190a970a470a2709740a340714021309210b0a86397739475a3a983a273827321738073a382b0627632703287a187a082a032a0a390a190a970a470a370a270974071402130a620 box28249_5_gram11_run0_eq (run_from_eq row28249Orientation.signs 32 2 0xa6b5a6736573ba637563a3827632537182a032a0a270a340714063a9b3a8a296a6b5739475a380a3a9836573a382a6327632703275a182a132a0ba90a190a970a470a270 box28249_5_gram11_run32_eq (box28249_5_gram11_run64_eq))

def box28249_5_gram11 : Tree 12 := .close 66 0xa6b5a6736573ba637563a3827632537182a032a0a270a340714063a9b3a8a296a6b5739475a380a3a9836573a382a6327632703275a182a132a0ba90a190a970a470a2709740a340714021309210b0a86397739475a3a983a273827321738073a382b0627632703287a187a082a032a0a390a190a970a470a370a270974071402130a620
private theorem box28249_5_gram11_checked : box28249_5_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box28249_5_gram11_run (by decide +kernel)

def box28249_5_gram9 : Tree 12 := .split 33 0x639760977194a27376327032a490a390a970a27032706397739476927632703292703270974092102173974370323270734071402130703263903270703232707320 0 10 (-110572684251904) box28249_5_gram10 box28249_5_gram11
private theorem box28249_5_gram9_checked : box28249_5_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box28249_5_gram9_run box28249_5_gram9_left_eq box28249_5_gram9_right_eq box28249_5_gram10_checked box28249_5_gram11_checked

def box28249_5_gram7 : Tree 12 := .split 0 0x0 0 7 (107582478968937) box28249_5_gram8 box28249_5_gram9
private theorem box28249_5_gram7_checked : box28249_5_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_5_gram7_run box28249_5_gram7_left_eq box28249_5_gram7_right_eq box28249_5_gram8_checked box28249_5_gram9_checked

def box28249_5_gram3 : Tree 12 := .split 5 0x70323270703232707032 0 10 (-136445483180345) box28249_5_gram4 box28249_5_gram7
private theorem box28249_5_gram3_checked : box28249_5_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_5_gram3_run box28249_5_gram3_left_eq box28249_5_gram3_right_eq box28249_5_gram4_checked box28249_5_gram7_checked

def box28249_5_gram1 : Tree 12 := .split 2 0xa091a981 0 7 (78765876866771) box28249_5_gram2 box28249_5_gram3
private theorem box28249_5_gram1_checked : box28249_5_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_5_gram1_run box28249_5_gram1_left_eq box28249_5_gram1_right_eq box28249_5_gram2_checked box28249_5_gram3_checked

private def box28249_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_5_gram12_run0 : Option (Grid 12) := box28249_5_gram12_run0Rows.map Grid.ofRows
private theorem box28249_5_gram12_run0_eq : (box28249_5_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_5_gram12_run0 := by decide +kernel

private theorem box28249_5_gram12_run : box28249_5_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_5_gram12_run0 :=
  box28249_5_gram12_run0_eq

private def box28249_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram12_run0 0 0 0 7 (78765876866771) false).map Grid.toRows)
private def box28249_5_gram12_left : Option (Grid 12) := box28249_5_gram12_leftRows.map Grid.ofRows
private theorem box28249_5_gram12_left_eq : splitChild? row28249Orientation.signs box28249_5_gram12_run0 0 0 0 7 (78765876866771) false = box28249_5_gram12_left := by decide +kernel

private def box28249_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram12_run0 0 0 0 7 (78765876866771) true).map Grid.toRows)
private def box28249_5_gram12_right : Option (Grid 12) := box28249_5_gram12_rightRows.map Grid.ofRows
private theorem box28249_5_gram12_right_eq : splitChild? row28249Orientation.signs box28249_5_gram12_run0 0 0 0 7 (78765876866771) true = box28249_5_gram12_right := by decide +kernel

private def box28249_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram12_left.bind (run row28249Orientation.signs 7 0xb051b7818741a4907190a9709740))).map Grid.toRows)
private def box28249_5_gram13_run0 : Option (Grid 12) := box28249_5_gram13_run0Rows.map Grid.ofRows
private theorem box28249_5_gram13_run0_eq : (box28249_5_gram12_left.bind (run row28249Orientation.signs 7 0xb051b7818741a4907190a9709740)) = box28249_5_gram13_run0 := by decide +kernel

private theorem box28249_5_gram13_run : box28249_5_gram12_left.bind (run row28249Orientation.signs 7 0xb051b7818741a4907190a9709740) = box28249_5_gram13_run0 :=
  box28249_5_gram13_run0_eq

private def box28249_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram13_run0 0 0 0 10 (-32331206923470) false).map Grid.toRows)
private def box28249_5_gram13_left : Option (Grid 12) := box28249_5_gram13_leftRows.map Grid.ofRows
private theorem box28249_5_gram13_left_eq : splitChild? row28249Orientation.signs box28249_5_gram13_run0 0 0 0 10 (-32331206923470) false = box28249_5_gram13_left := by decide +kernel

private def box28249_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram13_run0 0 0 0 10 (-32331206923470) true).map Grid.toRows)
private def box28249_5_gram13_right : Option (Grid 12) := box28249_5_gram13_rightRows.map Grid.ofRows
private theorem box28249_5_gram13_right_eq : splitChild? row28249Orientation.signs box28249_5_gram13_run0 0 0 0 10 (-32331206923470) true = box28249_5_gram13_right := by decide +kernel

private def box28249_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram13_left.bind (run row28249Orientation.signs 7 0xa08480a3a083a390a970a470a340))).map Grid.toRows)
private def box28249_5_gram14_run0 : Option (Grid 12) := box28249_5_gram14_run0Rows.map Grid.ofRows
private theorem box28249_5_gram14_run0_eq : (box28249_5_gram13_left.bind (run row28249Orientation.signs 7 0xa08480a3a083a390a970a470a340)) = box28249_5_gram14_run0 := by decide +kernel

private theorem box28249_5_gram14_run : box28249_5_gram13_left.bind (run row28249Orientation.signs 7 0xa08480a3a083a390a970a470a340) = box28249_5_gram14_run0 :=
  box28249_5_gram14_run0_eq

def box28249_5_gram14 : Tree 12 := .close 7 0xa08480a3a083a390a970a470a340
private theorem box28249_5_gram14_checked : box28249_5_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box28249_5_gram14_run (by decide +kernel)

private def box28249_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram13_right.bind (run row28249Orientation.signs 27 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051a190b970984084309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340))).map Grid.toRows)
private def box28249_5_gram15_run0 : Option (Grid 12) := box28249_5_gram15_run0Rows.map Grid.ofRows
private theorem box28249_5_gram15_run0_eq : (box28249_5_gram13_right.bind (run row28249Orientation.signs 27 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051a190b970984084309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340)) = box28249_5_gram15_run0 := by decide +kernel

private theorem box28249_5_gram15_run : box28249_5_gram13_right.bind (run row28249Orientation.signs 27 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051a190b970984084309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340) = box28249_5_gram15_run0 :=
  box28249_5_gram15_run0_eq

def box28249_5_gram15 : Tree 12 := .close 27 0xa9b5b9a5ba90b970951050a9a9b8b7a8ba81b051a190b970984084309510b7a8b0a850a487a380a3a98354a1ba81a190a470a940a340
private theorem box28249_5_gram15_checked : box28249_5_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box28249_5_gram15_run (by decide +kernel)

def box28249_5_gram13 : Tree 12 := .split 7 0xb051b7818741a4907190a9709740 0 10 (-32331206923470) box28249_5_gram14 box28249_5_gram15
private theorem box28249_5_gram13_checked : box28249_5_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box28249_5_gram13_run box28249_5_gram13_left_eq box28249_5_gram13_right_eq box28249_5_gram14_checked box28249_5_gram15_checked

private def box28249_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram12_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_5_gram16_run0 : Option (Grid 12) := box28249_5_gram16_run0Rows.map Grid.ofRows
private theorem box28249_5_gram16_run0_eq : (box28249_5_gram12_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_5_gram16_run0 := by decide +kernel

private theorem box28249_5_gram16_run : box28249_5_gram12_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_5_gram16_run0 :=
  box28249_5_gram16_run0_eq

private def box28249_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram16_run0 0 0 0 10 (-32331206923470) false).map Grid.toRows)
private def box28249_5_gram16_left : Option (Grid 12) := box28249_5_gram16_leftRows.map Grid.ofRows
private theorem box28249_5_gram16_left_eq : splitChild? row28249Orientation.signs box28249_5_gram16_run0 0 0 0 10 (-32331206923470) false = box28249_5_gram16_left := by decide +kernel

private def box28249_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram16_run0 0 0 0 10 (-32331206923470) true).map Grid.toRows)
private def box28249_5_gram16_right : Option (Grid 12) := box28249_5_gram16_rightRows.map Grid.ofRows
private theorem box28249_5_gram16_right_eq : splitChild? row28249Orientation.signs box28249_5_gram16_run0 0 0 0 10 (-32331206923470) true = box28249_5_gram16_right := by decide +kernel

private def box28249_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram16_left.bind (run row28249Orientation.signs 2 0xb0a8a430))).map Grid.toRows)
private def box28249_5_gram17_run0 : Option (Grid 12) := box28249_5_gram17_run0Rows.map Grid.ofRows
private theorem box28249_5_gram17_run0_eq : (box28249_5_gram16_left.bind (run row28249Orientation.signs 2 0xb0a8a430)) = box28249_5_gram17_run0 := by decide +kernel

private theorem box28249_5_gram17_run : box28249_5_gram16_left.bind (run row28249Orientation.signs 2 0xb0a8a430) = box28249_5_gram17_run0 :=
  box28249_5_gram17_run0_eq

private def box28249_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram17_run0 0 0 0 7 (107582478968937) false).map Grid.toRows)
private def box28249_5_gram17_left : Option (Grid 12) := box28249_5_gram17_leftRows.map Grid.ofRows
private theorem box28249_5_gram17_left_eq : splitChild? row28249Orientation.signs box28249_5_gram17_run0 0 0 0 7 (107582478968937) false = box28249_5_gram17_left := by decide +kernel

private def box28249_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_5_gram17_run0 0 0 0 7 (107582478968937) true).map Grid.toRows)
private def box28249_5_gram17_right : Option (Grid 12) := box28249_5_gram17_rightRows.map Grid.ofRows
private theorem box28249_5_gram17_right_eq : splitChild? row28249Orientation.signs box28249_5_gram17_run0 0 0 0 7 (107582478968937) true = box28249_5_gram17_right := by decide +kernel

private def box28249_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram17_left.bind (run row28249Orientation.signs 10 0x73a88793a34073a88793a390a970a47097407340))).map Grid.toRows)
private def box28249_5_gram18_run0 : Option (Grid 12) := box28249_5_gram18_run0Rows.map Grid.ofRows
private theorem box28249_5_gram18_run0_eq : (box28249_5_gram17_left.bind (run row28249Orientation.signs 10 0x73a88793a34073a88793a390a970a47097407340)) = box28249_5_gram18_run0 := by decide +kernel

private theorem box28249_5_gram18_run : box28249_5_gram17_left.bind (run row28249Orientation.signs 10 0x73a88793a34073a88793a390a970a47097407340) = box28249_5_gram18_run0 :=
  box28249_5_gram18_run0_eq

def box28249_5_gram18 : Tree 12 := .close 10 0x73a88793a34073a88793a390a970a47097407340
private theorem box28249_5_gram18_checked : box28249_5_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box28249_5_gram18_run (by decide +kernel)

private def box28249_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram17_right.bind (run row28249Orientation.signs 32 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b79676327032b9713270974071402130b7a86397b1a57394719487a387932173b76276327032ba90a190a970a370327097407140a6206397b2967394b06276327032ba819270327097406397609773947692763270326390a190a97092703270974073409210217397437032a2703270734071402130703232707340703232707320))).map Grid.toRows)
private def box28249_5_gram19_run0 : Option (Grid 12) := box28249_5_gram19_run0Rows.map Grid.ofRows
private theorem box28249_5_gram19_run0_eq : (box28249_5_gram17_right.bind (run row28249Orientation.signs 32 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b79676327032b9713270974071402130b7a86397b1a57394719487a387932173b76276327032ba90a190a970a370327097407140a6206397b2967394b06276327032ba819270327097406397609773947692763270326390a190a97092703270974073409210217397437032a2703270734071402130703232707340703232707320)) = box28249_5_gram19_run0 := by decide +kernel

private def box28249_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram19_run0.bind (run row28249Orientation.signs 32 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b79676327032b9713270974071402130b7a86397b1a57394719487a387932173b76276327032ba90a190a970a370327097407140a6206397b2967394b06276327032))).map Grid.toRows)
private def box28249_5_gram19_run32 : Option (Grid 12) := box28249_5_gram19_run32Rows.map Grid.ofRows
private theorem box28249_5_gram19_run32_eq : (box28249_5_gram19_run0.bind (run row28249Orientation.signs 32 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b79676327032b9713270974071402130b7a86397b1a57394719487a387932173b76276327032ba90a190a970a370327097407140a6206397b2967394b06276327032)) = box28249_5_gram19_run32 := by decide +kernel

private def box28249_5_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram19_run32.bind (run row28249Orientation.signs 32 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b796))).map Grid.toRows)
private def box28249_5_gram19_run64 : Option (Grid 12) := box28249_5_gram19_run64Rows.map Grid.ofRows
private theorem box28249_5_gram19_run64_eq : (box28249_5_gram19_run32.bind (run row28249Orientation.signs 32 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b796)) = box28249_5_gram19_run64 := by decide +kernel

private def box28249_5_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram19_run64.bind (run row28249Orientation.signs 5 0xa376a6b56375739475a3))).map Grid.toRows)
private def box28249_5_gram19_run96 : Option (Grid 12) := box28249_5_gram19_run96Rows.map Grid.ofRows
private theorem box28249_5_gram19_run96_eq : (box28249_5_gram19_run64.bind (run row28249Orientation.signs 5 0xa376a6b56375739475a3)) = box28249_5_gram19_run96 := by decide +kernel

private theorem box28249_5_gram19_run : box28249_5_gram17_right.bind (run row28249Orientation.signs 101 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b79676327032b9713270974071402130b7a86397b1a57394719487a387932173b76276327032ba90a190a970a370327097407140a6206397b2967394b06276327032ba819270327097406397609773947692763270326390a190a97092703270974073409210217397437032a2703270734071402130703232707340703232707320) = box28249_5_gram19_run96 :=
  run_from_eq row28249Orientation.signs 32 69 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b79676327032b9713270974071402130b7a86397b1a57394719487a387932173b76276327032ba90a190a970a370327097407140a6206397b2967394b06276327032ba819270327097406397609773947692763270326390a190a97092703270974073409210217397437032a2703270734071402130703232707340703232707320 box28249_5_gram19_run0_eq (run_from_eq row28249Orientation.signs 32 37 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b79676327032b9713270974071402130b7a86397b1a57394719487a387932173b76276327032ba90a190a970a370327097407140a6206397b2967394b06276327032 box28249_5_gram19_run32_eq (run_from_eq row28249Orientation.signs 32 5 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b796 box28249_5_gram19_run64_eq (box28249_5_gram19_run96_eq)))

def box28249_5_gram19 : Tree 12 := .close 101 0xa376a6b56375739475a3a6736573769275a17390a1907190a9709270a1309720a3b8b3a8639792b6b983b3a2ba32b296b983b3a29210b296b971a270927032709740714021309210b79676327032b9713270974071402130b7a86397b1a57394719487a387932173b76276327032ba90a190a970a370327097407140a6206397b2967394b06276327032ba819270327097406397609773947692763270326390a190a97092703270974073409210217397437032a2703270734071402130703232707340703232707320
private theorem box28249_5_gram19_checked : box28249_5_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box28249_5_gram19_run (by decide +kernel)

def box28249_5_gram17 : Tree 12 := .split 2 0xb0a8a430 0 7 (107582478968937) box28249_5_gram18 box28249_5_gram19
private theorem box28249_5_gram17_checked : box28249_5_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box28249_5_gram17_run box28249_5_gram17_left_eq box28249_5_gram17_right_eq box28249_5_gram18_checked box28249_5_gram19_checked

private def box28249_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_5_gram16_right.bind (run row28249Orientation.signs 25 0x98b1b981b9a0b940b410b0a8b1a5b091b081b451ba90b0a8b1a5ba908130b0a880a354a1ba81a190a940a340a470a430a130))).map Grid.toRows)
private def box28249_5_gram20_run0 : Option (Grid 12) := box28249_5_gram20_run0Rows.map Grid.ofRows
private theorem box28249_5_gram20_run0_eq : (box28249_5_gram16_right.bind (run row28249Orientation.signs 25 0x98b1b981b9a0b940b410b0a8b1a5b091b081b451ba90b0a8b1a5ba908130b0a880a354a1ba81a190a940a340a470a430a130)) = box28249_5_gram20_run0 := by decide +kernel

private theorem box28249_5_gram20_run : box28249_5_gram16_right.bind (run row28249Orientation.signs 25 0x98b1b981b9a0b940b410b0a8b1a5b091b081b451ba90b0a8b1a5ba908130b0a880a354a1ba81a190a940a340a470a430a130) = box28249_5_gram20_run0 :=
  box28249_5_gram20_run0_eq

def box28249_5_gram20 : Tree 12 := .close 25 0x98b1b981b9a0b940b410b0a8b1a5b091b081b451ba90b0a8b1a5ba908130b0a880a354a1ba81a190a940a340a470a430a130
private theorem box28249_5_gram20_checked : box28249_5_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box28249_5_gram20_run (by decide +kernel)

def box28249_5_gram16 : Tree 12 := .split 1 0x7032 0 10 (-32331206923470) box28249_5_gram17 box28249_5_gram20
private theorem box28249_5_gram16_checked : box28249_5_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box28249_5_gram16_run box28249_5_gram16_left_eq box28249_5_gram16_right_eq box28249_5_gram17_checked box28249_5_gram20_checked

def box28249_5_gram12 : Tree 12 := .split 1 0xa930 0 7 (78765876866771) box28249_5_gram13 box28249_5_gram16
private theorem box28249_5_gram12_checked : box28249_5_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_5_gram12_run box28249_5_gram12_left_eq box28249_5_gram12_right_eq box28249_5_gram13_checked box28249_5_gram16_checked

def box28249_5_gram0 : Tree 12 := .split 5 0xa083a273904395318230 0 10 (-84699885323463) box28249_5_gram1 box28249_5_gram12
private theorem box28249_5_gram0_checked : box28249_5_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_5_start = true :=
  Tree.checkToFrom_split_eq box28249_5_gram0_run box28249_5_gram0_left_eq box28249_5_gram0_right_eq box28249_5_gram1_checked box28249_5_gram12_checked

def box28249_5 : CoherenceTree 12 := .box box28249_5_gram0

theorem box28249_5_checked : box28249_5.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box28249_5_gram0)
    box28249_5_start_eq box28249_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
