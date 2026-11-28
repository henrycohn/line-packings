module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box5091_2_start : Option (Grid 12) := box5091_2_startRows.map Grid.ofRows
private theorem box5091_2_start_eq : (some (angleStart row5091Pattern row5091Cuts (204526754952379, 204896190859312))) = box5091_2_start := by decide +kernel

private def box5091_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_start.bind (run row5091Orientation.signs 8 0x659393baa3b793b7b3a7b3723210a38721303210326121303210326193412130321097ba74835163438132612130))).map Grid.toRows)
private def box5091_2_gram0_run0 : Option (Grid 12) := box5091_2_gram0_run0Rows.map Grid.ofRows
private theorem box5091_2_gram0_run0_eq : (box5091_2_start.bind (run row5091Orientation.signs 8 0x659393baa3b793b7b3a7b3723210a38721303210326121303210326193412130321097ba74835163438132612130)) = box5091_2_gram0_run0 := by decide +kernel

private def box5091_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram0_run0.bind (run row5091Orientation.signs 8 0x659393baa3b793b7b3a7b3723210a3872130321032612130321032619341))).map Grid.toRows)
private def box5091_2_gram0_run8 : Option (Grid 12) := box5091_2_gram0_run8Rows.map Grid.ofRows
private theorem box5091_2_gram0_run8_eq : (box5091_2_gram0_run0.bind (run row5091Orientation.signs 8 0x659393baa3b793b7b3a7b3723210a3872130321032612130321032619341)) = box5091_2_gram0_run8 := by decide +kernel

private def box5091_2_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram0_run8.bind (run row5091Orientation.signs 7 0x659393baa3b793b7b3a7b3723210))).map Grid.toRows)
private def box5091_2_gram0_run16 : Option (Grid 12) := box5091_2_gram0_run16Rows.map Grid.ofRows
private theorem box5091_2_gram0_run16_eq : (box5091_2_gram0_run8.bind (run row5091Orientation.signs 7 0x659393baa3b793b7b3a7b3723210)) = box5091_2_gram0_run16 := by decide +kernel

private theorem box5091_2_gram0_run : box5091_2_start.bind (run row5091Orientation.signs 23 0x659393baa3b793b7b3a7b3723210a38721303210326121303210326193412130321097ba74835163438132612130) = box5091_2_gram0_run16 :=
  run_from_eq row5091Orientation.signs 8 15 0x659393baa3b793b7b3a7b3723210a38721303210326121303210326193412130321097ba74835163438132612130 box5091_2_gram0_run0_eq (run_from_eq row5091Orientation.signs 8 7 0x659393baa3b793b7b3a7b3723210a3872130321032612130321032619341 box5091_2_gram0_run8_eq (box5091_2_gram0_run16_eq))

private def box5091_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram0_run16 0 0 5 6 (97665180834472) false).map Grid.toRows)
private def box5091_2_gram0_left : Option (Grid 12) := box5091_2_gram0_leftRows.map Grid.ofRows
private theorem box5091_2_gram0_left_eq : splitChild? row5091Orientation.signs box5091_2_gram0_run16 0 0 5 6 (97665180834472) false = box5091_2_gram0_left := by decide +kernel

private def box5091_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram0_run16 0 0 5 6 (97665180834472) true).map Grid.toRows)
private def box5091_2_gram0_right : Option (Grid 12) := box5091_2_gram0_rightRows.map Grid.ofRows
private theorem box5091_2_gram0_right_eq : splitChild? row5091Orientation.signs box5091_2_gram0_run16 0 0 5 6 (97665180834472) true = box5091_2_gram0_right := by decide +kernel

private def box5091_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram0_left.bind (run row5091Orientation.signs 8 0x7620b372603232102130321032612130))).map Grid.toRows)
private def box5091_2_gram1_run0 : Option (Grid 12) := box5091_2_gram1_run0Rows.map Grid.ofRows
private theorem box5091_2_gram1_run0_eq : (box5091_2_gram0_left.bind (run row5091Orientation.signs 8 0x7620b372603232102130321032612130)) = box5091_2_gram1_run0 := by decide +kernel

private theorem box5091_2_gram1_run : box5091_2_gram0_left.bind (run row5091Orientation.signs 8 0x7620b372603232102130321032612130) = box5091_2_gram1_run0 :=
  box5091_2_gram1_run0_eq

private def box5091_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram1_run0 0 0 6 7 (116836197583003) false).map Grid.toRows)
private def box5091_2_gram1_left : Option (Grid 12) := box5091_2_gram1_leftRows.map Grid.ofRows
private theorem box5091_2_gram1_left_eq : splitChild? row5091Orientation.signs box5091_2_gram1_run0 0 0 6 7 (116836197583003) false = box5091_2_gram1_left := by decide +kernel

private def box5091_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram1_run0 0 0 6 7 (116836197583003) true).map Grid.toRows)
private def box5091_2_gram1_right : Option (Grid 12) := box5091_2_gram1_rightRows.map Grid.ofRows
private theorem box5091_2_gram1_right_eq : splitChild? row5091Orientation.signs box5091_2_gram1_run0 0 0 6 7 (116836197583003) true = box5091_2_gram1_right := by decide +kernel

private def box5091_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram1_left.bind (run row5091Orientation.signs 8 0x713272312130321032b7b37676b371b27162b132213032b7b376b173))).map Grid.toRows)
private def box5091_2_gram2_run0 : Option (Grid 12) := box5091_2_gram2_run0Rows.map Grid.ofRows
private theorem box5091_2_gram2_run0_eq : (box5091_2_gram1_left.bind (run row5091Orientation.signs 8 0x713272312130321032b7b37676b371b27162b132213032b7b376b173)) = box5091_2_gram2_run0 := by decide +kernel

private def box5091_2_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram2_run0.bind (run row5091Orientation.signs 6 0x713272312130321032b7b376))).map Grid.toRows)
private def box5091_2_gram2_run8 : Option (Grid 12) := box5091_2_gram2_run8Rows.map Grid.ofRows
private theorem box5091_2_gram2_run8_eq : (box5091_2_gram2_run0.bind (run row5091Orientation.signs 6 0x713272312130321032b7b376)) = box5091_2_gram2_run8 := by decide +kernel

private theorem box5091_2_gram2_run : box5091_2_gram1_left.bind (run row5091Orientation.signs 14 0x713272312130321032b7b37676b371b27162b132213032b7b376b173) = box5091_2_gram2_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0x713272312130321032b7b37676b371b27162b132213032b7b376b173 box5091_2_gram2_run0_eq (box5091_2_gram2_run8_eq)

def box5091_2_gram2 : Tree 12 := .close 14 0x713272312130321032b7b37676b371b27162b132213032b7b376b173
private theorem box5091_2_gram2_checked : box5091_2_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box5091_2_gram2_run (by decide +kernel)

private def box5091_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram1_right.bind (run row5091Orientation.signs 6 0xa2b3b3a7a38787b6b832a6b7))).map Grid.toRows)
private def box5091_2_gram3_run0 : Option (Grid 12) := box5091_2_gram3_run0Rows.map Grid.ofRows
private theorem box5091_2_gram3_run0_eq : (box5091_2_gram1_right.bind (run row5091Orientation.signs 6 0xa2b3b3a7a38787b6b832a6b7)) = box5091_2_gram3_run0 := by decide +kernel

private theorem box5091_2_gram3_run : box5091_2_gram1_right.bind (run row5091Orientation.signs 6 0xa2b3b3a7a38787b6b832a6b7) = box5091_2_gram3_run0 :=
  box5091_2_gram3_run0_eq

private def box5091_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram3_run0 0 0 5 6 (56709355379179) false).map Grid.toRows)
private def box5091_2_gram3_left : Option (Grid 12) := box5091_2_gram3_leftRows.map Grid.ofRows
private theorem box5091_2_gram3_left_eq : splitChild? row5091Orientation.signs box5091_2_gram3_run0 0 0 5 6 (56709355379179) false = box5091_2_gram3_left := by decide +kernel

private def box5091_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram3_run0 0 0 5 6 (56709355379179) true).map Grid.toRows)
private def box5091_2_gram3_right : Option (Grid 12) := box5091_2_gram3_rightRows.map Grid.ofRows
private theorem box5091_2_gram3_right_eq : splitChild? row5091Orientation.signs box5091_2_gram3_run0 0 0 5 6 (56709355379179) true = box5091_2_gram3_right := by decide +kernel

private def box5091_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram3_left.bind (run row5091Orientation.signs 3 0x4031b17376a5))).map Grid.toRows)
private def box5091_2_gram4_run0 : Option (Grid 12) := box5091_2_gram4_run0Rows.map Grid.ofRows
private theorem box5091_2_gram4_run0_eq : (box5091_2_gram3_left.bind (run row5091Orientation.signs 3 0x4031b17376a5)) = box5091_2_gram4_run0 := by decide +kernel

private theorem box5091_2_gram4_run : box5091_2_gram3_left.bind (run row5091Orientation.signs 3 0x4031b17376a5) = box5091_2_gram4_run0 :=
  box5091_2_gram4_run0_eq

private def box5091_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram4_run0 0 0 6 7 (146234894763204) false).map Grid.toRows)
private def box5091_2_gram4_left : Option (Grid 12) := box5091_2_gram4_leftRows.map Grid.ofRows
private theorem box5091_2_gram4_left_eq : splitChild? row5091Orientation.signs box5091_2_gram4_run0 0 0 6 7 (146234894763204) false = box5091_2_gram4_left := by decide +kernel

private def box5091_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram4_run0 0 0 6 7 (146234894763204) true).map Grid.toRows)
private def box5091_2_gram4_right : Option (Grid 12) := box5091_2_gram4_rightRows.map Grid.ofRows
private theorem box5091_2_gram4_right_eq : splitChild? row5091Orientation.signs box5091_2_gram4_run0 0 0 6 7 (146234894763204) true = box5091_2_gram4_right := by decide +kernel

private def box5091_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram4_left.bind (run row5091Orientation.signs 8 0x5063b8323210a2b3213032b7b3768276))).map Grid.toRows)
private def box5091_2_gram5_run0 : Option (Grid 12) := box5091_2_gram5_run0Rows.map Grid.ofRows
private theorem box5091_2_gram5_run0_eq : (box5091_2_gram4_left.bind (run row5091Orientation.signs 8 0x5063b8323210a2b3213032b7b3768276)) = box5091_2_gram5_run0 := by decide +kernel

private theorem box5091_2_gram5_run : box5091_2_gram4_left.bind (run row5091Orientation.signs 8 0x5063b8323210a2b3213032b7b3768276) = box5091_2_gram5_run0 :=
  box5091_2_gram5_run0_eq

private def box5091_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram5_run0 0 0 5 6 (36231442651532) false).map Grid.toRows)
private def box5091_2_gram5_left : Option (Grid 12) := box5091_2_gram5_leftRows.map Grid.ofRows
private theorem box5091_2_gram5_left_eq : splitChild? row5091Orientation.signs box5091_2_gram5_run0 0 0 5 6 (36231442651532) false = box5091_2_gram5_left := by decide +kernel

private def box5091_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram5_run0 0 0 5 6 (36231442651532) true).map Grid.toRows)
private def box5091_2_gram5_right : Option (Grid 12) := box5091_2_gram5_rightRows.map Grid.ofRows
private theorem box5091_2_gram5_right_eq : splitChild? row5091Orientation.signs box5091_2_gram5_run0 0 0 5 6 (36231442651532) true = box5091_2_gram5_right := by decide +kernel

private def box5091_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram5_left.bind (run row5091Orientation.signs 2 0xb5635362))).map Grid.toRows)
private def box5091_2_gram6_run0 : Option (Grid 12) := box5091_2_gram6_run0Rows.map Grid.ofRows
private theorem box5091_2_gram6_run0_eq : (box5091_2_gram5_left.bind (run row5091Orientation.signs 2 0xb5635362)) = box5091_2_gram6_run0 := by decide +kernel

private theorem box5091_2_gram6_run : box5091_2_gram5_left.bind (run row5091Orientation.signs 2 0xb5635362) = box5091_2_gram6_run0 :=
  box5091_2_gram6_run0_eq

private def box5091_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram6_run0 0 0 6 7 (131535546173103) false).map Grid.toRows)
private def box5091_2_gram6_left : Option (Grid 12) := box5091_2_gram6_leftRows.map Grid.ofRows
private theorem box5091_2_gram6_left_eq : splitChild? row5091Orientation.signs box5091_2_gram6_run0 0 0 6 7 (131535546173103) false = box5091_2_gram6_left := by decide +kernel

private def box5091_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_2_gram6_run0 0 0 6 7 (131535546173103) true).map Grid.toRows)
private def box5091_2_gram6_right : Option (Grid 12) := box5091_2_gram6_rightRows.map Grid.ofRows
private theorem box5091_2_gram6_right_eq : splitChild? row5091Orientation.signs box5091_2_gram6_run0 0 0 6 7 (131535546173103) true = box5091_2_gram6_right := by decide +kernel

private def box5091_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram6_left.bind (run row5091Orientation.signs 8 0x327672a532a5a2653265657353b7b576b376a675))).map Grid.toRows)
private def box5091_2_gram7_run0 : Option (Grid 12) := box5091_2_gram7_run0Rows.map Grid.ofRows
private theorem box5091_2_gram7_run0_eq : (box5091_2_gram6_left.bind (run row5091Orientation.signs 8 0x327672a532a5a2653265657353b7b576b376a675)) = box5091_2_gram7_run0 := by decide +kernel

private def box5091_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram7_run0.bind (run row5091Orientation.signs 2 0x327672a5))).map Grid.toRows)
private def box5091_2_gram7_run8 : Option (Grid 12) := box5091_2_gram7_run8Rows.map Grid.ofRows
private theorem box5091_2_gram7_run8_eq : (box5091_2_gram7_run0.bind (run row5091Orientation.signs 2 0x327672a5)) = box5091_2_gram7_run8 := by decide +kernel

private theorem box5091_2_gram7_run : box5091_2_gram6_left.bind (run row5091Orientation.signs 10 0x327672a532a5a2653265657353b7b576b376a675) = box5091_2_gram7_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0x327672a532a5a2653265657353b7b576b376a675 box5091_2_gram7_run0_eq (box5091_2_gram7_run8_eq)

def box5091_2_gram7 : Tree 12 := .close 10 0x327672a532a5a2653265657353b7b576b376a675
private theorem box5091_2_gram7_checked : box5091_2_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box5091_2_gram7_run (by decide +kernel)

private def box5091_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram6_right.bind (run row5091Orientation.signs 8 0x8753536287328532321087b683b632b6b28672a5a2538253b83285322130a3b753b785a787b632b6b286b876b5768576b3768276))).map Grid.toRows)
private def box5091_2_gram8_run0 : Option (Grid 12) := box5091_2_gram8_run0Rows.map Grid.ofRows
private theorem box5091_2_gram8_run0_eq : (box5091_2_gram6_right.bind (run row5091Orientation.signs 8 0x8753536287328532321087b683b632b6b28672a5a2538253b83285322130a3b753b785a787b632b6b286b876b5768576b3768276)) = box5091_2_gram8_run0 := by decide +kernel

private def box5091_2_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram8_run0.bind (run row5091Orientation.signs 8 0x8753536287328532321087b683b632b6b28672a5a2538253b83285322130a3b753b785a7))).map Grid.toRows)
private def box5091_2_gram8_run8 : Option (Grid 12) := box5091_2_gram8_run8Rows.map Grid.ofRows
private theorem box5091_2_gram8_run8_eq : (box5091_2_gram8_run0.bind (run row5091Orientation.signs 8 0x8753536287328532321087b683b632b6b28672a5a2538253b83285322130a3b753b785a7)) = box5091_2_gram8_run8 := by decide +kernel

private def box5091_2_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram8_run8.bind (run row5091Orientation.signs 8 0x8753536287328532321087b683b632b6b28672a5))).map Grid.toRows)
private def box5091_2_gram8_run16 : Option (Grid 12) := box5091_2_gram8_run16Rows.map Grid.ofRows
private theorem box5091_2_gram8_run16_eq : (box5091_2_gram8_run8.bind (run row5091Orientation.signs 8 0x8753536287328532321087b683b632b6b28672a5)) = box5091_2_gram8_run16 := by decide +kernel

private def box5091_2_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram8_run16.bind (run row5091Orientation.signs 2 0x87535362))).map Grid.toRows)
private def box5091_2_gram8_run24 : Option (Grid 12) := box5091_2_gram8_run24Rows.map Grid.ofRows
private theorem box5091_2_gram8_run24_eq : (box5091_2_gram8_run16.bind (run row5091Orientation.signs 2 0x87535362)) = box5091_2_gram8_run24 := by decide +kernel

private theorem box5091_2_gram8_run : box5091_2_gram6_right.bind (run row5091Orientation.signs 26 0x8753536287328532321087b683b632b6b28672a5a2538253b83285322130a3b753b785a787b632b6b286b876b5768576b3768276) = box5091_2_gram8_run24 :=
  run_from_eq row5091Orientation.signs 8 18 0x8753536287328532321087b683b632b6b28672a5a2538253b83285322130a3b753b785a787b632b6b286b876b5768576b3768276 box5091_2_gram8_run0_eq (run_from_eq row5091Orientation.signs 8 10 0x8753536287328532321087b683b632b6b28672a5a2538253b83285322130a3b753b785a7 box5091_2_gram8_run8_eq (run_from_eq row5091Orientation.signs 8 2 0x8753536287328532321087b683b632b6b28672a5 box5091_2_gram8_run16_eq (box5091_2_gram8_run24_eq)))

def box5091_2_gram8 : Tree 12 := .close 26 0x8753536287328532321087b683b632b6b28672a5a2538253b83285322130a3b753b785a787b632b6b286b876b5768576b3768276
private theorem box5091_2_gram8_checked : box5091_2_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box5091_2_gram8_run (by decide +kernel)

def box5091_2_gram6 : Tree 12 := .split 2 0xb5635362 6 7 (131535546173103) box5091_2_gram7 box5091_2_gram8
private theorem box5091_2_gram6_checked : box5091_2_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box5091_2_gram6_run box5091_2_gram6_left_eq box5091_2_gram6_right_eq box5091_2_gram7_checked box5091_2_gram8_checked

private def box5091_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram5_right.bind (run row5091Orientation.signs 6 0xa075a07370635062a0526052))).map Grid.toRows)
private def box5091_2_gram9_run0 : Option (Grid 12) := box5091_2_gram9_run0Rows.map Grid.ofRows
private theorem box5091_2_gram9_run0_eq : (box5091_2_gram5_right.bind (run row5091Orientation.signs 6 0xa075a07370635062a0526052)) = box5091_2_gram9_run0 := by decide +kernel

private theorem box5091_2_gram9_run : box5091_2_gram5_right.bind (run row5091Orientation.signs 6 0xa075a07370635062a0526052) = box5091_2_gram9_run0 :=
  box5091_2_gram9_run0_eq

def box5091_2_gram9 : Tree 12 := .close 6 0xa075a07370635062a0526052
private theorem box5091_2_gram9_checked : box5091_2_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box5091_2_gram9_run (by decide +kernel)

def box5091_2_gram5 : Tree 12 := .split 8 0x5063b8323210a2b3213032b7b3768276 5 6 (36231442651532) box5091_2_gram6 box5091_2_gram9
private theorem box5091_2_gram5_checked : box5091_2_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_2_gram5_run box5091_2_gram5_left_eq box5091_2_gram5_right_eq box5091_2_gram6_checked box5091_2_gram9_checked

private def box5091_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram4_right.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483b83285322130a3b785a7a3874287328787b6b8768576b3768276a67574657063))).map Grid.toRows)
private def box5091_2_gram10_run0 : Option (Grid 12) := box5091_2_gram10_run0Rows.map Grid.ofRows
private theorem box5091_2_gram10_run0_eq : (box5091_2_gram4_right.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483b83285322130a3b785a7a3874287328787b6b8768576b3768276a67574657063)) = box5091_2_gram10_run0 := by decide +kernel

private def box5091_2_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram10_run0.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483b83285322130a3b785a7a38742873287))).map Grid.toRows)
private def box5091_2_gram10_run8 : Option (Grid 12) := box5091_2_gram10_run8Rows.map Grid.ofRows
private theorem box5091_2_gram10_run8_eq : (box5091_2_gram10_run0.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483b83285322130a3b785a7a38742873287)) = box5091_2_gram10_run8 := by decide +kernel

private def box5091_2_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram10_run8.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483))).map Grid.toRows)
private def box5091_2_gram10_run16 : Option (Grid 12) := box5091_2_gram10_run16Rows.map Grid.ofRows
private theorem box5091_2_gram10_run16_eq : (box5091_2_gram10_run8.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483)) = box5091_2_gram10_run16 := by decide +kernel

private def box5091_2_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram10_run16.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b8328732b432b13271324321427021303210))).map Grid.toRows)
private def box5091_2_gram10_run24 : Option (Grid 12) := box5091_2_gram10_run24Rows.map Grid.ofRows
private theorem box5091_2_gram10_run24_eq : (box5091_2_gram10_run16.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b8328732b432b13271324321427021303210)) = box5091_2_gram10_run24 := by decide +kernel

private def box5091_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram10_run24.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b832))).map Grid.toRows)
private def box5091_2_gram10_run32 : Option (Grid 12) := box5091_2_gram10_run32Rows.map Grid.ofRows
private theorem box5091_2_gram10_run32_eq : (box5091_2_gram10_run24.bind (run row5091Orientation.signs 8 0xb184b483b8738143b3728372b1728172b832)) = box5091_2_gram10_run32 := by decide +kernel

private def box5091_2_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram10_run32.bind (run row5091Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5091_2_gram10_run40 : Option (Grid 12) := box5091_2_gram10_run40Rows.map Grid.ofRows
private theorem box5091_2_gram10_run40_eq : (box5091_2_gram10_run32.bind (run row5091Orientation.signs 1 0xb184)) = box5091_2_gram10_run40 := by decide +kernel

private theorem box5091_2_gram10_run : box5091_2_gram4_right.bind (run row5091Orientation.signs 41 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483b83285322130a3b785a7a3874287328787b6b8768576b3768276a67574657063) = box5091_2_gram10_run40 :=
  run_from_eq row5091Orientation.signs 8 33 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483b83285322130a3b785a7a3874287328787b6b8768576b3768276a67574657063 box5091_2_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 25 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483b83285322130a3b785a7a38742873287 box5091_2_gram10_run8_eq (run_from_eq row5091Orientation.signs 8 17 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483 box5091_2_gram10_run16_eq (run_from_eq row5091Orientation.signs 8 9 0xb184b483b8738143b3728372b1728172b8328732b432b13271324321427021303210 box5091_2_gram10_run24_eq (run_from_eq row5091Orientation.signs 8 1 0xb184b483b8738143b3728372b1728172b832 box5091_2_gram10_run32_eq (box5091_2_gram10_run40_eq)))))

def box5091_2_gram10 : Tree 12 := .close 41 0xb184b483b8738143b3728372b1728172b8328732b432b1327132432142702130321042a83287b28687a572a5a265a2b3a483b83285322130a3b785a7a3874287328787b6b8768576b3768276a67574657063
private theorem box5091_2_gram10_checked : box5091_2_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_2_gram10_run (by decide +kernel)

def box5091_2_gram4 : Tree 12 := .split 3 0x4031b17376a5 6 7 (146234894763204) box5091_2_gram5 box5091_2_gram10
private theorem box5091_2_gram4_checked : box5091_2_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box5091_2_gram4_run box5091_2_gram4_left_eq box5091_2_gram4_right_eq box5091_2_gram5_checked box5091_2_gram10_checked

private def box5091_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram3_right.bind (run row5091Orientation.signs 8 0xa075a0735073706376536053a0625062a652))).map Grid.toRows)
private def box5091_2_gram11_run0 : Option (Grid 12) := box5091_2_gram11_run0Rows.map Grid.ofRows
private theorem box5091_2_gram11_run0_eq : (box5091_2_gram3_right.bind (run row5091Orientation.signs 8 0xa075a0735073706376536053a0625062a652)) = box5091_2_gram11_run0 := by decide +kernel

private def box5091_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram11_run0.bind (run row5091Orientation.signs 1 0xa075))).map Grid.toRows)
private def box5091_2_gram11_run8 : Option (Grid 12) := box5091_2_gram11_run8Rows.map Grid.ofRows
private theorem box5091_2_gram11_run8_eq : (box5091_2_gram11_run0.bind (run row5091Orientation.signs 1 0xa075)) = box5091_2_gram11_run8 := by decide +kernel

private theorem box5091_2_gram11_run : box5091_2_gram3_right.bind (run row5091Orientation.signs 9 0xa075a0735073706376536053a0625062a652) = box5091_2_gram11_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0xa075a0735073706376536053a0625062a652 box5091_2_gram11_run0_eq (box5091_2_gram11_run8_eq)

def box5091_2_gram11 : Tree 12 := .close 9 0xa075a0735073706376536053a0625062a652
private theorem box5091_2_gram11_checked : box5091_2_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box5091_2_gram11_run (by decide +kernel)

def box5091_2_gram3 : Tree 12 := .split 6 0xa2b3b3a7a38787b6b832a6b7 5 6 (56709355379179) box5091_2_gram4 box5091_2_gram11
private theorem box5091_2_gram3_checked : box5091_2_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box5091_2_gram3_run box5091_2_gram3_left_eq box5091_2_gram3_right_eq box5091_2_gram4_checked box5091_2_gram11_checked

def box5091_2_gram1 : Tree 12 := .split 8 0x7620b372603232102130321032612130 6 7 (116836197583003) box5091_2_gram2 box5091_2_gram3
private theorem box5091_2_gram1_checked : box5091_2_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_2_gram1_run box5091_2_gram1_left_eq box5091_2_gram1_right_eq box5091_2_gram2_checked box5091_2_gram3_checked

private def box5091_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram0_right.bind (run row5091Orientation.signs 8 0x531053a75196a3b5b5a3b563965351625062605260322130))).map Grid.toRows)
private def box5091_2_gram12_run0 : Option (Grid 12) := box5091_2_gram12_run0Rows.map Grid.ofRows
private theorem box5091_2_gram12_run0_eq : (box5091_2_gram0_right.bind (run row5091Orientation.signs 8 0x531053a75196a3b5b5a3b563965351625062605260322130)) = box5091_2_gram12_run0 := by decide +kernel

private def box5091_2_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_2_gram12_run0.bind (run row5091Orientation.signs 4 0x531053a75196a3b5))).map Grid.toRows)
private def box5091_2_gram12_run8 : Option (Grid 12) := box5091_2_gram12_run8Rows.map Grid.ofRows
private theorem box5091_2_gram12_run8_eq : (box5091_2_gram12_run0.bind (run row5091Orientation.signs 4 0x531053a75196a3b5)) = box5091_2_gram12_run8 := by decide +kernel

private theorem box5091_2_gram12_run : box5091_2_gram0_right.bind (run row5091Orientation.signs 12 0x531053a75196a3b5b5a3b563965351625062605260322130) = box5091_2_gram12_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x531053a75196a3b5b5a3b563965351625062605260322130 box5091_2_gram12_run0_eq (box5091_2_gram12_run8_eq)

def box5091_2_gram12 : Tree 12 := .close 12 0x531053a75196a3b5b5a3b563965351625062605260322130
private theorem box5091_2_gram12_checked : box5091_2_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box5091_2_gram12_run (by decide +kernel)

def box5091_2_gram0 : Tree 12 := .split 23 0x659393baa3b793b7b3a7b3723210a38721303210326121303210326193412130321097ba74835163438132612130 5 6 (97665180834472) box5091_2_gram1 box5091_2_gram12
private theorem box5091_2_gram0_checked : box5091_2_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_2_start = true :=
  Tree.checkToFrom_split_eq box5091_2_gram0_run box5091_2_gram0_left_eq box5091_2_gram0_right_eq box5091_2_gram1_checked box5091_2_gram12_checked

def box5091_2 : CoherenceTree 12 := .box box5091_2_gram0

theorem box5091_2_checked : box5091_2.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box5091_2_gram0)
    box5091_2_start_eq box5091_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
