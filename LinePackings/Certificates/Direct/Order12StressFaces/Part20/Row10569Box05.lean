module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10569_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10569_5_start : Option (Grid 12) := box10569_5_startRows.map Grid.ofRows
private theorem box10569_5_start_eq : (some (angleStart row10569Pattern row10569Cuts (205635062673177, 206004498580110))) = box10569_5_start := by decide +kernel

private def box10569_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_start.bind (run row10569Orientation.signs 6 0xa041a17421303210a197a083))).map Grid.toRows)
private def box10569_5_gram0_run0 : Option (Grid 12) := box10569_5_gram0_run0Rows.map Grid.ofRows
private theorem box10569_5_gram0_run0_eq : (box10569_5_start.bind (run row10569Orientation.signs 6 0xa041a17421303210a197a083)) = box10569_5_gram0_run0 := by decide +kernel

private theorem box10569_5_gram0_run : box10569_5_start.bind (run row10569Orientation.signs 6 0xa041a17421303210a197a083) = box10569_5_gram0_run0 :=
  box10569_5_gram0_run0_eq

private def box10569_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram0_run0 0 0 4 11 (-112494026408898) false).map Grid.toRows)
private def box10569_5_gram0_left : Option (Grid 12) := box10569_5_gram0_leftRows.map Grid.ofRows
private theorem box10569_5_gram0_left_eq : splitChild? row10569Orientation.signs box10569_5_gram0_run0 0 0 4 11 (-112494026408898) false = box10569_5_gram0_left := by decide +kernel

private def box10569_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram0_run0 0 0 4 11 (-112494026408898) true).map Grid.toRows)
private def box10569_5_gram0_right : Option (Grid 12) := box10569_5_gram0_rightRows.map Grid.ofRows
private theorem box10569_5_gram0_right_eq : splitChild? row10569Orientation.signs box10569_5_gram0_run0 0 0 4 11 (-112494026408898) true = box10569_5_gram0_right := by decide +kernel

private def box10569_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram0_left.bind (run row10569Orientation.signs 16 0x4031438043104031431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10569_5_gram1_run0 : Option (Grid 12) := box10569_5_gram1_run0Rows.map Grid.ofRows
private theorem box10569_5_gram1_run0_eq : (box10569_5_gram0_left.bind (run row10569Orientation.signs 16 0x4031438043104031431040314380431040314380431040314380431040314380)) = box10569_5_gram1_run0 := by decide +kernel

private theorem box10569_5_gram1_run : box10569_5_gram0_left.bind (run row10569Orientation.signs 16 0x4031438043104031431040314380431040314380431040314380431040314380) = box10569_5_gram1_run0 :=
  box10569_5_gram1_run0_eq

private def box10569_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram1_run0 0 0 7 8 (80254941049299) false).map Grid.toRows)
private def box10569_5_gram1_left : Option (Grid 12) := box10569_5_gram1_leftRows.map Grid.ofRows
private theorem box10569_5_gram1_left_eq : splitChild? row10569Orientation.signs box10569_5_gram1_run0 0 0 7 8 (80254941049299) false = box10569_5_gram1_left := by decide +kernel

private def box10569_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram1_run0 0 0 7 8 (80254941049299) true).map Grid.toRows)
private def box10569_5_gram1_right : Option (Grid 12) := box10569_5_gram1_rightRows.map Grid.ofRows
private theorem box10569_5_gram1_right_eq : splitChild? row10569Orientation.signs box10569_5_gram1_run0 0 0 7 8 (80254941049299) true = box10569_5_gram1_right := by decide +kernel

private def box10569_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram1_left.bind (run row10569Orientation.signs 17 0xb0a6b096ba94b984b084908498749074a08140819871b041803160a8b18481748173))).map Grid.toRows)
private def box10569_5_gram2_run0 : Option (Grid 12) := box10569_5_gram2_run0Rows.map Grid.ofRows
private theorem box10569_5_gram2_run0_eq : (box10569_5_gram1_left.bind (run row10569Orientation.signs 17 0xb0a6b096ba94b984b084908498749074a08140819871b041803160a8b18481748173)) = box10569_5_gram2_run0 := by decide +kernel

private theorem box10569_5_gram2_run : box10569_5_gram1_left.bind (run row10569Orientation.signs 17 0xb0a6b096ba94b984b084908498749074a08140819871b041803160a8b18481748173) = box10569_5_gram2_run0 :=
  box10569_5_gram2_run0_eq

def box10569_5_gram2 : Tree 12 := .close 17 0xb0a6b096ba94b984b084908498749074a08140819871b041803160a8b18481748173
private theorem box10569_5_gram2_checked : box10569_5_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_5_gram2_run (by decide +kernel)

private def box10569_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram1_right.bind (run row10569Orientation.signs 4 0x87a3987481744310))).map Grid.toRows)
private def box10569_5_gram3_run0 : Option (Grid 12) := box10569_5_gram3_run0Rows.map Grid.ofRows
private theorem box10569_5_gram3_run0_eq : (box10569_5_gram1_right.bind (run row10569Orientation.signs 4 0x87a3987481744310)) = box10569_5_gram3_run0 := by decide +kernel

private theorem box10569_5_gram3_run : box10569_5_gram1_right.bind (run row10569Orientation.signs 4 0x87a3987481744310) = box10569_5_gram3_run0 :=
  box10569_5_gram3_run0_eq

private def box10569_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram3_run0 0 0 4 11 (-159249262494504) false).map Grid.toRows)
private def box10569_5_gram3_left : Option (Grid 12) := box10569_5_gram3_leftRows.map Grid.ofRows
private theorem box10569_5_gram3_left_eq : splitChild? row10569Orientation.signs box10569_5_gram3_run0 0 0 4 11 (-159249262494504) false = box10569_5_gram3_left := by decide +kernel

private def box10569_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram3_run0 0 0 4 11 (-159249262494504) true).map Grid.toRows)
private def box10569_5_gram3_right : Option (Grid 12) := box10569_5_gram3_rightRows.map Grid.ofRows
private theorem box10569_5_gram3_right_eq : splitChild? row10569Orientation.signs box10569_5_gram3_run0 0 0 4 11 (-159249262494504) true = box10569_5_gram3_right := by decide +kernel

private def box10569_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram3_left.bind (run row10569Orientation.signs 6 0x90a4b74186bab7a4ba84b184))).map Grid.toRows)
private def box10569_5_gram4_run0 : Option (Grid 12) := box10569_5_gram4_run0Rows.map Grid.ofRows
private theorem box10569_5_gram4_run0_eq : (box10569_5_gram3_left.bind (run row10569Orientation.signs 6 0x90a4b74186bab7a4ba84b184)) = box10569_5_gram4_run0 := by decide +kernel

private theorem box10569_5_gram4_run : box10569_5_gram3_left.bind (run row10569Orientation.signs 6 0x90a4b74186bab7a4ba84b184) = box10569_5_gram4_run0 :=
  box10569_5_gram4_run0_eq

private def box10569_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram4_run0 0 0 7 8 (108284731667805) false).map Grid.toRows)
private def box10569_5_gram4_left : Option (Grid 12) := box10569_5_gram4_leftRows.map Grid.ofRows
private theorem box10569_5_gram4_left_eq : splitChild? row10569Orientation.signs box10569_5_gram4_run0 0 0 7 8 (108284731667805) false = box10569_5_gram4_left := by decide +kernel

private def box10569_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram4_run0 0 0 7 8 (108284731667805) true).map Grid.toRows)
private def box10569_5_gram4_right : Option (Grid 12) := box10569_5_gram4_rightRows.map Grid.ofRows
private theorem box10569_5_gram4_right_eq : splitChild? row10569Orientation.signs box10569_5_gram4_run0 0 0 7 8 (108284731667805) true = box10569_5_gram4_right := by decide +kernel

private def box10569_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874))).map Grid.toRows)
private def box10569_5_gram5_run0 : Option (Grid 12) := box10569_5_gram5_run0Rows.map Grid.ofRows
private theorem box10569_5_gram5_run0_eq : (box10569_5_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874)) = box10569_5_gram5_run0 := by decide +kernel

private theorem box10569_5_gram5_run : box10569_5_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874) = box10569_5_gram5_run0 :=
  box10569_5_gram5_run0_eq

def box10569_5_gram5 : Tree 12 := .close 4 0xba87ba84b784a874
private theorem box10569_5_gram5_checked : box10569_5_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box10569_5_gram5_run (by decide +kernel)

private def box10569_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram4_right.bind (run row10569Orientation.signs 25 0xa0b8b0a8b096a08690a4ba84b984a87487a39031403186ba43b8b4a8b3a893a860a893a7a38791a4ba849874a1747183a873))).map Grid.toRows)
private def box10569_5_gram6_run0 : Option (Grid 12) := box10569_5_gram6_run0Rows.map Grid.ofRows
private theorem box10569_5_gram6_run0_eq : (box10569_5_gram4_right.bind (run row10569Orientation.signs 25 0xa0b8b0a8b096a08690a4ba84b984a87487a39031403186ba43b8b4a8b3a893a860a893a7a38791a4ba849874a1747183a873)) = box10569_5_gram6_run0 := by decide +kernel

private theorem box10569_5_gram6_run : box10569_5_gram4_right.bind (run row10569Orientation.signs 25 0xa0b8b0a8b096a08690a4ba84b984a87487a39031403186ba43b8b4a8b3a893a860a893a7a38791a4ba849874a1747183a873) = box10569_5_gram6_run0 :=
  box10569_5_gram6_run0_eq

def box10569_5_gram6 : Tree 12 := .close 25 0xa0b8b0a8b096a08690a4ba84b984a87487a39031403186ba43b8b4a8b3a893a860a893a7a38791a4ba849874a1747183a873
private theorem box10569_5_gram6_checked : box10569_5_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box10569_5_gram6_run (by decide +kernel)

def box10569_5_gram4 : Tree 12 := .split 6 0x90a4b74186bab7a4ba84b184 7 8 (108284731667805) box10569_5_gram5 box10569_5_gram6
private theorem box10569_5_gram4_checked : box10569_5_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box10569_5_gram4_run box10569_5_gram4_left_eq box10569_5_gram4_right_eq box10569_5_gram5_checked box10569_5_gram6_checked

private def box10569_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4))).map Grid.toRows)
private def box10569_5_gram7_run0 : Option (Grid 12) := box10569_5_gram7_run0Rows.map Grid.ofRows
private theorem box10569_5_gram7_run0_eq : (box10569_5_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4)) = box10569_5_gram7_run0 := by decide +kernel

private theorem box10569_5_gram7_run : box10569_5_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4) = box10569_5_gram7_run0 :=
  box10569_5_gram7_run0_eq

private def box10569_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram7_run0 0 0 7 8 (108284731667805) false).map Grid.toRows)
private def box10569_5_gram7_left : Option (Grid 12) := box10569_5_gram7_leftRows.map Grid.ofRows
private theorem box10569_5_gram7_left_eq : splitChild? row10569Orientation.signs box10569_5_gram7_run0 0 0 7 8 (108284731667805) false = box10569_5_gram7_left := by decide +kernel

private def box10569_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram7_run0 0 0 7 8 (108284731667805) true).map Grid.toRows)
private def box10569_5_gram7_right : Option (Grid 12) := box10569_5_gram7_rightRows.map Grid.ofRows
private theorem box10569_5_gram7_right_eq : splitChild? row10569Orientation.signs box10569_5_gram7_run0 0 0 7 8 (108284731667805) true = box10569_5_gram7_right := by decide +kernel

private def box10569_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram7_left.bind (run row10569Orientation.signs 32 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b09692b5b29590a4ba94a894b9849874a081b041403143a9b9a893a860a898a793a7a387b184a8748174a0747083))).map Grid.toRows)
private def box10569_5_gram8_run0 : Option (Grid 12) := box10569_5_gram8_run0Rows.map Grid.ofRows
private theorem box10569_5_gram8_run0_eq : (box10569_5_gram7_left.bind (run row10569Orientation.signs 32 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b09692b5b29590a4ba94a894b9849874a081b041403143a9b9a893a860a898a793a7a387b184a8748174a0747083)) = box10569_5_gram8_run0 := by decide +kernel

private def box10569_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram8_run0.bind (run row10569Orientation.signs 3 0xb3212130b120))).map Grid.toRows)
private def box10569_5_gram8_run32 : Option (Grid 12) := box10569_5_gram8_run32Rows.map Grid.ofRows
private theorem box10569_5_gram8_run32_eq : (box10569_5_gram8_run0.bind (run row10569Orientation.signs 3 0xb3212130b120)) = box10569_5_gram8_run32 := by decide +kernel

private theorem box10569_5_gram8_run : box10569_5_gram7_left.bind (run row10569Orientation.signs 35 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b09692b5b29590a4ba94a894b9849874a081b041403143a9b9a893a860a898a793a7a387b184a8748174a0747083) = box10569_5_gram8_run32 :=
  run_from_eq row10569Orientation.signs 32 3 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b09692b5b29590a4ba94a894b9849874a081b041403143a9b9a893a860a898a793a7a387b184a8748174a0747083 box10569_5_gram8_run0_eq (box10569_5_gram8_run32_eq)

def box10569_5_gram8 : Tree 12 := .close 35 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b09692b5b29590a4ba94a894b9849874a081b041403143a9b9a893a860a898a793a7a387b184a8748174a0747083
private theorem box10569_5_gram8_checked : box10569_5_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_5_gram8_run (by decide +kernel)

private def box10569_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram7_right.bind (run row10569Orientation.signs 32 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a3718393a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397a874817487a37183403193a893a7a3974397a87487a393a863a870a893a7a387a874817487a3a387b0a6a87487a3632060a8a3879874a873))).map Grid.toRows)
private def box10569_5_gram9_run0 : Option (Grid 12) := box10569_5_gram9_run0Rows.map Grid.ofRows
private theorem box10569_5_gram9_run0_eq : (box10569_5_gram7_right.bind (run row10569Orientation.signs 32 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a3718393a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397a874817487a37183403193a893a7a3974397a87487a393a863a870a893a7a387a874817487a3a387b0a6a87487a3632060a8a3879874a873)) = box10569_5_gram9_run0 := by decide +kernel

private def box10569_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram9_run0.bind (run row10569Orientation.signs 32 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a3718393a893a7a397a874817487a371834031431093a893a7a397))).map Grid.toRows)
private def box10569_5_gram9_run32 : Option (Grid 12) := box10569_5_gram9_run32Rows.map Grid.ofRows
private theorem box10569_5_gram9_run32_eq : (box10569_5_gram9_run0.bind (run row10569Orientation.signs 32 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a3718393a893a7a397a874817487a371834031431093a893a7a397)) = box10569_5_gram9_run32 := by decide +kernel

private def box10569_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram9_run32.bind (run row10569Orientation.signs 20 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a37183))).map Grid.toRows)
private def box10569_5_gram9_run64 : Option (Grid 12) := box10569_5_gram9_run64Rows.map Grid.ofRows
private theorem box10569_5_gram9_run64_eq : (box10569_5_gram9_run32.bind (run row10569Orientation.signs 20 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a37183)) = box10569_5_gram9_run64 := by decide +kernel

private theorem box10569_5_gram9_run : box10569_5_gram7_right.bind (run row10569Orientation.signs 84 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a3718393a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397a874817487a37183403193a893a7a3974397a87487a393a863a870a893a7a387a874817487a3a387b0a6a87487a3632060a8a3879874a873) = box10569_5_gram9_run64 :=
  run_from_eq row10569Orientation.signs 32 52 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a3718393a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397a874817487a37183403193a893a7a3974397a87487a393a863a870a893a7a387a874817487a3a387b0a6a87487a3632060a8a3879874a873 box10569_5_gram9_run0_eq (run_from_eq row10569Orientation.signs 32 20 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a3718393a893a7a397a874817487a371834031431093a893a7a397 box10569_5_gram9_run32_eq (box10569_5_gram9_run64_eq))

private def box10569_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram9_run64 0 0 4 11 (-135871644451701) false).map Grid.toRows)
private def box10569_5_gram9_left : Option (Grid 12) := box10569_5_gram9_leftRows.map Grid.ofRows
private theorem box10569_5_gram9_left_eq : splitChild? row10569Orientation.signs box10569_5_gram9_run64 0 0 4 11 (-135871644451701) false = box10569_5_gram9_left := by decide +kernel

private def box10569_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram9_run64 0 0 4 11 (-135871644451701) true).map Grid.toRows)
private def box10569_5_gram9_right : Option (Grid 12) := box10569_5_gram9_rightRows.map Grid.ofRows
private theorem box10569_5_gram9_right_eq : splitChild? row10569Orientation.signs box10569_5_gram9_run64 0 0 4 11 (-135871644451701) true = box10569_5_gram9_right := by decide +kernel

private def box10569_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram9_left.bind (run row10569Orientation.signs 11 0xb096b9a490a4b984b08498a380a3a041903140314310))).map Grid.toRows)
private def box10569_5_gram10_run0 : Option (Grid 12) := box10569_5_gram10_run0Rows.map Grid.ofRows
private theorem box10569_5_gram10_run0_eq : (box10569_5_gram9_left.bind (run row10569Orientation.signs 11 0xb096b9a490a4b984b08498a380a3a041903140314310)) = box10569_5_gram10_run0 := by decide +kernel

private theorem box10569_5_gram10_run : box10569_5_gram9_left.bind (run row10569Orientation.signs 11 0xb096b9a490a4b984b08498a380a3a041903140314310) = box10569_5_gram10_run0 :=
  box10569_5_gram10_run0_eq

def box10569_5_gram10 : Tree 12 := .close 11 0xb096b9a490a4b984b08498a380a3a041903140314310
private theorem box10569_5_gram10_checked : box10569_5_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_5_gram10_run (by decide +kernel)

private def box10569_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram9_right.bind (run row10569Orientation.signs 23 0x40b8b062b271b74172907230213092637043639032909230431063bab3a890a4ba94b984b18498a37083a0419031))).map Grid.toRows)
private def box10569_5_gram11_run0 : Option (Grid 12) := box10569_5_gram11_run0Rows.map Grid.ofRows
private theorem box10569_5_gram11_run0_eq : (box10569_5_gram9_right.bind (run row10569Orientation.signs 23 0x40b8b062b271b74172907230213092637043639032909230431063bab3a890a4ba94b984b18498a37083a0419031)) = box10569_5_gram11_run0 := by decide +kernel

private theorem box10569_5_gram11_run : box10569_5_gram9_right.bind (run row10569Orientation.signs 23 0x40b8b062b271b74172907230213092637043639032909230431063bab3a890a4ba94b984b18498a37083a0419031) = box10569_5_gram11_run0 :=
  box10569_5_gram11_run0_eq

def box10569_5_gram11 : Tree 12 := .close 23 0x40b8b062b271b74172907230213092637043639032909230431063bab3a890a4ba94b984b18498a37083a0419031
private theorem box10569_5_gram11_checked : box10569_5_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box10569_5_gram11_run (by decide +kernel)

def box10569_5_gram9 : Tree 12 := .split 84 0x93a893a7a397439791a490a4a874a17487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a3718393a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397a874817487a37183403193a893a7a3974397a87487a393a863a870a893a7a387a874817487a3a387b0a6a87487a3632060a8a3879874a873 4 11 (-135871644451701) box10569_5_gram10 box10569_5_gram11
private theorem box10569_5_gram9_checked : box10569_5_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_5_gram9_run box10569_5_gram9_left_eq box10569_5_gram9_right_eq box10569_5_gram10_checked box10569_5_gram11_checked

def box10569_5_gram7 : Tree 12 := .split 2 0xb174b7a4 7 8 (108284731667805) box10569_5_gram8 box10569_5_gram9
private theorem box10569_5_gram7_checked : box10569_5_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_5_gram7_run box10569_5_gram7_left_eq box10569_5_gram7_right_eq box10569_5_gram8_checked box10569_5_gram9_checked

def box10569_5_gram3 : Tree 12 := .split 4 0x87a3987481744310 4 11 (-159249262494504) box10569_5_gram4 box10569_5_gram7
private theorem box10569_5_gram3_checked : box10569_5_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_5_gram3_run box10569_5_gram3_left_eq box10569_5_gram3_right_eq box10569_5_gram4_checked box10569_5_gram7_checked

def box10569_5_gram1 : Tree 12 := .split 16 0x4031438043104031431040314380431040314380431040314380431040314380 7 8 (80254941049299) box10569_5_gram2 box10569_5_gram3
private theorem box10569_5_gram1_checked : box10569_5_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_5_gram1_run box10569_5_gram1_left_eq box10569_5_gram1_right_eq box10569_5_gram2_checked box10569_5_gram3_checked

private def box10569_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram0_right.bind (run row10569Orientation.signs 6 0x403143804031431040314380))).map Grid.toRows)
private def box10569_5_gram12_run0 : Option (Grid 12) := box10569_5_gram12_run0Rows.map Grid.ofRows
private theorem box10569_5_gram12_run0_eq : (box10569_5_gram0_right.bind (run row10569Orientation.signs 6 0x403143804031431040314380)) = box10569_5_gram12_run0 := by decide +kernel

private theorem box10569_5_gram12_run : box10569_5_gram0_right.bind (run row10569Orientation.signs 6 0x403143804031431040314380) = box10569_5_gram12_run0 :=
  box10569_5_gram12_run0_eq

private def box10569_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram12_run0 0 0 7 8 (80254941049299) false).map Grid.toRows)
private def box10569_5_gram12_left : Option (Grid 12) := box10569_5_gram12_leftRows.map Grid.ofRows
private theorem box10569_5_gram12_left_eq : splitChild? row10569Orientation.signs box10569_5_gram12_run0 0 0 7 8 (80254941049299) false = box10569_5_gram12_left := by decide +kernel

private def box10569_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram12_run0 0 0 7 8 (80254941049299) true).map Grid.toRows)
private def box10569_5_gram12_right : Option (Grid 12) := box10569_5_gram12_rightRows.map Grid.ofRows
private theorem box10569_5_gram12_right_eq : splitChild? row10569Orientation.signs box10569_5_gram12_run0 0 0 7 8 (80254941049299) true = box10569_5_gram12_right := by decide +kernel

private def box10569_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173))).map Grid.toRows)
private def box10569_5_gram13_run0 : Option (Grid 12) := box10569_5_gram13_run0Rows.map Grid.ofRows
private theorem box10569_5_gram13_run0_eq : (box10569_5_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173)) = box10569_5_gram13_run0 := by decide +kernel

private theorem box10569_5_gram13_run : box10569_5_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173) = box10569_5_gram13_run0 :=
  box10569_5_gram13_run0_eq

def box10569_5_gram13 : Tree 12 := .close 4 0x3041438181748173
private theorem box10569_5_gram13_checked : box10569_5_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box10569_5_gram13_run (by decide +kernel)

private def box10569_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram12_right.bind (run row10569Orientation.signs 2 0x98744310))).map Grid.toRows)
private def box10569_5_gram14_run0 : Option (Grid 12) := box10569_5_gram14_run0Rows.map Grid.ofRows
private theorem box10569_5_gram14_run0_eq : (box10569_5_gram12_right.bind (run row10569Orientation.signs 2 0x98744310)) = box10569_5_gram14_run0 := by decide +kernel

private theorem box10569_5_gram14_run : box10569_5_gram12_right.bind (run row10569Orientation.signs 2 0x98744310) = box10569_5_gram14_run0 :=
  box10569_5_gram14_run0_eq

private def box10569_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram14_run0 0 0 4 11 (-65738790323292) false).map Grid.toRows)
private def box10569_5_gram14_left : Option (Grid 12) := box10569_5_gram14_leftRows.map Grid.ofRows
private theorem box10569_5_gram14_left_eq : splitChild? row10569Orientation.signs box10569_5_gram14_run0 0 0 4 11 (-65738790323292) false = box10569_5_gram14_left := by decide +kernel

private def box10569_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram14_run0 0 0 4 11 (-65738790323292) true).map Grid.toRows)
private def box10569_5_gram14_right : Option (Grid 12) := box10569_5_gram14_rightRows.map Grid.ofRows
private theorem box10569_5_gram14_right_eq : splitChild? row10569Orientation.signs box10569_5_gram14_run0 0 0 4 11 (-65738790323292) true = box10569_5_gram14_right := by decide +kernel

private theorem box10569_5_gram15_run : box10569_5_gram14_left.bind (run row10569Orientation.signs 0 0x0) = box10569_5_gram14_left :=
  run_from_zero row10569Orientation.signs 0 box10569_5_gram14_left

private def box10569_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram14_left 0 0 7 8 (108284731667805) false).map Grid.toRows)
private def box10569_5_gram15_left : Option (Grid 12) := box10569_5_gram15_leftRows.map Grid.ofRows
private theorem box10569_5_gram15_left_eq : splitChild? row10569Orientation.signs box10569_5_gram14_left 0 0 7 8 (108284731667805) false = box10569_5_gram15_left := by decide +kernel

private def box10569_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram14_left 0 0 7 8 (108284731667805) true).map Grid.toRows)
private def box10569_5_gram15_right : Option (Grid 12) := box10569_5_gram15_rightRows.map Grid.ofRows
private theorem box10569_5_gram15_right_eq : splitChild? row10569Orientation.signs box10569_5_gram14_left 0 0 7 8 (108284731667805) true = box10569_5_gram15_right := by decide +kernel

private def box10569_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram15_left.bind (run row10569Orientation.signs 12 0x304143874381814343104031431040314310438140318174))).map Grid.toRows)
private def box10569_5_gram16_run0 : Option (Grid 12) := box10569_5_gram16_run0Rows.map Grid.ofRows
private theorem box10569_5_gram16_run0_eq : (box10569_5_gram15_left.bind (run row10569Orientation.signs 12 0x304143874381814343104031431040314310438140318174)) = box10569_5_gram16_run0 := by decide +kernel

private theorem box10569_5_gram16_run : box10569_5_gram15_left.bind (run row10569Orientation.signs 12 0x304143874381814343104031431040314310438140318174) = box10569_5_gram16_run0 :=
  box10569_5_gram16_run0_eq

def box10569_5_gram16 : Tree 12 := .close 12 0x304143874381814343104031431040314310438140318174
private theorem box10569_5_gram16_checked : box10569_5_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box10569_5_gram16_run (by decide +kernel)

private def box10569_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram15_right.bind (run row10569Orientation.signs 32 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a3974397a874817487a3403193a893a7a397431093a893a7a3974397a87487a393a893a7a397a87487a34031431093a893a7a3974397b0a6a87487a3a041403193a870a860a893a7a387a874a17487a37183a38787a386a0632060a8a387b78498748174a873))).map Grid.toRows)
private def box10569_5_gram17_run0 : Option (Grid 12) := box10569_5_gram17_run0Rows.map Grid.ofRows
private theorem box10569_5_gram17_run0_eq : (box10569_5_gram15_right.bind (run row10569Orientation.signs 32 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a3974397a874817487a3403193a893a7a397431093a893a7a3974397a87487a393a893a7a397a87487a34031431093a893a7a3974397b0a6a87487a3a041403193a870a860a893a7a387a874a17487a37183a38787a386a0632060a8a387b78498748174a873)) = box10569_5_gram17_run0 := by decide +kernel

private def box10569_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram17_run0.bind (run row10569Orientation.signs 32 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a3974397a874817487a3403193a893a7a397431093a893a7a3974397a87487a393a893a7a397))).map Grid.toRows)
private def box10569_5_gram17_run32 : Option (Grid 12) := box10569_5_gram17_run32Rows.map Grid.ofRows
private theorem box10569_5_gram17_run32_eq : (box10569_5_gram17_run0.bind (run row10569Orientation.signs 32 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a3974397a874817487a3403193a893a7a397431093a893a7a3974397a87487a393a893a7a397)) = box10569_5_gram17_run32 := by decide +kernel

private def box10569_5_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram17_run32.bind (run row10569Orientation.signs 18 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031))).map Grid.toRows)
private def box10569_5_gram17_run64 : Option (Grid 12) := box10569_5_gram17_run64Rows.map Grid.ofRows
private theorem box10569_5_gram17_run64_eq : (box10569_5_gram17_run32.bind (run row10569Orientation.signs 18 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031)) = box10569_5_gram17_run64 := by decide +kernel

private theorem box10569_5_gram17_run : box10569_5_gram15_right.bind (run row10569Orientation.signs 82 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a3974397a874817487a3403193a893a7a397431093a893a7a3974397a87487a393a893a7a397a87487a34031431093a893a7a3974397b0a6a87487a3a041403193a870a860a893a7a387a874a17487a37183a38787a386a0632060a8a387b78498748174a873) = box10569_5_gram17_run64 :=
  run_from_eq row10569Orientation.signs 32 50 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a3974397a874817487a3403193a893a7a397431093a893a7a3974397a87487a393a893a7a397a87487a34031431093a893a7a3974397b0a6a87487a3a041403193a870a860a893a7a387a874a17487a37183a38787a386a0632060a8a387b78498748174a873 box10569_5_gram17_run0_eq (run_from_eq row10569Orientation.signs 32 18 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a3974397a874817487a3403193a893a7a397431093a893a7a3974397a87487a393a893a7a397 box10569_5_gram17_run32_eq (box10569_5_gram17_run64_eq))

private def box10569_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram17_run64 0 0 4 11 (-89116408366095) false).map Grid.toRows)
private def box10569_5_gram17_left : Option (Grid 12) := box10569_5_gram17_leftRows.map Grid.ofRows
private theorem box10569_5_gram17_left_eq : splitChild? row10569Orientation.signs box10569_5_gram17_run64 0 0 4 11 (-89116408366095) false = box10569_5_gram17_left := by decide +kernel

private def box10569_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram17_run64 0 0 4 11 (-89116408366095) true).map Grid.toRows)
private def box10569_5_gram17_right : Option (Grid 12) := box10569_5_gram17_rightRows.map Grid.ofRows
private theorem box10569_5_gram17_right_eq : splitChild? row10569Orientation.signs box10569_5_gram17_run64 0 0 4 11 (-89116408366095) true = box10569_5_gram17_right := by decide +kernel

private def box10569_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram17_left.bind (run row10569Orientation.signs 20 0x93a893a7a397439791a490a4a874a1748174a07471837083a041903140314310a174817487a37183))).map Grid.toRows)
private def box10569_5_gram18_run0 : Option (Grid 12) := box10569_5_gram18_run0Rows.map Grid.ofRows
private theorem box10569_5_gram18_run0_eq : (box10569_5_gram17_left.bind (run row10569Orientation.signs 20 0x93a893a7a397439791a490a4a874a1748174a07471837083a041903140314310a174817487a37183)) = box10569_5_gram18_run0 := by decide +kernel

private theorem box10569_5_gram18_run : box10569_5_gram17_left.bind (run row10569Orientation.signs 20 0x93a893a7a397439791a490a4a874a1748174a07471837083a041903140314310a174817487a37183) = box10569_5_gram18_run0 :=
  box10569_5_gram18_run0_eq

private def box10569_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram18_run0 0 0 4 11 (-100805217387497) false).map Grid.toRows)
private def box10569_5_gram18_left : Option (Grid 12) := box10569_5_gram18_leftRows.map Grid.ofRows
private theorem box10569_5_gram18_left_eq : splitChild? row10569Orientation.signs box10569_5_gram18_run0 0 0 4 11 (-100805217387497) false = box10569_5_gram18_left := by decide +kernel

private def box10569_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram18_run0 0 0 4 11 (-100805217387497) true).map Grid.toRows)
private def box10569_5_gram18_right : Option (Grid 12) := box10569_5_gram18_rightRows.map Grid.ofRows
private theorem box10569_5_gram18_right_eq : splitChild? row10569Orientation.signs box10569_5_gram18_run0 0 0 4 11 (-100805217387497) true = box10569_5_gram18_right := by decide +kernel

private def box10569_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram18_left.bind (run row10569Orientation.signs 32 0x90b6b09660b490a4b084b974b062b2719031403172902130431060a893a7a3974397b29686b490a4b784b974b174b743704392b1b271b741a0419031403172903290923072302130431064b8b3a893a893a7a397439790a4ba94b384b184b974a874b174a174817487a380a371837043a0419031403186a0329092304310))).map Grid.toRows)
private def box10569_5_gram19_run0 : Option (Grid 12) := box10569_5_gram19_run0Rows.map Grid.ofRows
private theorem box10569_5_gram19_run0_eq : (box10569_5_gram18_left.bind (run row10569Orientation.signs 32 0x90b6b09660b490a4b084b974b062b2719031403172902130431060a893a7a3974397b29686b490a4b784b974b174b743704392b1b271b741a0419031403172903290923072302130431064b8b3a893a893a7a397439790a4ba94b384b184b974a874b174a174817487a380a371837043a0419031403186a0329092304310)) = box10569_5_gram19_run0 := by decide +kernel

private def box10569_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram19_run0.bind (run row10569Orientation.signs 31 0x90b6b09660b490a4b084b974b062b2719031403172902130431060a893a7a3974397b29686b490a4b784b974b174b743704392b1b271b741a04190314031))).map Grid.toRows)
private def box10569_5_gram19_run32 : Option (Grid 12) := box10569_5_gram19_run32Rows.map Grid.ofRows
private theorem box10569_5_gram19_run32_eq : (box10569_5_gram19_run0.bind (run row10569Orientation.signs 31 0x90b6b09660b490a4b084b974b062b2719031403172902130431060a893a7a3974397b29686b490a4b784b974b174b743704392b1b271b741a04190314031)) = box10569_5_gram19_run32 := by decide +kernel

private theorem box10569_5_gram19_run : box10569_5_gram18_left.bind (run row10569Orientation.signs 63 0x90b6b09660b490a4b084b974b062b2719031403172902130431060a893a7a3974397b29686b490a4b784b974b174b743704392b1b271b741a0419031403172903290923072302130431064b8b3a893a893a7a397439790a4ba94b384b184b974a874b174a174817487a380a371837043a0419031403186a0329092304310) = box10569_5_gram19_run32 :=
  run_from_eq row10569Orientation.signs 32 31 0x90b6b09660b490a4b084b974b062b2719031403172902130431060a893a7a3974397b29686b490a4b784b974b174b743704392b1b271b741a0419031403172903290923072302130431064b8b3a893a893a7a397439790a4ba94b384b184b974a874b174a174817487a380a371837043a0419031403186a0329092304310 box10569_5_gram19_run0_eq (box10569_5_gram19_run32_eq)

def box10569_5_gram19 : Tree 12 := .close 63 0x90b6b09660b490a4b084b974b062b2719031403172902130431060a893a7a3974397b29686b490a4b784b974b174b743704392b1b271b741a0419031403172903290923072302130431064b8b3a893a893a7a397439790a4ba94b384b184b974a874b174a174817487a380a371837043a0419031403186a0329092304310
private theorem box10569_5_gram19_checked : box10569_5_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_5_gram19_run (by decide +kernel)

private def box10569_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram18_right.bind (run row10569Orientation.signs 32 0x321032ba21b992b6b296a2b5ba94b974b374b2a392b1b27172903290b3877296a295b784704392b1b7419031403121304310b1a5b29551a4ba94b984b18432909230))).map Grid.toRows)
private def box10569_5_gram20_run0 : Option (Grid 12) := box10569_5_gram20_run0Rows.map Grid.ofRows
private theorem box10569_5_gram20_run0_eq : (box10569_5_gram18_right.bind (run row10569Orientation.signs 32 0x321032ba21b992b6b296a2b5ba94b974b374b2a392b1b27172903290b3877296a295b784704392b1b7419031403121304310b1a5b29551a4ba94b984b18432909230)) = box10569_5_gram20_run0 := by decide +kernel

private def box10569_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram20_run0.bind (run row10569Orientation.signs 1 0x3210))).map Grid.toRows)
private def box10569_5_gram20_run32 : Option (Grid 12) := box10569_5_gram20_run32Rows.map Grid.ofRows
private theorem box10569_5_gram20_run32_eq : (box10569_5_gram20_run0.bind (run row10569Orientation.signs 1 0x3210)) = box10569_5_gram20_run32 := by decide +kernel

private theorem box10569_5_gram20_run : box10569_5_gram18_right.bind (run row10569Orientation.signs 33 0x321032ba21b992b6b296a2b5ba94b974b374b2a392b1b27172903290b3877296a295b784704392b1b7419031403121304310b1a5b29551a4ba94b984b18432909230) = box10569_5_gram20_run32 :=
  run_from_eq row10569Orientation.signs 32 1 0x321032ba21b992b6b296a2b5ba94b974b374b2a392b1b27172903290b3877296a295b784704392b1b7419031403121304310b1a5b29551a4ba94b984b18432909230 box10569_5_gram20_run0_eq (box10569_5_gram20_run32_eq)

def box10569_5_gram20 : Tree 12 := .close 33 0x321032ba21b992b6b296a2b5ba94b974b374b2a392b1b27172903290b3877296a295b784704392b1b7419031403121304310b1a5b29551a4ba94b984b18432909230
private theorem box10569_5_gram20_checked : box10569_5_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box10569_5_gram20_run (by decide +kernel)

def box10569_5_gram18 : Tree 12 := .split 20 0x93a893a7a397439791a490a4a874a1748174a07471837083a041903140314310a174817487a37183 4 11 (-100805217387497) box10569_5_gram19 box10569_5_gram20
private theorem box10569_5_gram18_checked : box10569_5_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box10569_5_gram18_run box10569_5_gram18_left_eq box10569_5_gram18_right_eq box10569_5_gram19_checked box10569_5_gram20_checked

private def box10569_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram17_right.bind (run row10569Orientation.signs 32 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a3974397a295ba8590a4a874a1748174a07487a380a37183827392b1a0419031403172902130431085ba93a893a7a39743977296b1a5b295ba8591a4b184a174817471837083704392b1b7914031329092302130431085ba93a893a7a3974397b2a6b1a551a490a4ba94b984b184a874a174817487a3718390314031329092304310))).map Grid.toRows)
private def box10569_5_gram21_run0 : Option (Grid 12) := box10569_5_gram21_run0Rows.map Grid.ofRows
private theorem box10569_5_gram21_run0_eq : (box10569_5_gram17_right.bind (run row10569Orientation.signs 32 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a3974397a295ba8590a4a874a1748174a07487a380a37183827392b1a0419031403172902130431085ba93a893a7a39743977296b1a5b295ba8591a4b184a174817471837083704392b1b7914031329092302130431085ba93a893a7a3974397b2a6b1a551a490a4ba94b984b184a874a174817487a3718390314031329092304310)) = box10569_5_gram21_run0 := by decide +kernel

private def box10569_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram21_run0.bind (run row10569Orientation.signs 32 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a3974397a295ba8590a4a874a1748174a07487a380a37183827392b1a0419031403172902130431085ba93a893a7a39743977296b1a5b295ba8591a4b184a1748174))).map Grid.toRows)
private def box10569_5_gram21_run32 : Option (Grid 12) := box10569_5_gram21_run32Rows.map Grid.ofRows
private theorem box10569_5_gram21_run32_eq : (box10569_5_gram21_run0.bind (run row10569Orientation.signs 32 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a3974397a295ba8590a4a874a1748174a07487a380a37183827392b1a0419031403172902130431085ba93a893a7a39743977296b1a5b295ba8591a4b184a1748174)) = box10569_5_gram21_run32 := by decide +kernel

private def box10569_5_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram21_run32.bind (run row10569Orientation.signs 32 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a397))).map Grid.toRows)
private def box10569_5_gram21_run64 : Option (Grid 12) := box10569_5_gram21_run64Rows.map Grid.ofRows
private theorem box10569_5_gram21_run64_eq : (box10569_5_gram21_run32.bind (run row10569Orientation.signs 32 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a397)) = box10569_5_gram21_run64 := by decide +kernel

private def box10569_5_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram21_run64.bind (run row10569Orientation.signs 29 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130))).map Grid.toRows)
private def box10569_5_gram21_run96 : Option (Grid 12) := box10569_5_gram21_run96Rows.map Grid.ofRows
private theorem box10569_5_gram21_run96_eq : (box10569_5_gram21_run64.bind (run row10569Orientation.signs 29 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130)) = box10569_5_gram21_run96 := by decide +kernel

private theorem box10569_5_gram21_run : box10569_5_gram17_right.bind (run row10569Orientation.signs 125 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a3974397a295ba8590a4a874a1748174a07487a380a37183827392b1a0419031403172902130431085ba93a893a7a39743977296b1a5b295ba8591a4b184a174817471837083704392b1b7914031329092302130431085ba93a893a7a3974397b2a6b1a551a490a4ba94b984b184a874a174817487a3718390314031329092304310) = box10569_5_gram21_run96 :=
  run_from_eq row10569Orientation.signs 32 93 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a3974397a295ba8590a4a874a1748174a07487a380a37183827392b1a0419031403172902130431085ba93a893a7a39743977296b1a5b295ba8591a4b184a174817471837083704392b1b7914031329092302130431085ba93a893a7a3974397b2a6b1a551a490a4ba94b984b184a874a174817487a3718390314031329092304310 box10569_5_gram21_run0_eq (run_from_eq row10569Orientation.signs 32 61 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a3974397a295ba8590a4a874a1748174a07487a380a37183827392b1a0419031403172902130431085ba93a893a7a39743977296b1a5b295ba8591a4b184a1748174 box10569_5_gram21_run32_eq (run_from_eq row10569Orientation.signs 32 29 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a397 box10569_5_gram21_run64_eq (box10569_5_gram21_run96_eq)))

def box10569_5_gram21 : Tree 12 := .close 125 0x8431432042b632a6a2b5ba94b974817487a364a371834031b2a042a06390b740431063a893a7a3974397a2b57043b062b271a041903140312130431093a872a860a893a7a3974397b1a5ba8591a490a4b784b184b084a874a1748174a07487a380a371837083a041403186a082a03290431085ba93a893a7a3974397a295ba8590a4a874a1748174a07487a380a37183827392b1a0419031403172902130431085ba93a893a7a39743977296b1a5b295ba8591a4b184a174817471837083704392b1b7914031329092302130431085ba93a893a7a3974397b2a6b1a551a490a4ba94b984b184a874a174817487a3718390314031329092304310
private theorem box10569_5_gram21_checked : box10569_5_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box10569_5_gram21_run (by decide +kernel)

def box10569_5_gram17 : Tree 12 := .split 82 0x93a893a7a397439790314031431093a893a7a397439791a490a4a874817487a3a0414031431093a893a7a3974397a874a17487a371834031431093a893a7a3974397a874817487a3403193a893a7a397431093a893a7a3974397a87487a393a893a7a397a87487a34031431093a893a7a3974397b0a6a87487a3a041403193a870a860a893a7a387a874a17487a37183a38787a386a0632060a8a387b78498748174a873 4 11 (-89116408366095) box10569_5_gram18 box10569_5_gram21
private theorem box10569_5_gram17_checked : box10569_5_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box10569_5_gram17_run box10569_5_gram17_left_eq box10569_5_gram17_right_eq box10569_5_gram18_checked box10569_5_gram21_checked

def box10569_5_gram15 : Tree 12 := .split 0 0x0 7 8 (108284731667805) box10569_5_gram16 box10569_5_gram17
private theorem box10569_5_gram15_checked : box10569_5_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box10569_5_gram15_run box10569_5_gram15_left_eq box10569_5_gram15_right_eq box10569_5_gram16_checked box10569_5_gram17_checked

private def box10569_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram14_right.bind (run row10569Orientation.signs 9 0xba8587a385baba8585baba8598b4ba94b984))).map Grid.toRows)
private def box10569_5_gram22_run0 : Option (Grid 12) := box10569_5_gram22_run0Rows.map Grid.ofRows
private theorem box10569_5_gram22_run0_eq : (box10569_5_gram14_right.bind (run row10569Orientation.signs 9 0xba8587a385baba8585baba8598b4ba94b984)) = box10569_5_gram22_run0 := by decide +kernel

private theorem box10569_5_gram22_run : box10569_5_gram14_right.bind (run row10569Orientation.signs 9 0xba8587a385baba8585baba8598b4ba94b984) = box10569_5_gram22_run0 :=
  box10569_5_gram22_run0_eq

private def box10569_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram22_run0 0 0 7 8 (108167620769384) false).map Grid.toRows)
private def box10569_5_gram22_left : Option (Grid 12) := box10569_5_gram22_leftRows.map Grid.ofRows
private theorem box10569_5_gram22_left_eq : splitChild? row10569Orientation.signs box10569_5_gram22_run0 0 0 7 8 (108167620769384) false = box10569_5_gram22_left := by decide +kernel

private def box10569_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_5_gram22_run0 0 0 7 8 (108167620769384) true).map Grid.toRows)
private def box10569_5_gram22_right : Option (Grid 12) := box10569_5_gram22_rightRows.map Grid.ofRows
private theorem box10569_5_gram22_right_eq : splitChild? row10569Orientation.signs box10569_5_gram22_run0 0 0 7 8 (108167620769384) true = box10569_5_gram22_right := by decide +kernel

private def box10569_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram22_left.bind (run row10569Orientation.signs 15 0x30414387438181434310403143104381403143b8b3a8a387a89498748174))).map Grid.toRows)
private def box10569_5_gram23_run0 : Option (Grid 12) := box10569_5_gram23_run0Rows.map Grid.ofRows
private theorem box10569_5_gram23_run0_eq : (box10569_5_gram22_left.bind (run row10569Orientation.signs 15 0x30414387438181434310403143104381403143b8b3a8a387a89498748174)) = box10569_5_gram23_run0 := by decide +kernel

private theorem box10569_5_gram23_run : box10569_5_gram22_left.bind (run row10569Orientation.signs 15 0x30414387438181434310403143104381403143b8b3a8a387a89498748174) = box10569_5_gram23_run0 :=
  box10569_5_gram23_run0_eq

def box10569_5_gram23 : Tree 12 := .close 15 0x30414387438181434310403143104381403143b8b3a8a387a89498748174
private theorem box10569_5_gram23_checked : box10569_5_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box10569_5_gram23_run (by decide +kernel)

private def box10569_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_5_gram22_right.bind (run row10569Orientation.signs 23 0x80a5a085a87487a35062a04185b965a860a8a387a8749874a17487a3718386ba85b9a387ba94b98498748174a873))).map Grid.toRows)
private def box10569_5_gram24_run0 : Option (Grid 12) := box10569_5_gram24_run0Rows.map Grid.ofRows
private theorem box10569_5_gram24_run0_eq : (box10569_5_gram22_right.bind (run row10569Orientation.signs 23 0x80a5a085a87487a35062a04185b965a860a8a387a8749874a17487a3718386ba85b9a387ba94b98498748174a873)) = box10569_5_gram24_run0 := by decide +kernel

private theorem box10569_5_gram24_run : box10569_5_gram22_right.bind (run row10569Orientation.signs 23 0x80a5a085a87487a35062a04185b965a860a8a387a8749874a17487a3718386ba85b9a387ba94b98498748174a873) = box10569_5_gram24_run0 :=
  box10569_5_gram24_run0_eq

def box10569_5_gram24 : Tree 12 := .close 23 0x80a5a085a87487a35062a04185b965a860a8a387a8749874a17487a3718386ba85b9a387ba94b98498748174a873
private theorem box10569_5_gram24_checked : box10569_5_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box10569_5_gram24_run (by decide +kernel)

def box10569_5_gram22 : Tree 12 := .split 9 0xba8587a385baba8585baba8598b4ba94b984 7 8 (108167620769384) box10569_5_gram23 box10569_5_gram24
private theorem box10569_5_gram22_checked : box10569_5_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_5_gram22_run box10569_5_gram22_left_eq box10569_5_gram22_right_eq box10569_5_gram23_checked box10569_5_gram24_checked

def box10569_5_gram14 : Tree 12 := .split 2 0x98744310 4 11 (-65738790323292) box10569_5_gram15 box10569_5_gram22
private theorem box10569_5_gram14_checked : box10569_5_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box10569_5_gram14_run box10569_5_gram14_left_eq box10569_5_gram14_right_eq box10569_5_gram15_checked box10569_5_gram22_checked

def box10569_5_gram12 : Tree 12 := .split 6 0x403143804031431040314380 7 8 (80254941049299) box10569_5_gram13 box10569_5_gram14
private theorem box10569_5_gram12_checked : box10569_5_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_5_gram12_run box10569_5_gram12_left_eq box10569_5_gram12_right_eq box10569_5_gram13_checked box10569_5_gram14_checked

def box10569_5_gram0 : Tree 12 := .split 6 0xa041a17421303210a197a083 4 11 (-112494026408898) box10569_5_gram1 box10569_5_gram12
private theorem box10569_5_gram0_checked : box10569_5_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_5_start = true :=
  Tree.checkToFrom_split_eq box10569_5_gram0_run box10569_5_gram0_left_eq box10569_5_gram0_right_eq box10569_5_gram1_checked box10569_5_gram12_checked

def box10569_5 : CoherenceTree 12 := .box box10569_5_gram0

theorem box10569_5_checked : box10569_5.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10569_5_gram0)
    box10569_5_start_eq box10569_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
