module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box06.Bounds

/-! # Gram checks for row 10569 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram0_left.bind (run row10569Orientation.signs 23 0x90a44031438043104031438043104031438043104031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box10569_6_gram1_run0 : Option (Grid 12) := box10569_6_gram1_run0Rows.map Grid.ofRows
private theorem box10569_6_gram1_run0_eq : (box10569_6_gram0_left.bind (run row10569Orientation.signs 23 0x90a44031438043104031438043104031438043104031438043104031438043104031438043104031438040314380)) = box10569_6_gram1_run0 := by decide +kernel

private theorem box10569_6_gram1_run : box10569_6_gram0_left.bind (run row10569Orientation.signs 23 0x90a44031438043104031438043104031438043104031438043104031438043104031438043104031438040314380) = box10569_6_gram1_run0 :=
  box10569_6_gram1_run0_eq

private def box10569_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram1_run0 0 0 7 8 (80688030092858) false).map Grid.toRows)
private def box10569_6_gram1_left : Option (Grid 12) := box10569_6_gram1_leftRows.map Grid.ofRows
private theorem box10569_6_gram1_left_eq : splitChild? row10569Orientation.signs box10569_6_gram1_run0 0 0 7 8 (80688030092858) false = box10569_6_gram1_left := by decide +kernel

private def box10569_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram1_run0 0 0 7 8 (80688030092858) true).map Grid.toRows)
private def box10569_6_gram1_right : Option (Grid 12) := box10569_6_gram1_rightRows.map Grid.ofRows
private theorem box10569_6_gram1_right_eq : splitChild? row10569Orientation.signs box10569_6_gram1_run0 0 0 7 8 (80688030092858) true = box10569_6_gram1_right := by decide +kernel

private def box10569_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram1_left.bind (run row10569Orientation.signs 18 0xb0a6b096ba94b984b08490849874a08140819871b0418031b4a860a8b184a87481748173))).map Grid.toRows)
private def box10569_6_gram2_run0 : Option (Grid 12) := box10569_6_gram2_run0Rows.map Grid.ofRows
private theorem box10569_6_gram2_run0_eq : (box10569_6_gram1_left.bind (run row10569Orientation.signs 18 0xb0a6b096ba94b984b08490849874a08140819871b0418031b4a860a8b184a87481748173)) = box10569_6_gram2_run0 := by decide +kernel

private theorem box10569_6_gram2_run : box10569_6_gram1_left.bind (run row10569Orientation.signs 18 0xb0a6b096ba94b984b08490849874a08140819871b0418031b4a860a8b184a87481748173) = box10569_6_gram2_run0 :=
  box10569_6_gram2_run0_eq

def box10569_6_gram2 : Tree 12 := .close 18 0xb0a6b096ba94b984b08490849874a08140819871b0418031b4a860a8b184a87481748173
private theorem box10569_6_gram2_checked : box10569_6_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram2_run (by decide +kernel)

private def box10569_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram1_right.bind (run row10569Orientation.signs 5 0x87a3a38787a398748174))).map Grid.toRows)
private def box10569_6_gram3_run0 : Option (Grid 12) := box10569_6_gram3_run0Rows.map Grid.ofRows
private theorem box10569_6_gram3_run0_eq : (box10569_6_gram1_right.bind (run row10569Orientation.signs 5 0x87a3a38787a398748174)) = box10569_6_gram3_run0 := by decide +kernel

private theorem box10569_6_gram3_run : box10569_6_gram1_right.bind (run row10569Orientation.signs 5 0x87a3a38787a398748174) = box10569_6_gram3_run0 :=
  box10569_6_gram3_run0_eq

private def box10569_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram3_run0 0 0 4 11 (-159796477886777) false).map Grid.toRows)
private def box10569_6_gram3_left : Option (Grid 12) := box10569_6_gram3_leftRows.map Grid.ofRows
private theorem box10569_6_gram3_left_eq : splitChild? row10569Orientation.signs box10569_6_gram3_run0 0 0 4 11 (-159796477886777) false = box10569_6_gram3_left := by decide +kernel

private def box10569_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram3_run0 0 0 4 11 (-159796477886777) true).map Grid.toRows)
private def box10569_6_gram3_right : Option (Grid 12) := box10569_6_gram3_rightRows.map Grid.ofRows
private theorem box10569_6_gram3_right_eq : splitChild? row10569Orientation.signs box10569_6_gram3_run0 0 0 4 11 (-159796477886777) true = box10569_6_gram3_right := by decide +kernel

private def box10569_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram3_left.bind (run row10569Orientation.signs 8 0x81bab174b74186bab7a4ba94b984b184))).map Grid.toRows)
private def box10569_6_gram4_run0 : Option (Grid 12) := box10569_6_gram4_run0Rows.map Grid.ofRows
private theorem box10569_6_gram4_run0_eq : (box10569_6_gram3_left.bind (run row10569Orientation.signs 8 0x81bab174b74186bab7a4ba94b984b184)) = box10569_6_gram4_run0 := by decide +kernel

private theorem box10569_6_gram4_run : box10569_6_gram3_left.bind (run row10569Orientation.signs 8 0x81bab174b74186bab7a4ba94b984b184) = box10569_6_gram4_run0 :=
  box10569_6_gram4_run0_eq

private def box10569_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram4_run0 0 0 7 8 (108626541267908) false).map Grid.toRows)
private def box10569_6_gram4_left : Option (Grid 12) := box10569_6_gram4_leftRows.map Grid.ofRows
private theorem box10569_6_gram4_left_eq : splitChild? row10569Orientation.signs box10569_6_gram4_run0 0 0 7 8 (108626541267908) false = box10569_6_gram4_left := by decide +kernel

private def box10569_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram4_run0 0 0 7 8 (108626541267908) true).map Grid.toRows)
private def box10569_6_gram4_right : Option (Grid 12) := box10569_6_gram4_rightRows.map Grid.ofRows
private theorem box10569_6_gram4_right_eq : splitChild? row10569Orientation.signs box10569_6_gram4_run0 0 0 7 8 (108626541267908) true = box10569_6_gram4_right := by decide +kernel

private def box10569_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874))).map Grid.toRows)
private def box10569_6_gram5_run0 : Option (Grid 12) := box10569_6_gram5_run0Rows.map Grid.ofRows
private theorem box10569_6_gram5_run0_eq : (box10569_6_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874)) = box10569_6_gram5_run0 := by decide +kernel

private theorem box10569_6_gram5_run : box10569_6_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874) = box10569_6_gram5_run0 :=
  box10569_6_gram5_run0_eq

def box10569_6_gram5 : Tree 12 := .close 4 0xba87ba84b784a874
private theorem box10569_6_gram5_checked : box10569_6_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram5_run (by decide +kernel)

private def box10569_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram4_right.bind (run row10569Orientation.signs 26 0x40b8b4a8b096809690a4a874b9a387a3a0419031403186a086ba43b8b4a8b3a893a860a893a7a38791a4ba849874a1747183a873))).map Grid.toRows)
private def box10569_6_gram6_run0 : Option (Grid 12) := box10569_6_gram6_run0Rows.map Grid.ofRows
private theorem box10569_6_gram6_run0_eq : (box10569_6_gram4_right.bind (run row10569Orientation.signs 26 0x40b8b4a8b096809690a4a874b9a387a3a0419031403186a086ba43b8b4a8b3a893a860a893a7a38791a4ba849874a1747183a873)) = box10569_6_gram6_run0 := by decide +kernel

private theorem box10569_6_gram6_run : box10569_6_gram4_right.bind (run row10569Orientation.signs 26 0x40b8b4a8b096809690a4a874b9a387a3a0419031403186a086ba43b8b4a8b3a893a860a893a7a38791a4ba849874a1747183a873) = box10569_6_gram6_run0 :=
  box10569_6_gram6_run0_eq

def box10569_6_gram6 : Tree 12 := .close 26 0x40b8b4a8b096809690a4a874b9a387a3a0419031403186a086ba43b8b4a8b3a893a860a893a7a38791a4ba849874a1747183a873
private theorem box10569_6_gram6_checked : box10569_6_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box10569_6_gram6_run (by decide +kernel)

def box10569_6_gram4 : Tree 12 := .split 8 0x81bab174b74186bab7a4ba94b984b184 7 8 (108626541267908) box10569_6_gram5 box10569_6_gram6
private theorem box10569_6_gram4_checked : box10569_6_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box10569_6_gram4_run box10569_6_gram4_left_eq box10569_6_gram4_right_eq box10569_6_gram5_checked box10569_6_gram6_checked

private def box10569_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4))).map Grid.toRows)
private def box10569_6_gram7_run0 : Option (Grid 12) := box10569_6_gram7_run0Rows.map Grid.ofRows
private theorem box10569_6_gram7_run0_eq : (box10569_6_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4)) = box10569_6_gram7_run0 := by decide +kernel

private theorem box10569_6_gram7_run : box10569_6_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4) = box10569_6_gram7_run0 :=
  box10569_6_gram7_run0_eq

private def box10569_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram7_run0 0 0 7 8 (108626541267908) false).map Grid.toRows)
private def box10569_6_gram7_left : Option (Grid 12) := box10569_6_gram7_leftRows.map Grid.ofRows
private theorem box10569_6_gram7_left_eq : splitChild? row10569Orientation.signs box10569_6_gram7_run0 0 0 7 8 (108626541267908) false = box10569_6_gram7_left := by decide +kernel

private def box10569_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram7_run0 0 0 7 8 (108626541267908) true).map Grid.toRows)
private def box10569_6_gram7_right : Option (Grid 12) := box10569_6_gram7_rightRows.map Grid.ofRows
private theorem box10569_6_gram7_right_eq : splitChild? row10569Orientation.signs box10569_6_gram7_run0 0 0 7 8 (108626541267908) true = box10569_6_gram7_right := by decide +kernel

private def box10569_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram7_left.bind (run row10569Orientation.signs 28 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b096b295ba94a894b9849874a081b041b9a860a898a7b184a8748174a0747083))).map Grid.toRows)
private def box10569_6_gram8_run0 : Option (Grid 12) := box10569_6_gram8_run0Rows.map Grid.ofRows
private theorem box10569_6_gram8_run0_eq : (box10569_6_gram7_left.bind (run row10569Orientation.signs 28 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b096b295ba94a894b9849874a081b041b9a860a898a7b184a8748174a0747083)) = box10569_6_gram8_run0 := by decide +kernel

private theorem box10569_6_gram8_run : box10569_6_gram7_left.bind (run row10569Orientation.signs 28 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b096b295ba94a894b9849874a081b041b9a860a898a7b184a8748174a0747083) = box10569_6_gram8_run0 :=
  box10569_6_gram8_run0_eq

def box10569_6_gram8 : Tree 12 := .close 28 0xb3212130b120321021b9b9a8b3a8b1a8b0a8a38792b6b296b096b295ba94a894b9849874a081b041b9a860a898a7b184a8748174a0747083
private theorem box10569_6_gram8_checked : box10569_6_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram8_run (by decide +kernel)

private def box10569_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram7_right.bind (run row10569Orientation.signs 32 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7a397a87487a37183403186a0431093a893a7a3974397a8748174a07487a37183708390314031431093a893a7a3974397a874817487a371834031431093a893a7a397a874817487a393a893a7a3974397a87487a3718393a893a7a39793a893a7a397a874817487a3403143a993a893a7a387a87487a37183a38798748174a873))).map Grid.toRows)
private def box10569_6_gram9_run0 : Option (Grid 12) := box10569_6_gram9_run0Rows.map Grid.ofRows
private theorem box10569_6_gram9_run0_eq : (box10569_6_gram7_right.bind (run row10569Orientation.signs 32 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7a397a87487a37183403186a0431093a893a7a3974397a8748174a07487a37183708390314031431093a893a7a3974397a874817487a371834031431093a893a7a397a874817487a393a893a7a3974397a87487a3718393a893a7a39793a893a7a397a874817487a3403143a993a893a7a387a87487a37183a38798748174a873)) = box10569_6_gram9_run0 := by decide +kernel

private def box10569_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram9_run0.bind (run row10569Orientation.signs 32 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7a397a87487a37183403186a0431093a893a7a3974397a8748174a07487a37183708390314031431093a893a7a3974397a874817487a371834031431093a893a7))).map Grid.toRows)
private def box10569_6_gram9_run32 : Option (Grid 12) := box10569_6_gram9_run32Rows.map Grid.ofRows
private theorem box10569_6_gram9_run32_eq : (box10569_6_gram9_run0.bind (run row10569Orientation.signs 32 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7a397a87487a37183403186a0431093a893a7a3974397a8748174a07487a37183708390314031431093a893a7a3974397a874817487a371834031431093a893a7)) = box10569_6_gram9_run32 := by decide +kernel

private def box10569_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram9_run32.bind (run row10569Orientation.signs 28 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7))).map Grid.toRows)
private def box10569_6_gram9_run64 : Option (Grid 12) := box10569_6_gram9_run64Rows.map Grid.ofRows
private theorem box10569_6_gram9_run64_eq : (box10569_6_gram9_run32.bind (run row10569Orientation.signs 28 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7)) = box10569_6_gram9_run64 := by decide +kernel

private theorem box10569_6_gram9_run : box10569_6_gram7_right.bind (run row10569Orientation.signs 92 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7a397a87487a37183403186a0431093a893a7a3974397a8748174a07487a37183708390314031431093a893a7a3974397a874817487a371834031431093a893a7a397a874817487a393a893a7a3974397a87487a3718393a893a7a39793a893a7a397a874817487a3403143a993a893a7a387a87487a37183a38798748174a873) = box10569_6_gram9_run64 :=
  run_from_eq row10569Orientation.signs 32 60 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7a397a87487a37183403186a0431093a893a7a3974397a8748174a07487a37183708390314031431093a893a7a3974397a874817487a371834031431093a893a7a397a874817487a393a893a7a3974397a87487a3718393a893a7a39793a893a7a397a874817487a3403143a993a893a7a387a87487a37183a38798748174a873 box10569_6_gram9_run0_eq (run_from_eq row10569Orientation.signs 32 28 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7a397a87487a37183403186a0431093a893a7a3974397a8748174a07487a37183708390314031431093a893a7a3974397a874817487a371834031431093a893a7 box10569_6_gram9_run32_eq (box10569_6_gram9_run64_eq))

private def box10569_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram9_run64 0 0 4 11 (-136507749586644) false).map Grid.toRows)
private def box10569_6_gram9_left : Option (Grid 12) := box10569_6_gram9_leftRows.map Grid.ofRows
private theorem box10569_6_gram9_left_eq : splitChild? row10569Orientation.signs box10569_6_gram9_run64 0 0 4 11 (-136507749586644) false = box10569_6_gram9_left := by decide +kernel

private def box10569_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram9_run64 0 0 4 11 (-136507749586644) true).map Grid.toRows)
private def box10569_6_gram9_right : Option (Grid 12) := box10569_6_gram9_rightRows.map Grid.ofRows
private theorem box10569_6_gram9_right_eq : splitChild? row10569Orientation.signs box10569_6_gram9_run64 0 0 4 11 (-136507749586644) true = box10569_6_gram9_right := by decide +kernel

private def box10569_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram9_left.bind (run row10569Orientation.signs 6 0x40b8b09690a4b98498a3a041))).map Grid.toRows)
private def box10569_6_gram10_run0 : Option (Grid 12) := box10569_6_gram10_run0Rows.map Grid.ofRows
private theorem box10569_6_gram10_run0_eq : (box10569_6_gram9_left.bind (run row10569Orientation.signs 6 0x40b8b09690a4b98498a3a041)) = box10569_6_gram10_run0 := by decide +kernel

private theorem box10569_6_gram10_run : box10569_6_gram9_left.bind (run row10569Orientation.signs 6 0x40b8b09690a4b98498a3a041) = box10569_6_gram10_run0 :=
  box10569_6_gram10_run0_eq

def box10569_6_gram10 : Tree 12 := .close 6 0x40b8b09690a4b98498a3a041
private theorem box10569_6_gram10_checked : box10569_6_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram10_run (by decide +kernel)

private def box10569_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram9_right.bind (run row10569Orientation.signs 32 0x40b8b062b2a1a280823021308296a295b184a874a07498a387a3b2a380a37083a041403132909230431086bab3a860a893a7a3974397a29586b490a4ba94b984a874a17498a387a37183a0419031403192304310))).map Grid.toRows)
private def box10569_6_gram11_run0 : Option (Grid 12) := box10569_6_gram11_run0Rows.map Grid.ofRows
private theorem box10569_6_gram11_run0_eq : (box10569_6_gram9_right.bind (run row10569Orientation.signs 32 0x40b8b062b2a1a280823021308296a295b184a874a07498a387a3b2a380a37083a041403132909230431086bab3a860a893a7a3974397a29586b490a4ba94b984a874a17498a387a37183a0419031403192304310)) = box10569_6_gram11_run0 := by decide +kernel

private def box10569_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram11_run0.bind (run row10569Orientation.signs 10 0x40b8b062b2a1a280823021308296a295b184a874))).map Grid.toRows)
private def box10569_6_gram11_run32 : Option (Grid 12) := box10569_6_gram11_run32Rows.map Grid.ofRows
private theorem box10569_6_gram11_run32_eq : (box10569_6_gram11_run0.bind (run row10569Orientation.signs 10 0x40b8b062b2a1a280823021308296a295b184a874)) = box10569_6_gram11_run32 := by decide +kernel

private theorem box10569_6_gram11_run : box10569_6_gram9_right.bind (run row10569Orientation.signs 42 0x40b8b062b2a1a280823021308296a295b184a874a07498a387a3b2a380a37083a041403132909230431086bab3a860a893a7a3974397a29586b490a4ba94b984a874a17498a387a37183a0419031403192304310) = box10569_6_gram11_run32 :=
  run_from_eq row10569Orientation.signs 32 10 0x40b8b062b2a1a280823021308296a295b184a874a07498a387a3b2a380a37083a041403132909230431086bab3a860a893a7a3974397a29586b490a4ba94b984a874a17498a387a37183a0419031403192304310 box10569_6_gram11_run0_eq (box10569_6_gram11_run32_eq)

def box10569_6_gram11 : Tree 12 := .close 42 0x40b8b062b2a1a280823021308296a295b184a874a07498a387a3b2a380a37083a041403132909230431086bab3a860a893a7a3974397a29586b490a4ba94b984a874a17498a387a37183a0419031403192304310
private theorem box10569_6_gram11_checked : box10569_6_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box10569_6_gram11_run (by decide +kernel)

def box10569_6_gram9 : Tree 12 := .split 92 0x64b893a860a893a7a397439791a4a874a174817487a371834031431093a893a7a3974397a874817487a393a893a7a397a87487a393a893a7a397a87487a37183403186a0431093a893a7a3974397a8748174a07487a37183708390314031431093a893a7a3974397a874817487a371834031431093a893a7a397a874817487a393a893a7a3974397a87487a3718393a893a7a39793a893a7a397a874817487a3403143a993a893a7a387a87487a37183a38798748174a873 4 11 (-136507749586644) box10569_6_gram10 box10569_6_gram11
private theorem box10569_6_gram9_checked : box10569_6_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_6_gram9_run box10569_6_gram9_left_eq box10569_6_gram9_right_eq box10569_6_gram10_checked box10569_6_gram11_checked

def box10569_6_gram7 : Tree 12 := .split 2 0xb174b7a4 7 8 (108626541267908) box10569_6_gram8 box10569_6_gram9
private theorem box10569_6_gram7_checked : box10569_6_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_6_gram7_run box10569_6_gram7_left_eq box10569_6_gram7_right_eq box10569_6_gram8_checked box10569_6_gram9_checked

def box10569_6_gram3 : Tree 12 := .split 5 0x87a3a38787a398748174 4 11 (-159796477886777) box10569_6_gram4 box10569_6_gram7
private theorem box10569_6_gram3_checked : box10569_6_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_6_gram3_run box10569_6_gram3_left_eq box10569_6_gram3_right_eq box10569_6_gram4_checked box10569_6_gram7_checked

def box10569_6_gram1 : Tree 12 := .split 23 0x90a44031438043104031438043104031438043104031438043104031438043104031438043104031438040314380 7 8 (80688030092858) box10569_6_gram2 box10569_6_gram3
theorem box10569_6_gram1_checked : box10569_6_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_6_gram1_run box10569_6_gram1_left_eq box10569_6_gram1_right_eq box10569_6_gram2_checked box10569_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
