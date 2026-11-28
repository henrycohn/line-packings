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
private def box10569_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram0_right.bind (run row10569Orientation.signs 17 0x43104031438043104031438043104031438043104031438040314380431040314380))).map Grid.toRows)
private def box10569_6_gram12_run0 : Option (Grid 12) := box10569_6_gram12_run0Rows.map Grid.ofRows
private theorem box10569_6_gram12_run0_eq : (box10569_6_gram0_right.bind (run row10569Orientation.signs 17 0x43104031438043104031438043104031438043104031438040314380431040314380)) = box10569_6_gram12_run0 := by decide +kernel

private theorem box10569_6_gram12_run : box10569_6_gram0_right.bind (run row10569Orientation.signs 17 0x43104031438043104031438043104031438043104031438040314380431040314380) = box10569_6_gram12_run0 :=
  box10569_6_gram12_run0_eq

private def box10569_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram12_run0 0 0 7 8 (80688030092858) false).map Grid.toRows)
private def box10569_6_gram12_left : Option (Grid 12) := box10569_6_gram12_leftRows.map Grid.ofRows
private theorem box10569_6_gram12_left_eq : splitChild? row10569Orientation.signs box10569_6_gram12_run0 0 0 7 8 (80688030092858) false = box10569_6_gram12_left := by decide +kernel

private def box10569_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram12_run0 0 0 7 8 (80688030092858) true).map Grid.toRows)
private def box10569_6_gram12_right : Option (Grid 12) := box10569_6_gram12_rightRows.map Grid.ofRows
private theorem box10569_6_gram12_right_eq : splitChild? row10569Orientation.signs box10569_6_gram12_run0 0 0 7 8 (80688030092858) true = box10569_6_gram12_right := by decide +kernel

private def box10569_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173))).map Grid.toRows)
private def box10569_6_gram13_run0 : Option (Grid 12) := box10569_6_gram13_run0Rows.map Grid.ofRows
private theorem box10569_6_gram13_run0_eq : (box10569_6_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173)) = box10569_6_gram13_run0 := by decide +kernel

private theorem box10569_6_gram13_run : box10569_6_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173) = box10569_6_gram13_run0 :=
  box10569_6_gram13_run0_eq

def box10569_6_gram13 : Tree 12 := .close 4 0x3041438181748173
private theorem box10569_6_gram13_checked : box10569_6_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram13_run (by decide +kernel)

private def box10569_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram12_right.bind (run row10569Orientation.signs 1 0x9874))).map Grid.toRows)
private def box10569_6_gram14_run0 : Option (Grid 12) := box10569_6_gram14_run0Rows.map Grid.ofRows
private theorem box10569_6_gram14_run0_eq : (box10569_6_gram12_right.bind (run row10569Orientation.signs 1 0x9874)) = box10569_6_gram14_run0 := by decide +kernel

private theorem box10569_6_gram14_run : box10569_6_gram12_right.bind (run row10569Orientation.signs 1 0x9874) = box10569_6_gram14_run0 :=
  box10569_6_gram14_run0_eq

private def box10569_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram14_run0 0 0 4 11 (-66641564686245) false).map Grid.toRows)
private def box10569_6_gram14_left : Option (Grid 12) := box10569_6_gram14_leftRows.map Grid.ofRows
private theorem box10569_6_gram14_left_eq : splitChild? row10569Orientation.signs box10569_6_gram14_run0 0 0 4 11 (-66641564686245) false = box10569_6_gram14_left := by decide +kernel

private def box10569_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram14_run0 0 0 4 11 (-66641564686245) true).map Grid.toRows)
private def box10569_6_gram14_right : Option (Grid 12) := box10569_6_gram14_rightRows.map Grid.ofRows
private theorem box10569_6_gram14_right_eq : splitChild? row10569Orientation.signs box10569_6_gram14_run0 0 0 4 11 (-66641564686245) true = box10569_6_gram14_right := by decide +kernel

private theorem box10569_6_gram15_run : box10569_6_gram14_left.bind (run row10569Orientation.signs 0 0x0) = box10569_6_gram14_left :=
  run_from_zero row10569Orientation.signs 0 box10569_6_gram14_left

private def box10569_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram14_left 0 0 7 8 (108626541267908) false).map Grid.toRows)
private def box10569_6_gram15_left : Option (Grid 12) := box10569_6_gram15_leftRows.map Grid.ofRows
private theorem box10569_6_gram15_left_eq : splitChild? row10569Orientation.signs box10569_6_gram14_left 0 0 7 8 (108626541267908) false = box10569_6_gram15_left := by decide +kernel

private def box10569_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram14_left 0 0 7 8 (108626541267908) true).map Grid.toRows)
private def box10569_6_gram15_right : Option (Grid 12) := box10569_6_gram15_rightRows.map Grid.ofRows
private theorem box10569_6_gram15_right_eq : splitChild? row10569Orientation.signs box10569_6_gram14_left 0 0 7 8 (108626541267908) true = box10569_6_gram15_right := by decide +kernel

private def box10569_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram15_left.bind (run row10569Orientation.signs 12 0xb073b7a8b3a8ba94b984987460a898a7a387a87481747083))).map Grid.toRows)
private def box10569_6_gram16_run0 : Option (Grid 12) := box10569_6_gram16_run0Rows.map Grid.ofRows
private theorem box10569_6_gram16_run0_eq : (box10569_6_gram15_left.bind (run row10569Orientation.signs 12 0xb073b7a8b3a8ba94b984987460a898a7a387a87481747083)) = box10569_6_gram16_run0 := by decide +kernel

private theorem box10569_6_gram16_run : box10569_6_gram15_left.bind (run row10569Orientation.signs 12 0xb073b7a8b3a8ba94b984987460a898a7a387a87481747083) = box10569_6_gram16_run0 :=
  box10569_6_gram16_run0_eq

private def box10569_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram16_run0 0 0 4 11 (-89930292986378) false).map Grid.toRows)
private def box10569_6_gram16_left : Option (Grid 12) := box10569_6_gram16_leftRows.map Grid.ofRows
private theorem box10569_6_gram16_left_eq : splitChild? row10569Orientation.signs box10569_6_gram16_run0 0 0 4 11 (-89930292986378) false = box10569_6_gram16_left := by decide +kernel

private def box10569_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram16_run0 0 0 4 11 (-89930292986378) true).map Grid.toRows)
private def box10569_6_gram16_right : Option (Grid 12) := box10569_6_gram16_rightRows.map Grid.ofRows
private theorem box10569_6_gram16_right_eq : splitChild? row10569Orientation.signs box10569_6_gram16_run0 0 0 4 11 (-89930292986378) true = box10569_6_gram16_right := by decide +kernel

private def box10569_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram16_left.bind (run row10569Orientation.signs 19 0xb09660b490a49084a0b3b062b291403164b943b8b3a8b0a892b6b296b29590a4ba94b984b184))).map Grid.toRows)
private def box10569_6_gram17_run0 : Option (Grid 12) := box10569_6_gram17_run0Rows.map Grid.ofRows
private theorem box10569_6_gram17_run0_eq : (box10569_6_gram16_left.bind (run row10569Orientation.signs 19 0xb09660b490a49084a0b3b062b291403164b943b8b3a8b0a892b6b296b29590a4ba94b984b184)) = box10569_6_gram17_run0 := by decide +kernel

private theorem box10569_6_gram17_run : box10569_6_gram16_left.bind (run row10569Orientation.signs 19 0xb09660b490a49084a0b3b062b291403164b943b8b3a8b0a892b6b296b29590a4ba94b984b184) = box10569_6_gram17_run0 :=
  box10569_6_gram17_run0_eq

def box10569_6_gram17 : Tree 12 := .close 19 0xb09660b490a49084a0b3b062b291403164b943b8b3a8b0a892b6b296b29590a4ba94b984b184
private theorem box10569_6_gram17_checked : box10569_6_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram17_run (by decide +kernel)

private theorem box10569_6_gram18_run : box10569_6_gram16_right.bind (run row10569Orientation.signs 0 0x0) = box10569_6_gram16_right :=
  run_from_zero row10569Orientation.signs 0 box10569_6_gram16_right

private def box10569_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram16_right 0 0 7 8 (94657285680383) false).map Grid.toRows)
private def box10569_6_gram18_left : Option (Grid 12) := box10569_6_gram18_leftRows.map Grid.ofRows
private theorem box10569_6_gram18_left_eq : splitChild? row10569Orientation.signs box10569_6_gram16_right 0 0 7 8 (94657285680383) false = box10569_6_gram18_left := by decide +kernel

private def box10569_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram16_right 0 0 7 8 (94657285680383) true).map Grid.toRows)
private def box10569_6_gram18_right : Option (Grid 12) := box10569_6_gram18_rightRows.map Grid.ofRows
private theorem box10569_6_gram18_right_eq : splitChild? row10569Orientation.signs box10569_6_gram16_right 0 0 7 8 (94657285680383) true = box10569_6_gram18_right := by decide +kernel

private def box10569_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram18_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_6_gram19_run0 : Option (Grid 12) := box10569_6_gram19_run0Rows.map Grid.ofRows
private theorem box10569_6_gram19_run0_eq : (box10569_6_gram18_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_6_gram19_run0 := by decide +kernel

private theorem box10569_6_gram19_run : box10569_6_gram18_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_6_gram19_run0 :=
  box10569_6_gram19_run0_eq

def box10569_6_gram19 : Tree 12 := .close 2 0x30414387
private theorem box10569_6_gram19_checked : box10569_6_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram19_run (by decide +kernel)

private def box10569_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram18_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_6_gram20_run0 : Option (Grid 12) := box10569_6_gram20_run0Rows.map Grid.ofRows
private theorem box10569_6_gram20_run0_eq : (box10569_6_gram18_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_6_gram20_run0 := by decide +kernel

private theorem box10569_6_gram20_run : box10569_6_gram18_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_6_gram20_run0 :=
  box10569_6_gram20_run0_eq

def box10569_6_gram20 : Tree 12 := .close 2 0x30414387
private theorem box10569_6_gram20_checked : box10569_6_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box10569_6_gram20_run (by decide +kernel)

def box10569_6_gram18 : Tree 12 := .split 0 0x0 7 8 (94657285680383) box10569_6_gram19 box10569_6_gram20
private theorem box10569_6_gram18_checked : box10569_6_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box10569_6_gram18_run box10569_6_gram18_left_eq box10569_6_gram18_right_eq box10569_6_gram19_checked box10569_6_gram20_checked

def box10569_6_gram16 : Tree 12 := .split 12 0xb073b7a8b3a8ba94b984987460a898a7a387a87481747083 4 11 (-89930292986378) box10569_6_gram17 box10569_6_gram18
private theorem box10569_6_gram16_checked : box10569_6_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box10569_6_gram16_run box10569_6_gram16_left_eq box10569_6_gram16_right_eq box10569_6_gram17_checked box10569_6_gram18_checked

private def box10569_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram15_right.bind (run row10569Orientation.signs 32 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a37183403193a893a7a3974397431093a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397b0a6403193a870a860a893a7a3974397a87487a3a04193a893a7a387a874a174817487a37183a387817487a386a0632060a8a387b9849874a873))).map Grid.toRows)
private def box10569_6_gram21_run0 : Option (Grid 12) := box10569_6_gram21_run0Rows.map Grid.ofRows
private theorem box10569_6_gram21_run0_eq : (box10569_6_gram15_right.bind (run row10569Orientation.signs 32 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a37183403193a893a7a3974397431093a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397b0a6403193a870a860a893a7a3974397a87487a3a04193a893a7a387a874a174817487a37183a387817487a386a0632060a8a387b9849874a873)) = box10569_6_gram21_run0 := by decide +kernel

private def box10569_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram21_run0.bind (run row10569Orientation.signs 32 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a37183403193a893a7a3974397431093a893a7a397a874817487a371834031431093a893a7a3974397))).map Grid.toRows)
private def box10569_6_gram21_run32 : Option (Grid 12) := box10569_6_gram21_run32Rows.map Grid.ofRows
private theorem box10569_6_gram21_run32_eq : (box10569_6_gram21_run0.bind (run row10569Orientation.signs 32 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a37183403193a893a7a3974397431093a893a7a397a874817487a371834031431093a893a7a3974397)) = box10569_6_gram21_run32 := by decide +kernel

private def box10569_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram21_run32.bind (run row10569Orientation.signs 31 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874))).map Grid.toRows)
private def box10569_6_gram21_run64 : Option (Grid 12) := box10569_6_gram21_run64Rows.map Grid.ofRows
private theorem box10569_6_gram21_run64_eq : (box10569_6_gram21_run32.bind (run row10569Orientation.signs 31 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874)) = box10569_6_gram21_run64 := by decide +kernel

private theorem box10569_6_gram21_run : box10569_6_gram15_right.bind (run row10569Orientation.signs 95 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a37183403193a893a7a3974397431093a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397b0a6403193a870a860a893a7a3974397a87487a3a04193a893a7a387a874a174817487a37183a387817487a386a0632060a8a387b9849874a873) = box10569_6_gram21_run64 :=
  run_from_eq row10569Orientation.signs 32 63 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a37183403193a893a7a3974397431093a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397b0a6403193a870a860a893a7a3974397a87487a3a04193a893a7a387a874a174817487a37183a387817487a386a0632060a8a387b9849874a873 box10569_6_gram21_run0_eq (run_from_eq row10569Orientation.signs 32 31 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a37183403193a893a7a3974397431093a893a7a397a874817487a371834031431093a893a7a3974397 box10569_6_gram21_run32_eq (box10569_6_gram21_run64_eq))

private def box10569_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram21_run64 0 0 4 11 (-89930292986378) false).map Grid.toRows)
private def box10569_6_gram21_left : Option (Grid 12) := box10569_6_gram21_leftRows.map Grid.ofRows
private theorem box10569_6_gram21_left_eq : splitChild? row10569Orientation.signs box10569_6_gram21_run64 0 0 4 11 (-89930292986378) false = box10569_6_gram21_left := by decide +kernel

private def box10569_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram21_run64 0 0 4 11 (-89930292986378) true).map Grid.toRows)
private def box10569_6_gram21_right : Option (Grid 12) := box10569_6_gram21_rightRows.map Grid.ofRows
private theorem box10569_6_gram21_right_eq : splitChild? row10569Orientation.signs box10569_6_gram21_run64 0 0 4 11 (-89930292986378) true = box10569_6_gram21_right := by decide +kernel

private def box10569_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram21_left.bind (run row10569Orientation.signs 11 0x93a893a7a397439790a4a874a17487a3903140314310))).map Grid.toRows)
private def box10569_6_gram22_run0 : Option (Grid 12) := box10569_6_gram22_run0Rows.map Grid.ofRows
private theorem box10569_6_gram22_run0_eq : (box10569_6_gram21_left.bind (run row10569Orientation.signs 11 0x93a893a7a397439790a4a874a17487a3903140314310)) = box10569_6_gram22_run0 := by decide +kernel

private theorem box10569_6_gram22_run : box10569_6_gram21_left.bind (run row10569Orientation.signs 11 0x93a893a7a397439790a4a874a17487a3903140314310) = box10569_6_gram22_run0 :=
  box10569_6_gram22_run0_eq

private def box10569_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram22_run0 0 0 4 11 (-101574657136445) false).map Grid.toRows)
private def box10569_6_gram22_left : Option (Grid 12) := box10569_6_gram22_leftRows.map Grid.ofRows
private theorem box10569_6_gram22_left_eq : splitChild? row10569Orientation.signs box10569_6_gram22_run0 0 0 4 11 (-101574657136445) false = box10569_6_gram22_left := by decide +kernel

private def box10569_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram22_run0 0 0 4 11 (-101574657136445) true).map Grid.toRows)
private def box10569_6_gram22_right : Option (Grid 12) := box10569_6_gram22_rightRows.map Grid.ofRows
private theorem box10569_6_gram22_right_eq : splitChild? row10569Orientation.signs box10569_6_gram22_run0 0 0 4 11 (-101574657136445) true = box10569_6_gram22_right := by decide +kernel

private def box10569_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram22_left.bind (run row10569Orientation.signs 21 0x321032ba21b9b3a8a2b692b6b296ba74b97492b1b271729021307296b78470837043b74132909230b184))).map Grid.toRows)
private def box10569_6_gram23_run0 : Option (Grid 12) := box10569_6_gram23_run0Rows.map Grid.ofRows
private theorem box10569_6_gram23_run0_eq : (box10569_6_gram22_left.bind (run row10569Orientation.signs 21 0x321032ba21b9b3a8a2b692b6b296ba74b97492b1b271729021307296b78470837043b74132909230b184)) = box10569_6_gram23_run0 := by decide +kernel

private theorem box10569_6_gram23_run : box10569_6_gram22_left.bind (run row10569Orientation.signs 21 0x321032ba21b9b3a8a2b692b6b296ba74b97492b1b271729021307296b78470837043b74132909230b184) = box10569_6_gram23_run0 :=
  box10569_6_gram23_run0_eq

def box10569_6_gram23 : Tree 12 := .close 21 0x321032ba21b9b3a8a2b692b6b296ba74b97492b1b271729021307296b78470837043b74132909230b184
private theorem box10569_6_gram23_checked : box10569_6_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram23_run (by decide +kernel)

private def box10569_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram22_right.bind (run row10569Orientation.signs 32 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b06292b1b2a1b271a04190314031729032902130431093a860a893a7a3974397b387a29590a4b784b184a874a1748174a07487a380a37183704392b1b741a0419031403186a03290923072302130431093a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a1748174a07487a371837083a04190314031329092304310))).map Grid.toRows)
private def box10569_6_gram24_run0 : Option (Grid 12) := box10569_6_gram24_run0Rows.map Grid.ofRows
private theorem box10569_6_gram24_run0_eq : (box10569_6_gram22_right.bind (run row10569Orientation.signs 32 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b06292b1b2a1b271a04190314031729032902130431093a860a893a7a3974397b387a29590a4b784b184a874a1748174a07487a380a37183704392b1b741a0419031403186a03290923072302130431093a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a1748174a07487a371837083a04190314031329092304310)) = box10569_6_gram24_run0 := by decide +kernel

private def box10569_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram24_run0.bind (run row10569Orientation.signs 32 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b06292b1b2a1b271a04190314031729032902130431093a860a893a7a3974397b387a29590a4b784b184a874a1748174a07487a380a37183704392b1b741a0419031))).map Grid.toRows)
private def box10569_6_gram24_run32 : Option (Grid 12) := box10569_6_gram24_run32Rows.map Grid.ofRows
private theorem box10569_6_gram24_run32_eq : (box10569_6_gram24_run0.bind (run row10569Orientation.signs 32 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b06292b1b2a1b271a04190314031729032902130431093a860a893a7a3974397b387a29590a4b784b184a874a1748174a07487a380a37183704392b1b741a0419031)) = box10569_6_gram24_run32 := by decide +kernel

private def box10569_6_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram24_run32.bind (run row10569Orientation.signs 14 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b062))).map Grid.toRows)
private def box10569_6_gram24_run64 : Option (Grid 12) := box10569_6_gram24_run64Rows.map Grid.ofRows
private theorem box10569_6_gram24_run64_eq : (box10569_6_gram24_run32.bind (run row10569Orientation.signs 14 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b062)) = box10569_6_gram24_run64 := by decide +kernel

private theorem box10569_6_gram24_run : box10569_6_gram22_right.bind (run row10569Orientation.signs 78 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b06292b1b2a1b271a04190314031729032902130431093a860a893a7a3974397b387a29590a4b784b184a874a1748174a07487a380a37183704392b1b741a0419031403186a03290923072302130431093a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a1748174a07487a371837083a04190314031329092304310) = box10569_6_gram24_run64 :=
  run_from_eq row10569Orientation.signs 32 46 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b06292b1b2a1b271a04190314031729032902130431093a860a893a7a3974397b387a29590a4b784b184a874a1748174a07487a380a37183704392b1b741a0419031403186a03290923072302130431093a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a1748174a07487a371837083a04190314031329092304310 box10569_6_gram24_run0_eq (run_from_eq row10569Orientation.signs 32 14 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b06292b1b2a1b271a04190314031729032902130431093a860a893a7a3974397b387a29590a4b784b184a874a1748174a07487a380a37183704392b1b741a0419031 box10569_6_gram24_run32_eq (box10569_6_gram24_run64_eq))

def box10569_6_gram24 : Tree 12 := .close 78 0xb120b21021b992b6b296b096b1a560b490a4ba94b084b974b2a3b06292b1b2a1b271a04190314031729032902130431093a860a893a7a3974397b387a29590a4b784b184a874a1748174a07487a380a37183704392b1b741a0419031403186a03290923072302130431093a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a1748174a07487a371837083a04190314031329092304310
private theorem box10569_6_gram24_checked : box10569_6_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box10569_6_gram24_run (by decide +kernel)

def box10569_6_gram22 : Tree 12 := .split 11 0x93a893a7a397439790a4a874a17487a3903140314310 4 11 (-101574657136445) box10569_6_gram23 box10569_6_gram24
private theorem box10569_6_gram22_checked : box10569_6_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box10569_6_gram22_run box10569_6_gram22_left_eq box10569_6_gram22_right_eq box10569_6_gram23_checked box10569_6_gram24_checked

private def box10569_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram21_right.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a380a371837083827392b1a04190314031729032902130431085ba93a893a7a39743977296b1a5b295a295ba8590a4b184a874a174817487a371837083704392b1b791a04190314031329092302130431086ba85ba93a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a174817487a3718390314031329092304310))).map Grid.toRows)
private def box10569_6_gram25_run0 : Option (Grid 12) := box10569_6_gram25_run0Rows.map Grid.ofRows
private theorem box10569_6_gram25_run0_eq : (box10569_6_gram21_right.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a380a371837083827392b1a04190314031729032902130431085ba93a893a7a39743977296b1a5b295a295ba8590a4b184a874a174817487a371837083704392b1b791a04190314031329092302130431086ba85ba93a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a174817487a3718390314031329092304310)) = box10569_6_gram25_run0 := by decide +kernel

private def box10569_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram25_run0.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a380a371837083827392b1a04190314031729032902130431085ba93a893a7a39743977296b1a5b295a295ba8590a4b184a874a174817487a371837083704392b1))).map Grid.toRows)
private def box10569_6_gram25_run32 : Option (Grid 12) := box10569_6_gram25_run32Rows.map Grid.ofRows
private theorem box10569_6_gram25_run32_eq : (box10569_6_gram25_run0.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a380a371837083827392b1a04190314031729032902130431085ba93a893a7a39743977296b1a5b295a295ba8590a4b184a874a174817487a371837083704392b1)) = box10569_6_gram25_run32 := by decide +kernel

private def box10569_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram25_run32.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a3))).map Grid.toRows)
private def box10569_6_gram25_run64 : Option (Grid 12) := box10569_6_gram25_run64Rows.map Grid.ofRows
private theorem box10569_6_gram25_run64_eq : (box10569_6_gram25_run32.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a3)) = box10569_6_gram25_run64 := by decide +kernel

private def box10569_6_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram25_run64.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a8))).map Grid.toRows)
private def box10569_6_gram25_run96 : Option (Grid 12) := box10569_6_gram25_run96Rows.map Grid.ofRows
private theorem box10569_6_gram25_run96_eq : (box10569_6_gram25_run64.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a8)) = box10569_6_gram25_run96 := by decide +kernel

private def box10569_6_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram25_run96.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1))).map Grid.toRows)
private def box10569_6_gram25_run128 : Option (Grid 12) := box10569_6_gram25_run128Rows.map Grid.ofRows
private theorem box10569_6_gram25_run128_eq : (box10569_6_gram25_run96.bind (run row10569Orientation.signs 32 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1)) = box10569_6_gram25_run128 := by decide +kernel

private def box10569_6_gram25_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram25_run128.bind (run row10569Orientation.signs 6 0x60b260a26092b04292b142b0))).map Grid.toRows)
private def box10569_6_gram25_run160 : Option (Grid 12) := box10569_6_gram25_run160Rows.map Grid.ofRows
private theorem box10569_6_gram25_run160_eq : (box10569_6_gram25_run128.bind (run row10569Orientation.signs 6 0x60b260a26092b04292b142b0)) = box10569_6_gram25_run160 := by decide +kernel

private theorem box10569_6_gram25_run : box10569_6_gram21_right.bind (run row10569Orientation.signs 166 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a380a371837083827392b1a04190314031729032902130431085ba93a893a7a39743977296b1a5b295a295ba8590a4b184a874a174817487a371837083704392b1b791a04190314031329092302130431086ba85ba93a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a174817487a3718390314031329092304310) = box10569_6_gram25_run160 :=
  run_from_eq row10569Orientation.signs 32 134 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a380a371837083827392b1a04190314031729032902130431085ba93a893a7a39743977296b1a5b295a295ba8590a4b184a874a174817487a371837083704392b1b791a04190314031329092302130431086ba85ba93a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a174817487a3718390314031329092304310 box10569_6_gram25_run0_eq (run_from_eq row10569Orientation.signs 32 102 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a380a371837083827392b1a04190314031729032902130431085ba93a893a7a39743977296b1a5b295a295ba8590a4b184a874a174817487a371837083704392b1 box10569_6_gram25_run32_eq (run_from_eq row10569Orientation.signs 32 70 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a3 box10569_6_gram25_run64_eq (run_from_eq row10569Orientation.signs 32 38 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a8 box10569_6_gram25_run96_eq (run_from_eq row10569Orientation.signs 32 6 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1 box10569_6_gram25_run128_eq (box10569_6_gram25_run160_eq)))))

def box10569_6_gram25 : Tree 12 := .close 166 0x60b260a26092b04292b142b0b2402130b42060a892b642b632a6a2b5b084a07480a3b06242714031b2a063907240324021306420431060a8a397439742b67296a2b5b084a0747083b06292b1b2714271a041403132902130431093a863a872a860a893a7a397439790a4b784b184a874a1748174a07487a380a3718370839031403182a042a03290431093a893a7a3974397a2b5b1a5ba8590a4b271a041903140312130431085b993a872a882a03290b1a5a295ba8591a490a4b784b184a874a1748174a07498a387a382a380a371837083827392b1a04190314031729032902130431085ba93a893a7a39743977296b1a5b295a295ba8590a4b184a874a174817487a371837083704392b1b791a04190314031329092302130431086ba85ba93a893a7a3974397b2a6b1a591a451a490a4ba94b984b184a874a174817487a3718390314031329092304310
private theorem box10569_6_gram25_checked : box10569_6_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box10569_6_gram25_run (by decide +kernel)

def box10569_6_gram21 : Tree 12 := .split 95 0x93a893a7a397439790a4a874817487a37183a04190314031431093a893a7a397439791a490a4a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a3974397a874817487a37183403193a893a7a3974397431093a893a7a397a874817487a371834031431093a893a7a397439793a893a7a397b0a6403193a870a860a893a7a3974397a87487a3a04193a893a7a387a874a174817487a37183a387817487a386a0632060a8a387b9849874a873 4 11 (-89930292986378) box10569_6_gram22 box10569_6_gram25
private theorem box10569_6_gram21_checked : box10569_6_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box10569_6_gram21_run box10569_6_gram21_left_eq box10569_6_gram21_right_eq box10569_6_gram22_checked box10569_6_gram25_checked

def box10569_6_gram15 : Tree 12 := .split 0 0x0 7 8 (108626541267908) box10569_6_gram16 box10569_6_gram21
private theorem box10569_6_gram15_checked : box10569_6_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box10569_6_gram15_run box10569_6_gram15_left_eq box10569_6_gram15_right_eq box10569_6_gram16_checked box10569_6_gram21_checked

private def box10569_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram14_right.bind (run row10569Orientation.signs 18 0x87a3a38787a3a38787a3a387ba8585ba60a8ba85a89486bab2a698b4ba94b794b984b184))).map Grid.toRows)
private def box10569_6_gram26_run0 : Option (Grid 12) := box10569_6_gram26_run0Rows.map Grid.ofRows
private theorem box10569_6_gram26_run0_eq : (box10569_6_gram14_right.bind (run row10569Orientation.signs 18 0x87a3a38787a3a38787a3a387ba8585ba60a8ba85a89486bab2a698b4ba94b794b984b184)) = box10569_6_gram26_run0 := by decide +kernel

private theorem box10569_6_gram26_run : box10569_6_gram14_right.bind (run row10569Orientation.signs 18 0x87a3a38787a3a38787a3a387ba8585ba60a8ba85a89486bab2a698b4ba94b794b984b184) = box10569_6_gram26_run0 :=
  box10569_6_gram26_run0_eq

private def box10569_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram26_run0 0 0 7 8 (108234892693005) false).map Grid.toRows)
private def box10569_6_gram26_left : Option (Grid 12) := box10569_6_gram26_leftRows.map Grid.ofRows
private theorem box10569_6_gram26_left_eq : splitChild? row10569Orientation.signs box10569_6_gram26_run0 0 0 7 8 (108234892693005) false = box10569_6_gram26_left := by decide +kernel

private def box10569_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram26_run0 0 0 7 8 (108234892693005) true).map Grid.toRows)
private def box10569_6_gram26_right : Option (Grid 12) := box10569_6_gram26_rightRows.map Grid.ofRows
private theorem box10569_6_gram26_right_eq : splitChild? row10569Orientation.signs box10569_6_gram26_run0 0 0 7 8 (108234892693005) true = box10569_6_gram26_right := by decide +kernel

private def box10569_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram26_left.bind (run row10569Orientation.signs 9 0xba8585baba85a08185bab198a89498748174))).map Grid.toRows)
private def box10569_6_gram27_run0 : Option (Grid 12) := box10569_6_gram27_run0Rows.map Grid.ofRows
private theorem box10569_6_gram27_run0_eq : (box10569_6_gram26_left.bind (run row10569Orientation.signs 9 0xba8585baba85a08185bab198a89498748174)) = box10569_6_gram27_run0 := by decide +kernel

private theorem box10569_6_gram27_run : box10569_6_gram26_left.bind (run row10569Orientation.signs 9 0xba8585baba85a08185bab198a89498748174) = box10569_6_gram27_run0 :=
  box10569_6_gram27_run0_eq

private def box10569_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram27_run0 0 0 4 11 (-43352836386112) false).map Grid.toRows)
private def box10569_6_gram27_left : Option (Grid 12) := box10569_6_gram27_leftRows.map Grid.ofRows
private theorem box10569_6_gram27_left_eq : splitChild? row10569Orientation.signs box10569_6_gram27_run0 0 0 4 11 (-43352836386112) false = box10569_6_gram27_left := by decide +kernel

private def box10569_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram27_run0 0 0 4 11 (-43352836386112) true).map Grid.toRows)
private def box10569_6_gram27_right : Option (Grid 12) := box10569_6_gram27_rightRows.map Grid.ofRows
private theorem box10569_6_gram27_right_eq : splitChild? row10569Orientation.signs box10569_6_gram27_run0 0 0 4 11 (-43352836386112) true = box10569_6_gram27_right := by decide +kernel

private theorem box10569_6_gram28_run : box10569_6_gram27_left.bind (run row10569Orientation.signs 0 0x0) = box10569_6_gram27_left :=
  run_from_zero row10569Orientation.signs 0 box10569_6_gram27_left

private def box10569_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram27_left 0 0 7 8 (94461461392931) false).map Grid.toRows)
private def box10569_6_gram28_left : Option (Grid 12) := box10569_6_gram28_leftRows.map Grid.ofRows
private theorem box10569_6_gram28_left_eq : splitChild? row10569Orientation.signs box10569_6_gram27_left 0 0 7 8 (94461461392931) false = box10569_6_gram28_left := by decide +kernel

private def box10569_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_6_gram27_left 0 0 7 8 (94461461392931) true).map Grid.toRows)
private def box10569_6_gram28_right : Option (Grid 12) := box10569_6_gram28_rightRows.map Grid.ofRows
private theorem box10569_6_gram28_right_eq : splitChild? row10569Orientation.signs box10569_6_gram27_left 0 0 7 8 (94461461392931) true = box10569_6_gram28_right := by decide +kernel

private def box10569_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram28_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_6_gram29_run0 : Option (Grid 12) := box10569_6_gram29_run0Rows.map Grid.ofRows
private theorem box10569_6_gram29_run0_eq : (box10569_6_gram28_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_6_gram29_run0 := by decide +kernel

private theorem box10569_6_gram29_run : box10569_6_gram28_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_6_gram29_run0 :=
  box10569_6_gram29_run0_eq

def box10569_6_gram29 : Tree 12 := .close 2 0x30414387
private theorem box10569_6_gram29_checked : box10569_6_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box10569_6_gram29_run (by decide +kernel)

private def box10569_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram28_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_6_gram30_run0 : Option (Grid 12) := box10569_6_gram30_run0Rows.map Grid.ofRows
private theorem box10569_6_gram30_run0_eq : (box10569_6_gram28_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_6_gram30_run0 := by decide +kernel

private theorem box10569_6_gram30_run : box10569_6_gram28_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_6_gram30_run0 :=
  box10569_6_gram30_run0_eq

def box10569_6_gram30 : Tree 12 := .close 2 0x30414387
private theorem box10569_6_gram30_checked : box10569_6_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box10569_6_gram30_run (by decide +kernel)

def box10569_6_gram28 : Tree 12 := .split 0 0x0 7 8 (94461461392931) box10569_6_gram29 box10569_6_gram30
private theorem box10569_6_gram28_checked : box10569_6_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box10569_6_gram28_run box10569_6_gram28_left_eq box10569_6_gram28_right_eq box10569_6_gram29_checked box10569_6_gram30_checked

private def box10569_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram27_right.bind (run row10569Orientation.signs 15 0xa062a2b1b2912130321021ba60a8b2a6a2b5b2a5b1a586b4b1a4ba94b984))).map Grid.toRows)
private def box10569_6_gram31_run0 : Option (Grid 12) := box10569_6_gram31_run0Rows.map Grid.ofRows
private theorem box10569_6_gram31_run0_eq : (box10569_6_gram27_right.bind (run row10569Orientation.signs 15 0xa062a2b1b2912130321021ba60a8b2a6a2b5b2a5b1a586b4b1a4ba94b984)) = box10569_6_gram31_run0 := by decide +kernel

private theorem box10569_6_gram31_run : box10569_6_gram27_right.bind (run row10569Orientation.signs 15 0xa062a2b1b2912130321021ba60a8b2a6a2b5b2a5b1a586b4b1a4ba94b984) = box10569_6_gram31_run0 :=
  box10569_6_gram31_run0_eq

def box10569_6_gram31 : Tree 12 := .close 15 0xa062a2b1b2912130321021ba60a8b2a6a2b5b2a5b1a586b4b1a4ba94b984
private theorem box10569_6_gram31_checked : box10569_6_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box10569_6_gram31_run (by decide +kernel)

def box10569_6_gram27 : Tree 12 := .split 9 0xba8585baba85a08185bab198a89498748174 4 11 (-43352836386112) box10569_6_gram28 box10569_6_gram31
private theorem box10569_6_gram27_checked : box10569_6_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box10569_6_gram27_run box10569_6_gram27_left_eq box10569_6_gram27_right_eq box10569_6_gram28_checked box10569_6_gram31_checked

private def box10569_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_6_gram26_right.bind (run row10569Orientation.signs 26 0xb0a55062a04165a8b0a860a850a8b098ba85a874a17487a37183b04386ba85b9b3a8b387a387b0a6ba94b984b78498748174a873))).map Grid.toRows)
private def box10569_6_gram32_run0 : Option (Grid 12) := box10569_6_gram32_run0Rows.map Grid.ofRows
private theorem box10569_6_gram32_run0_eq : (box10569_6_gram26_right.bind (run row10569Orientation.signs 26 0xb0a55062a04165a8b0a860a850a8b098ba85a874a17487a37183b04386ba85b9b3a8b387a387b0a6ba94b984b78498748174a873)) = box10569_6_gram32_run0 := by decide +kernel

private theorem box10569_6_gram32_run : box10569_6_gram26_right.bind (run row10569Orientation.signs 26 0xb0a55062a04165a8b0a860a850a8b098ba85a874a17487a37183b04386ba85b9b3a8b387a387b0a6ba94b984b78498748174a873) = box10569_6_gram32_run0 :=
  box10569_6_gram32_run0_eq

def box10569_6_gram32 : Tree 12 := .close 26 0xb0a55062a04165a8b0a860a850a8b098ba85a874a17487a37183b04386ba85b9b3a8b387a387b0a6ba94b984b78498748174a873
private theorem box10569_6_gram32_checked : box10569_6_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box10569_6_gram32_run (by decide +kernel)

def box10569_6_gram26 : Tree 12 := .split 18 0x87a3a38787a3a38787a3a387ba8585ba60a8ba85a89486bab2a698b4ba94b794b984b184 7 8 (108234892693005) box10569_6_gram27 box10569_6_gram32
private theorem box10569_6_gram26_checked : box10569_6_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_6_gram26_run box10569_6_gram26_left_eq box10569_6_gram26_right_eq box10569_6_gram27_checked box10569_6_gram32_checked

def box10569_6_gram14 : Tree 12 := .split 1 0x9874 4 11 (-66641564686245) box10569_6_gram15 box10569_6_gram26
private theorem box10569_6_gram14_checked : box10569_6_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box10569_6_gram14_run box10569_6_gram14_left_eq box10569_6_gram14_right_eq box10569_6_gram15_checked box10569_6_gram26_checked

def box10569_6_gram12 : Tree 12 := .split 17 0x43104031438043104031438043104031438043104031438040314380431040314380 7 8 (80688030092858) box10569_6_gram13 box10569_6_gram14
theorem box10569_6_gram12_checked : box10569_6_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_6_gram12_run box10569_6_gram12_left_eq box10569_6_gram12_right_eq box10569_6_gram13_checked box10569_6_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
