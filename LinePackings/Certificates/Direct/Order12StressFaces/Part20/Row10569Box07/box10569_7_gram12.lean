module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box07.Bounds

/-! # Gram checks for row 10569 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram0_right.bind (run row10569Orientation.signs 11 0x4031431040314380431040314380431090a440314380))).map Grid.toRows)
private def box10569_7_gram12_run0 : Option (Grid 12) := box10569_7_gram12_run0Rows.map Grid.ofRows
private theorem box10569_7_gram12_run0_eq : (box10569_7_gram0_right.bind (run row10569Orientation.signs 11 0x4031431040314380431040314380431090a440314380)) = box10569_7_gram12_run0 := by decide +kernel

private theorem box10569_7_gram12_run : box10569_7_gram0_right.bind (run row10569Orientation.signs 11 0x4031431040314380431040314380431090a440314380) = box10569_7_gram12_run0 :=
  box10569_7_gram12_run0_eq

private def box10569_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram12_run0 0 0 7 8 (81129499215366) false).map Grid.toRows)
private def box10569_7_gram12_left : Option (Grid 12) := box10569_7_gram12_leftRows.map Grid.ofRows
private theorem box10569_7_gram12_left_eq : splitChild? row10569Orientation.signs box10569_7_gram12_run0 0 0 7 8 (81129499215366) false = box10569_7_gram12_left := by decide +kernel

private def box10569_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram12_run0 0 0 7 8 (81129499215366) true).map Grid.toRows)
private def box10569_7_gram12_right : Option (Grid 12) := box10569_7_gram12_rightRows.map Grid.ofRows
private theorem box10569_7_gram12_right_eq : splitChild? row10569Orientation.signs box10569_7_gram12_run0 0 0 7 8 (81129499215366) true = box10569_7_gram12_right := by decide +kernel

private def box10569_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173))).map Grid.toRows)
private def box10569_7_gram13_run0 : Option (Grid 12) := box10569_7_gram13_run0Rows.map Grid.ofRows
private theorem box10569_7_gram13_run0_eq : (box10569_7_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173)) = box10569_7_gram13_run0 := by decide +kernel

private theorem box10569_7_gram13_run : box10569_7_gram12_left.bind (run row10569Orientation.signs 4 0x3041438181748173) = box10569_7_gram13_run0 :=
  box10569_7_gram13_run0_eq

def box10569_7_gram13 : Tree 12 := .close 4 0x3041438181748173
private theorem box10569_7_gram13_checked : box10569_7_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram13_run (by decide +kernel)

private def box10569_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram12_right.bind (run row10569Orientation.signs 2 0x98744310))).map Grid.toRows)
private def box10569_7_gram14_run0 : Option (Grid 12) := box10569_7_gram14_run0Rows.map Grid.ofRows
private theorem box10569_7_gram14_run0_eq : (box10569_7_gram12_right.bind (run row10569Orientation.signs 2 0x98744310)) = box10569_7_gram14_run0 := by decide +kernel

private theorem box10569_7_gram14_run : box10569_7_gram12_right.bind (run row10569Orientation.signs 2 0x98744310) = box10569_7_gram14_run0 :=
  box10569_7_gram14_run0_eq

private def box10569_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram14_run0 0 0 4 11 (-67545793703079) false).map Grid.toRows)
private def box10569_7_gram14_left : Option (Grid 12) := box10569_7_gram14_leftRows.map Grid.ofRows
private theorem box10569_7_gram14_left_eq : splitChild? row10569Orientation.signs box10569_7_gram14_run0 0 0 4 11 (-67545793703079) false = box10569_7_gram14_left := by decide +kernel

private def box10569_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram14_run0 0 0 4 11 (-67545793703079) true).map Grid.toRows)
private def box10569_7_gram14_right : Option (Grid 12) := box10569_7_gram14_rightRows.map Grid.ofRows
private theorem box10569_7_gram14_right_eq : splitChild? row10569Orientation.signs box10569_7_gram14_run0 0 0 4 11 (-67545793703079) true = box10569_7_gram14_right := by decide +kernel

private theorem box10569_7_gram15_run : box10569_7_gram14_left.bind (run row10569Orientation.signs 0 0x0) = box10569_7_gram14_left :=
  run_from_zero row10569Orientation.signs 0 box10569_7_gram14_left

private def box10569_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram14_left 0 0 7 8 (108684604169854) false).map Grid.toRows)
private def box10569_7_gram15_left : Option (Grid 12) := box10569_7_gram15_leftRows.map Grid.ofRows
private theorem box10569_7_gram15_left_eq : splitChild? row10569Orientation.signs box10569_7_gram14_left 0 0 7 8 (108684604169854) false = box10569_7_gram15_left := by decide +kernel

private def box10569_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram14_left 0 0 7 8 (108684604169854) true).map Grid.toRows)
private def box10569_7_gram15_right : Option (Grid 12) := box10569_7_gram15_rightRows.map Grid.ofRows
private theorem box10569_7_gram15_right_eq : splitChild? row10569Orientation.signs box10569_7_gram14_left 0 0 7 8 (108684604169854) true = box10569_7_gram15_right := by decide +kernel

private def box10569_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram15_left.bind (run row10569Orientation.signs 20 0xb06260a8b073903186a0b7a8b3a893a893a7a387b295ba94a894b9849874a08198a7a87481747083))).map Grid.toRows)
private def box10569_7_gram16_run0 : Option (Grid 12) := box10569_7_gram16_run0Rows.map Grid.ofRows
private theorem box10569_7_gram16_run0_eq : (box10569_7_gram15_left.bind (run row10569Orientation.signs 20 0xb06260a8b073903186a0b7a8b3a893a893a7a387b295ba94a894b9849874a08198a7a87481747083)) = box10569_7_gram16_run0 := by decide +kernel

private theorem box10569_7_gram16_run : box10569_7_gram15_left.bind (run row10569Orientation.signs 20 0xb06260a8b073903186a0b7a8b3a893a893a7a387b295ba94a894b9849874a08198a7a87481747083) = box10569_7_gram16_run0 :=
  box10569_7_gram16_run0_eq

private def box10569_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram16_run0 0 0 4 11 (-90745389818229) false).map Grid.toRows)
private def box10569_7_gram16_left : Option (Grid 12) := box10569_7_gram16_leftRows.map Grid.ofRows
private theorem box10569_7_gram16_left_eq : splitChild? row10569Orientation.signs box10569_7_gram16_run0 0 0 4 11 (-90745389818229) false = box10569_7_gram16_left := by decide +kernel

private def box10569_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram16_run0 0 0 4 11 (-90745389818229) true).map Grid.toRows)
private def box10569_7_gram16_right : Option (Grid 12) := box10569_7_gram16_rightRows.map Grid.ofRows
private theorem box10569_7_gram16_right_eq : splitChild? row10569Orientation.signs box10569_7_gram16_run0 0 0 4 11 (-90745389818229) true = box10569_7_gram16_right := by decide +kernel

private def box10569_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram16_left.bind (run row10569Orientation.signs 21 0xb09660b490a4a0b3b062b29190314031932060ba64b943b8b3a8b0a892b6b296b295ba94b984b184b174))).map Grid.toRows)
private def box10569_7_gram17_run0 : Option (Grid 12) := box10569_7_gram17_run0Rows.map Grid.ofRows
private theorem box10569_7_gram17_run0_eq : (box10569_7_gram16_left.bind (run row10569Orientation.signs 21 0xb09660b490a4a0b3b062b29190314031932060ba64b943b8b3a8b0a892b6b296b295ba94b984b184b174)) = box10569_7_gram17_run0 := by decide +kernel

private theorem box10569_7_gram17_run : box10569_7_gram16_left.bind (run row10569Orientation.signs 21 0xb09660b490a4a0b3b062b29190314031932060ba64b943b8b3a8b0a892b6b296b295ba94b984b184b174) = box10569_7_gram17_run0 :=
  box10569_7_gram17_run0_eq

def box10569_7_gram17 : Tree 12 := .close 21 0xb09660b490a4a0b3b062b29190314031932060ba64b943b8b3a8b0a892b6b296b295ba94b984b184b174
private theorem box10569_7_gram17_checked : box10569_7_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram17_run (by decide +kernel)

private def box10569_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram16_right.bind (run row10569Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box10569_7_gram18_run0 : Option (Grid 12) := box10569_7_gram18_run0Rows.map Grid.ofRows
private theorem box10569_7_gram18_run0_eq : (box10569_7_gram16_right.bind (run row10569Orientation.signs 1 0x43b8)) = box10569_7_gram18_run0 := by decide +kernel

private theorem box10569_7_gram18_run : box10569_7_gram16_right.bind (run row10569Orientation.signs 1 0x43b8) = box10569_7_gram18_run0 :=
  box10569_7_gram18_run0_eq

private def box10569_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram18_run0 0 0 7 8 (94907051692610) false).map Grid.toRows)
private def box10569_7_gram18_left : Option (Grid 12) := box10569_7_gram18_leftRows.map Grid.ofRows
private theorem box10569_7_gram18_left_eq : splitChild? row10569Orientation.signs box10569_7_gram18_run0 0 0 7 8 (94907051692610) false = box10569_7_gram18_left := by decide +kernel

private def box10569_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram18_run0 0 0 7 8 (94907051692610) true).map Grid.toRows)
private def box10569_7_gram18_right : Option (Grid 12) := box10569_7_gram18_rightRows.map Grid.ofRows
private theorem box10569_7_gram18_right_eq : splitChild? row10569Orientation.signs box10569_7_gram18_run0 0 0 7 8 (94907051692610) true = box10569_7_gram18_right := by decide +kernel

private def box10569_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram18_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_7_gram19_run0 : Option (Grid 12) := box10569_7_gram19_run0Rows.map Grid.ofRows
private theorem box10569_7_gram19_run0_eq : (box10569_7_gram18_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_7_gram19_run0 := by decide +kernel

private theorem box10569_7_gram19_run : box10569_7_gram18_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_7_gram19_run0 :=
  box10569_7_gram19_run0_eq

def box10569_7_gram19 : Tree 12 := .close 2 0x30414387
private theorem box10569_7_gram19_checked : box10569_7_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram19_run (by decide +kernel)

private def box10569_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram18_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_7_gram20_run0 : Option (Grid 12) := box10569_7_gram20_run0Rows.map Grid.ofRows
private theorem box10569_7_gram20_run0_eq : (box10569_7_gram18_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_7_gram20_run0 := by decide +kernel

private theorem box10569_7_gram20_run : box10569_7_gram18_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_7_gram20_run0 :=
  box10569_7_gram20_run0_eq

def box10569_7_gram20 : Tree 12 := .close 2 0x30414387
private theorem box10569_7_gram20_checked : box10569_7_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram20_run (by decide +kernel)

def box10569_7_gram18 : Tree 12 := .split 1 0x43b8 7 8 (94907051692610) box10569_7_gram19 box10569_7_gram20
private theorem box10569_7_gram18_checked : box10569_7_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram18_run box10569_7_gram18_left_eq box10569_7_gram18_right_eq box10569_7_gram19_checked box10569_7_gram20_checked

def box10569_7_gram16 : Tree 12 := .split 20 0xb06260a8b073903186a0b7a8b3a893a893a7a387b295ba94a894b9849874a08198a7a87481747083 4 11 (-90745389818229) box10569_7_gram17 box10569_7_gram18
private theorem box10569_7_gram16_checked : box10569_7_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box10569_7_gram16_run box10569_7_gram16_left_eq box10569_7_gram16_right_eq box10569_7_gram17_checked box10569_7_gram18_checked

private def box10569_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram15_right.bind (run row10569Orientation.signs 32 0x93a8b0a6a04160a8a874a174a07487a380a371837083a04140314310a3974397817487a371834031431093a893a7a3974397a874a174817487a37183403186a093a893a7a397439793a893a7a387a874817487a3a38787a3a387b9849874a873))).map Grid.toRows)
private def box10569_7_gram21_run0 : Option (Grid 12) := box10569_7_gram21_run0Rows.map Grid.ofRows
private theorem box10569_7_gram21_run0_eq : (box10569_7_gram15_right.bind (run row10569Orientation.signs 32 0x93a8b0a6a04160a8a874a174a07487a380a371837083a04140314310a3974397817487a371834031431093a893a7a3974397a874a174817487a37183403186a093a893a7a397439793a893a7a387a874817487a3a38787a3a387b9849874a873)) = box10569_7_gram21_run0 := by decide +kernel

private def box10569_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram21_run0.bind (run row10569Orientation.signs 16 0x93a8b0a6a04160a8a874a174a07487a380a371837083a04140314310a3974397))).map Grid.toRows)
private def box10569_7_gram21_run32 : Option (Grid 12) := box10569_7_gram21_run32Rows.map Grid.ofRows
private theorem box10569_7_gram21_run32_eq : (box10569_7_gram21_run0.bind (run row10569Orientation.signs 16 0x93a8b0a6a04160a8a874a174a07487a380a371837083a04140314310a3974397)) = box10569_7_gram21_run32 := by decide +kernel

private theorem box10569_7_gram21_run : box10569_7_gram15_right.bind (run row10569Orientation.signs 48 0x93a8b0a6a04160a8a874a174a07487a380a371837083a04140314310a3974397817487a371834031431093a893a7a3974397a874a174817487a37183403186a093a893a7a397439793a893a7a387a874817487a3a38787a3a387b9849874a873) = box10569_7_gram21_run32 :=
  run_from_eq row10569Orientation.signs 32 16 0x93a8b0a6a04160a8a874a174a07487a380a371837083a04140314310a3974397817487a371834031431093a893a7a3974397a874a174817487a37183403186a093a893a7a397439793a893a7a387a874817487a3a38787a3a387b9849874a873 box10569_7_gram21_run0_eq (box10569_7_gram21_run32_eq)

private def box10569_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram21_run32 0 0 4 11 (-90745389818229) false).map Grid.toRows)
private def box10569_7_gram21_left : Option (Grid 12) := box10569_7_gram21_leftRows.map Grid.ofRows
private theorem box10569_7_gram21_left_eq : splitChild? row10569Orientation.signs box10569_7_gram21_run32 0 0 4 11 (-90745389818229) false = box10569_7_gram21_left := by decide +kernel

private def box10569_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram21_run32 0 0 4 11 (-90745389818229) true).map Grid.toRows)
private def box10569_7_gram21_right : Option (Grid 12) := box10569_7_gram21_rightRows.map Grid.ofRows
private theorem box10569_7_gram21_right_eq : splitChild? row10569Orientation.signs box10569_7_gram21_run32 0 0 4 11 (-90745389818229) true = box10569_7_gram21_right := by decide +kernel

private def box10569_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram21_left.bind (run row10569Orientation.signs 32 0x93a893a7a397439790a4a874a174817487a37183a04190314031431093a893a7a397439791a4a874a174817487a371834031431093a893a7a397439793a893a7a397817493a893a7a397))).map Grid.toRows)
private def box10569_7_gram22_run0 : Option (Grid 12) := box10569_7_gram22_run0Rows.map Grid.ofRows
private theorem box10569_7_gram22_run0_eq : (box10569_7_gram21_left.bind (run row10569Orientation.signs 32 0x93a893a7a397439790a4a874a174817487a37183a04190314031431093a893a7a397439791a4a874a174817487a371834031431093a893a7a397439793a893a7a397817493a893a7a397)) = box10569_7_gram22_run0 := by decide +kernel

private def box10569_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram22_run0.bind (run row10569Orientation.signs 5 0x93a893a7a397439790a4))).map Grid.toRows)
private def box10569_7_gram22_run32 : Option (Grid 12) := box10569_7_gram22_run32Rows.map Grid.ofRows
private theorem box10569_7_gram22_run32_eq : (box10569_7_gram22_run0.bind (run row10569Orientation.signs 5 0x93a893a7a397439790a4)) = box10569_7_gram22_run32 := by decide +kernel

private theorem box10569_7_gram22_run : box10569_7_gram21_left.bind (run row10569Orientation.signs 37 0x93a893a7a397439790a4a874a174817487a37183a04190314031431093a893a7a397439791a4a874a174817487a371834031431093a893a7a397439793a893a7a397817493a893a7a397) = box10569_7_gram22_run32 :=
  run_from_eq row10569Orientation.signs 32 5 0x93a893a7a397439790a4a874a174817487a37183a04190314031431093a893a7a397439791a4a874a174817487a371834031431093a893a7a397439793a893a7a397817493a893a7a397 box10569_7_gram22_run0_eq (box10569_7_gram22_run32_eq)

private def box10569_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram22_run32 0 0 4 11 (-102345187875804) false).map Grid.toRows)
private def box10569_7_gram22_left : Option (Grid 12) := box10569_7_gram22_leftRows.map Grid.ofRows
private theorem box10569_7_gram22_left_eq : splitChild? row10569Orientation.signs box10569_7_gram22_run32 0 0 4 11 (-102345187875804) false = box10569_7_gram22_left := by decide +kernel

private def box10569_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram22_run32 0 0 4 11 (-102345187875804) true).map Grid.toRows)
private def box10569_7_gram22_right : Option (Grid 12) := box10569_7_gram22_rightRows.map Grid.ofRows
private theorem box10569_7_gram22_right_eq : splitChild? row10569Orientation.signs box10569_7_gram22_run32 0 0 4 11 (-102345187875804) true = box10569_7_gram22_right := by decide +kernel

private def box10569_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram22_left.bind (run row10569Orientation.signs 32 0x60b4b062b2a1a29560b4b06292b1b2a12130b0844031329043104397a29590a480a392b1b2a1a041903140312130431093a7a397439793a893a7a397b184a874a174817487a3b2a3718340313290431093a893a7a3974397a29591a490a4ba94b384a874a174817487a3718392b1a041903140312130431093a893a7a3974397b295b184a874817487a3718332909230))).map Grid.toRows)
private def box10569_7_gram23_run0 : Option (Grid 12) := box10569_7_gram23_run0Rows.map Grid.ofRows
private theorem box10569_7_gram23_run0_eq : (box10569_7_gram22_left.bind (run row10569Orientation.signs 32 0x60b4b062b2a1a29560b4b06292b1b2a12130b0844031329043104397a29590a480a392b1b2a1a041903140312130431093a7a397439793a893a7a397b184a874a174817487a3b2a3718340313290431093a893a7a3974397a29591a490a4ba94b384a874a174817487a3718392b1a041903140312130431093a893a7a3974397b295b184a874817487a3718332909230)) = box10569_7_gram23_run0 := by decide +kernel

private def box10569_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram23_run0.bind (run row10569Orientation.signs 32 0x60b4b062b2a1a29560b4b06292b1b2a12130b0844031329043104397a29590a480a392b1b2a1a041903140312130431093a7a397439793a893a7a397b184a874a174817487a3b2a37183403132904310))).map Grid.toRows)
private def box10569_7_gram23_run32 : Option (Grid 12) := box10569_7_gram23_run32Rows.map Grid.ofRows
private theorem box10569_7_gram23_run32_eq : (box10569_7_gram23_run0.bind (run row10569Orientation.signs 32 0x60b4b062b2a1a29560b4b06292b1b2a12130b0844031329043104397a29590a480a392b1b2a1a041903140312130431093a7a397439793a893a7a397b184a874a174817487a3b2a37183403132904310)) = box10569_7_gram23_run32 := by decide +kernel

private def box10569_7_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram23_run32.bind (run row10569Orientation.signs 8 0x60b4b062b2a1a29560b4b06292b1b2a1))).map Grid.toRows)
private def box10569_7_gram23_run64 : Option (Grid 12) := box10569_7_gram23_run64Rows.map Grid.ofRows
private theorem box10569_7_gram23_run64_eq : (box10569_7_gram23_run32.bind (run row10569Orientation.signs 8 0x60b4b062b2a1a29560b4b06292b1b2a1)) = box10569_7_gram23_run64 := by decide +kernel

private theorem box10569_7_gram23_run : box10569_7_gram22_left.bind (run row10569Orientation.signs 72 0x60b4b062b2a1a29560b4b06292b1b2a12130b0844031329043104397a29590a480a392b1b2a1a041903140312130431093a7a397439793a893a7a397b184a874a174817487a3b2a3718340313290431093a893a7a3974397a29591a490a4ba94b384a874a174817487a3718392b1a041903140312130431093a893a7a3974397b295b184a874817487a3718332909230) = box10569_7_gram23_run64 :=
  run_from_eq row10569Orientation.signs 32 40 0x60b4b062b2a1a29560b4b06292b1b2a12130b0844031329043104397a29590a480a392b1b2a1a041903140312130431093a7a397439793a893a7a397b184a874a174817487a3b2a3718340313290431093a893a7a3974397a29591a490a4ba94b384a874a174817487a3718392b1a041903140312130431093a893a7a3974397b295b184a874817487a3718332909230 box10569_7_gram23_run0_eq (run_from_eq row10569Orientation.signs 32 8 0x60b4b062b2a1a29560b4b06292b1b2a12130b0844031329043104397a29590a480a392b1b2a1a041903140312130431093a7a397439793a893a7a397b184a874a174817487a3b2a37183403132904310 box10569_7_gram23_run32_eq (box10569_7_gram23_run64_eq))

private def box10569_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram23_run64 0 0 7 8 (119480017425710) false).map Grid.toRows)
private def box10569_7_gram23_left : Option (Grid 12) := box10569_7_gram23_leftRows.map Grid.ofRows
private theorem box10569_7_gram23_left_eq : splitChild? row10569Orientation.signs box10569_7_gram23_run64 0 0 7 8 (119480017425710) false = box10569_7_gram23_left := by decide +kernel

private def box10569_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram23_run64 0 0 7 8 (119480017425710) true).map Grid.toRows)
private def box10569_7_gram23_right : Option (Grid 12) := box10569_7_gram23_rightRows.map Grid.ofRows
private theorem box10569_7_gram23_right_eq : splitChild? row10569Orientation.signs box10569_7_gram23_run64 0 0 7 8 (119480017425710) true = box10569_7_gram23_right := by decide +kernel

private def box10569_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram23_left.bind (run row10569Orientation.signs 4 0xb096b98498749871))).map Grid.toRows)
private def box10569_7_gram24_run0 : Option (Grid 12) := box10569_7_gram24_run0Rows.map Grid.ofRows
private theorem box10569_7_gram24_run0_eq : (box10569_7_gram23_left.bind (run row10569Orientation.signs 4 0xb096b98498749871)) = box10569_7_gram24_run0 := by decide +kernel

private theorem box10569_7_gram24_run : box10569_7_gram23_left.bind (run row10569Orientation.signs 4 0xb096b98498749871) = box10569_7_gram24_run0 :=
  box10569_7_gram24_run0_eq

def box10569_7_gram24 : Tree 12 := .close 4 0xb096b98498749871
private theorem box10569_7_gram24_checked : box10569_7_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram24_run (by decide +kernel)

private def box10569_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram23_right.bind (run row10569Orientation.signs 11 0x321032ba21b9a387a2b692b6b296b984987498a3a873))).map Grid.toRows)
private def box10569_7_gram25_run0 : Option (Grid 12) := box10569_7_gram25_run0Rows.map Grid.ofRows
private theorem box10569_7_gram25_run0_eq : (box10569_7_gram23_right.bind (run row10569Orientation.signs 11 0x321032ba21b9a387a2b692b6b296b984987498a3a873)) = box10569_7_gram25_run0 := by decide +kernel

private theorem box10569_7_gram25_run : box10569_7_gram23_right.bind (run row10569Orientation.signs 11 0x321032ba21b9a387a2b692b6b296b984987498a3a873) = box10569_7_gram25_run0 :=
  box10569_7_gram25_run0_eq

def box10569_7_gram25 : Tree 12 := .close 11 0x321032ba21b9a387a2b692b6b296b984987498a3a873
private theorem box10569_7_gram25_checked : box10569_7_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram25_run (by decide +kernel)

def box10569_7_gram23 : Tree 12 := .split 72 0x60b4b062b2a1a29560b4b06292b1b2a12130b0844031329043104397a29590a480a392b1b2a1a041903140312130431093a7a397439793a893a7a397b184a874a174817487a3b2a3718340313290431093a893a7a3974397a29591a490a4ba94b384a874a174817487a3718392b1a041903140312130431093a893a7a3974397b295b184a874817487a3718332909230 7 8 (119480017425710) box10569_7_gram24 box10569_7_gram25
private theorem box10569_7_gram23_checked : box10569_7_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box10569_7_gram23_run box10569_7_gram23_left_eq box10569_7_gram23_right_eq box10569_7_gram24_checked box10569_7_gram25_checked

private def box10569_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram22_right.bind (run row10569Orientation.signs 32 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a893a7a3974397a874a17487a3b2a3718340313290431093a893a7a397a29590a4b384a874817487a3718392b1a041903140312130431093a893a7a3974397b29591a4b184a874a174817487a3718392b14031329092302130431093a893a7a3974397b2a690a4ba94b984b184a874817487a37183a04190314031329092304310))).map Grid.toRows)
private def box10569_7_gram26_run0 : Option (Grid 12) := box10569_7_gram26_run0Rows.map Grid.ofRows
private theorem box10569_7_gram26_run0_eq : (box10569_7_gram22_right.bind (run row10569Orientation.signs 32 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a893a7a3974397a874a17487a3b2a3718340313290431093a893a7a397a29590a4b384a874817487a3718392b1a041903140312130431093a893a7a3974397b29591a4b184a874a174817487a3718392b14031329092302130431093a893a7a3974397b2a690a4ba94b984b184a874817487a37183a04190314031329092304310)) = box10569_7_gram26_run0 := by decide +kernel

private def box10569_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram26_run0.bind (run row10569Orientation.signs 32 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a893a7a3974397a874a17487a3b2a3718340313290431093a893a7a397a29590a4b384a874817487a3718392b1a041903140312130431093a893a7a3974397b295))).map Grid.toRows)
private def box10569_7_gram26_run32 : Option (Grid 12) := box10569_7_gram26_run32Rows.map Grid.ofRows
private theorem box10569_7_gram26_run32_eq : (box10569_7_gram26_run0.bind (run row10569Orientation.signs 32 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a893a7a3974397a874a17487a3b2a3718340313290431093a893a7a397a29590a4b384a874817487a3718392b1a041903140312130431093a893a7a3974397b295)) = box10569_7_gram26_run32 := by decide +kernel

private def box10569_7_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram26_run32.bind (run row10569Orientation.signs 29 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a8))).map Grid.toRows)
private def box10569_7_gram26_run64 : Option (Grid 12) := box10569_7_gram26_run64Rows.map Grid.ofRows
private theorem box10569_7_gram26_run64_eq : (box10569_7_gram26_run32.bind (run row10569Orientation.signs 29 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a8)) = box10569_7_gram26_run64 := by decide +kernel

private theorem box10569_7_gram26_run : box10569_7_gram22_right.bind (run row10569Orientation.signs 93 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a893a7a3974397a874a17487a3b2a3718340313290431093a893a7a397a29590a4b384a874817487a3718392b1a041903140312130431093a893a7a3974397b29591a4b184a874a174817487a3718392b14031329092302130431093a893a7a3974397b2a690a4ba94b984b184a874817487a37183a04190314031329092304310) = box10569_7_gram26_run64 :=
  run_from_eq row10569Orientation.signs 32 61 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a893a7a3974397a874a17487a3b2a3718340313290431093a893a7a397a29590a4b384a874817487a3718392b1a041903140312130431093a893a7a3974397b29591a4b184a874a174817487a3718392b14031329092302130431093a893a7a3974397b2a690a4ba94b984b184a874817487a37183a04190314031329092304310 box10569_7_gram26_run0_eq (run_from_eq row10569Orientation.signs 32 29 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a893a7a3974397a874a17487a3b2a3718340313290431093a893a7a397a29590a4b384a874817487a3718392b1a041903140312130431093a893a7a3974397b295 box10569_7_gram26_run32_eq (box10569_7_gram26_run64_eq))

private def box10569_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram26_run64 0 0 7 8 (119480017425710) false).map Grid.toRows)
private def box10569_7_gram26_left : Option (Grid 12) := box10569_7_gram26_leftRows.map Grid.ofRows
private theorem box10569_7_gram26_left_eq : splitChild? row10569Orientation.signs box10569_7_gram26_run64 0 0 7 8 (119480017425710) false = box10569_7_gram26_left := by decide +kernel

private def box10569_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram26_run64 0 0 7 8 (119480017425710) true).map Grid.toRows)
private def box10569_7_gram26_right : Option (Grid 12) := box10569_7_gram26_rightRows.map Grid.ofRows
private theorem box10569_7_gram26_right_eq : splitChild? row10569Orientation.signs box10569_7_gram26_run64 0 0 7 8 (119480017425710) true = box10569_7_gram26_right := by decide +kernel

private def box10569_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram26_left.bind (run row10569Orientation.signs 6 0x21b992b6b296b98498749871))).map Grid.toRows)
private def box10569_7_gram27_run0 : Option (Grid 12) := box10569_7_gram27_run0Rows.map Grid.ofRows
private theorem box10569_7_gram27_run0_eq : (box10569_7_gram26_left.bind (run row10569Orientation.signs 6 0x21b992b6b296b98498749871)) = box10569_7_gram27_run0 := by decide +kernel

private theorem box10569_7_gram27_run : box10569_7_gram26_left.bind (run row10569Orientation.signs 6 0x21b992b6b296b98498749871) = box10569_7_gram27_run0 :=
  box10569_7_gram27_run0_eq

def box10569_7_gram27 : Tree 12 := .close 6 0x21b992b6b296b98498749871
private theorem box10569_7_gram27_checked : box10569_7_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram27_run (by decide +kernel)

private def box10569_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram26_right.bind (run row10569Orientation.signs 12 0x312032ba21b9b3a8a38792b6b296ba94b984987498a3a873))).map Grid.toRows)
private def box10569_7_gram28_run0 : Option (Grid 12) := box10569_7_gram28_run0Rows.map Grid.ofRows
private theorem box10569_7_gram28_run0_eq : (box10569_7_gram26_right.bind (run row10569Orientation.signs 12 0x312032ba21b9b3a8a38792b6b296ba94b984987498a3a873)) = box10569_7_gram28_run0 := by decide +kernel

private theorem box10569_7_gram28_run : box10569_7_gram26_right.bind (run row10569Orientation.signs 12 0x312032ba21b9b3a8a38792b6b296ba94b984987498a3a873) = box10569_7_gram28_run0 :=
  box10569_7_gram28_run0_eq

def box10569_7_gram28 : Tree 12 := .close 12 0x312032ba21b9b3a8a38792b6b296ba94b984987498a3a873
private theorem box10569_7_gram28_checked : box10569_7_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram28_run (by decide +kernel)

def box10569_7_gram26 : Tree 12 := .split 93 0xb2a1a29592b12130329090a4a04190314031431093a7a3974397b184a17481747183817487a34031431093a893a7a397439791a44031431093a893a7a3974397a874a17487a3b2a3718340313290431093a893a7a397a29590a4b384a874817487a3718392b1a041903140312130431093a893a7a3974397b29591a4b184a874a174817487a3718392b14031329092302130431093a893a7a3974397b2a690a4ba94b984b184a874817487a37183a04190314031329092304310 7 8 (119480017425710) box10569_7_gram27 box10569_7_gram28
private theorem box10569_7_gram26_checked : box10569_7_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram26_run box10569_7_gram26_left_eq box10569_7_gram26_right_eq box10569_7_gram27_checked box10569_7_gram28_checked

def box10569_7_gram22 : Tree 12 := .split 37 0x93a893a7a397439790a4a874a174817487a37183a04190314031431093a893a7a397439791a4a874a174817487a371834031431093a893a7a397439793a893a7a397817493a893a7a397 4 11 (-102345187875804) box10569_7_gram23 box10569_7_gram26
private theorem box10569_7_gram22_checked : box10569_7_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box10569_7_gram22_run box10569_7_gram22_left_eq box10569_7_gram22_right_eq box10569_7_gram23_checked box10569_7_gram26_checked

private def box10569_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram21_right.bind (run row10569Orientation.signs 32 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397b1a5a874817487a3718390314031431093a893a7a3974397b184a874817487a371834031431093a893a7a3974397a874817487a34031431093a893a7a397439793a893a7a397a87487a34031431093a893a7a39793a893a7a3974397a87487a3b791403193a893a7a3974397b2a691a451a490a4ba94b984b184))).map Grid.toRows)
private def box10569_7_gram29_run0 : Option (Grid 12) := box10569_7_gram29_run0Rows.map Grid.ofRows
private theorem box10569_7_gram29_run0_eq : (box10569_7_gram21_right.bind (run row10569Orientation.signs 32 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397b1a5a874817487a3718390314031431093a893a7a3974397b184a874817487a371834031431093a893a7a3974397a874817487a34031431093a893a7a397439793a893a7a397a87487a34031431093a893a7a39793a893a7a3974397a87487a3b791403193a893a7a3974397b2a691a451a490a4ba94b984b184)) = box10569_7_gram29_run0 := by decide +kernel

private def box10569_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram29_run0.bind (run row10569Orientation.signs 32 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397b1a5a874817487a3718390314031431093a893a7a3974397b184a874817487a371834031431093a893a7a3974397a874817487a34031431093a8))).map Grid.toRows)
private def box10569_7_gram29_run32 : Option (Grid 12) := box10569_7_gram29_run32Rows.map Grid.ofRows
private theorem box10569_7_gram29_run32_eq : (box10569_7_gram29_run0.bind (run row10569Orientation.signs 32 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397b1a5a874817487a3718390314031431093a893a7a3974397b184a874817487a371834031431093a893a7a3974397a874817487a34031431093a8)) = box10569_7_gram29_run32 := by decide +kernel

private def box10569_7_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram29_run32.bind (run row10569Orientation.signs 32 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a8))).map Grid.toRows)
private def box10569_7_gram29_run64 : Option (Grid 12) := box10569_7_gram29_run64Rows.map Grid.ofRows
private theorem box10569_7_gram29_run64_eq : (box10569_7_gram29_run32.bind (run row10569Orientation.signs 32 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a8)) = box10569_7_gram29_run64 := by decide +kernel

private def box10569_7_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram29_run64.bind (run row10569Orientation.signs 15 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a397))).map Grid.toRows)
private def box10569_7_gram29_run96 : Option (Grid 12) := box10569_7_gram29_run96Rows.map Grid.ofRows
private theorem box10569_7_gram29_run96_eq : (box10569_7_gram29_run64.bind (run row10569Orientation.signs 15 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a397)) = box10569_7_gram29_run96 := by decide +kernel

private theorem box10569_7_gram29_run : box10569_7_gram21_right.bind (run row10569Orientation.signs 111 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397b1a5a874817487a3718390314031431093a893a7a3974397b184a874817487a371834031431093a893a7a3974397a874817487a34031431093a893a7a397439793a893a7a397a87487a34031431093a893a7a39793a893a7a3974397a87487a3b791403193a893a7a3974397b2a691a451a490a4ba94b984b184) = box10569_7_gram29_run96 :=
  run_from_eq row10569Orientation.signs 32 79 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397b1a5a874817487a3718390314031431093a893a7a3974397b184a874817487a371834031431093a893a7a3974397a874817487a34031431093a893a7a397439793a893a7a397a87487a34031431093a893a7a39793a893a7a3974397a87487a3b791403193a893a7a3974397b2a691a451a490a4ba94b984b184 box10569_7_gram29_run0_eq (run_from_eq row10569Orientation.signs 32 47 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397b1a5a874817487a3718390314031431093a893a7a3974397b184a874817487a371834031431093a893a7a3974397a874817487a34031431093a8 box10569_7_gram29_run32_eq (run_from_eq row10569Orientation.signs 32 15 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a8 box10569_7_gram29_run64_eq (box10569_7_gram29_run96_eq)))

private def box10569_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram29_run96 0 0 4 11 (-79145591760654) false).map Grid.toRows)
private def box10569_7_gram29_left : Option (Grid 12) := box10569_7_gram29_leftRows.map Grid.ofRows
private theorem box10569_7_gram29_left_eq : splitChild? row10569Orientation.signs box10569_7_gram29_run96 0 0 4 11 (-79145591760654) false = box10569_7_gram29_left := by decide +kernel

private def box10569_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram29_run96 0 0 4 11 (-79145591760654) true).map Grid.toRows)
private def box10569_7_gram29_right : Option (Grid 12) := box10569_7_gram29_rightRows.map Grid.ofRows
private theorem box10569_7_gram29_right_eq : splitChild? row10569Orientation.signs box10569_7_gram29_run96 0 0 4 11 (-79145591760654) true = box10569_7_gram29_right := by decide +kernel

private def box10569_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram29_left.bind (run row10569Orientation.signs 32 0xb42040b842b6b0624271b2a072a8a2b5b062b2a182a042a064b960a8a2b580a38273b2a1a041329021307296a2b5b295ba94b084b974a174a07472a392b1903132902130b2a6b1a590a4ba94b784b1843290))).map Grid.toRows)
private def box10569_7_gram30_run0 : Option (Grid 12) := box10569_7_gram30_run0Rows.map Grid.ofRows
private theorem box10569_7_gram30_run0_eq : (box10569_7_gram29_left.bind (run row10569Orientation.signs 32 0xb42040b842b6b0624271b2a072a8a2b5b062b2a182a042a064b960a8a2b580a38273b2a1a041329021307296a2b5b295ba94b084b974a174a07472a392b1903132902130b2a6b1a590a4ba94b784b1843290)) = box10569_7_gram30_run0 := by decide +kernel

private def box10569_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram30_run0.bind (run row10569Orientation.signs 9 0xb42040b842b6b0624271b2a072a8a2b5b062))).map Grid.toRows)
private def box10569_7_gram30_run32 : Option (Grid 12) := box10569_7_gram30_run32Rows.map Grid.ofRows
private theorem box10569_7_gram30_run32_eq : (box10569_7_gram30_run0.bind (run row10569Orientation.signs 9 0xb42040b842b6b0624271b2a072a8a2b5b062)) = box10569_7_gram30_run32 := by decide +kernel

private theorem box10569_7_gram30_run : box10569_7_gram29_left.bind (run row10569Orientation.signs 41 0xb42040b842b6b0624271b2a072a8a2b5b062b2a182a042a064b960a8a2b580a38273b2a1a041329021307296a2b5b295ba94b084b974a174a07472a392b1903132902130b2a6b1a590a4ba94b784b1843290) = box10569_7_gram30_run32 :=
  run_from_eq row10569Orientation.signs 32 9 0xb42040b842b6b0624271b2a072a8a2b5b062b2a182a042a064b960a8a2b580a38273b2a1a041329021307296a2b5b295ba94b084b974a174a07472a392b1903132902130b2a6b1a590a4ba94b784b1843290 box10569_7_gram30_run0_eq (box10569_7_gram30_run32_eq)

def box10569_7_gram30 : Tree 12 := .close 41 0xb42040b842b6b0624271b2a072a8a2b5b062b2a182a042a064b960a8a2b580a38273b2a1a041329021307296a2b5b295ba94b084b974a174a07472a392b1903132902130b2a6b1a590a4ba94b784b1843290
private theorem box10569_7_gram30_checked : box10569_7_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram30_run (by decide +kernel)

private def box10569_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram29_right.bind (run row10569Orientation.signs 30 0xb0a5b08480a35062a0414031431065a860a8a3974397a17471834031431086ba85ba93a893a7a3974397ba94b984a8748174a07487a3718340314310))).map Grid.toRows)
private def box10569_7_gram31_run0 : Option (Grid 12) := box10569_7_gram31_run0Rows.map Grid.ofRows
private theorem box10569_7_gram31_run0_eq : (box10569_7_gram29_right.bind (run row10569Orientation.signs 30 0xb0a5b08480a35062a0414031431065a860a8a3974397a17471834031431086ba85ba93a893a7a3974397ba94b984a8748174a07487a3718340314310)) = box10569_7_gram31_run0 := by decide +kernel

private theorem box10569_7_gram31_run : box10569_7_gram29_right.bind (run row10569Orientation.signs 30 0xb0a5b08480a35062a0414031431065a860a8a3974397a17471834031431086ba85ba93a893a7a3974397ba94b984a8748174a07487a3718340314310) = box10569_7_gram31_run0 :=
  box10569_7_gram31_run0_eq

def box10569_7_gram31 : Tree 12 := .close 30 0xb0a5b08480a35062a0414031431065a860a8a3974397a17471834031431086ba85ba93a893a7a3974397ba94b984a8748174a07487a3718340314310
private theorem box10569_7_gram31_checked : box10569_7_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram31_run (by decide +kernel)

def box10569_7_gram29 : Tree 12 := .split 111 0x93a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397a874817487a3718392b140312130431093a893a7a3974397a874817487a3718340313290431093a893a7a3974397b1a5a874817487a3718390314031431093a893a7a3974397b184a874817487a371834031431093a893a7a3974397a874817487a34031431093a893a7a397439793a893a7a397a87487a34031431093a893a7a39793a893a7a3974397a87487a3b791403193a893a7a3974397b2a691a451a490a4ba94b984b184 4 11 (-79145591760654) box10569_7_gram30 box10569_7_gram31
private theorem box10569_7_gram29_checked : box10569_7_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram29_run box10569_7_gram29_left_eq box10569_7_gram29_right_eq box10569_7_gram30_checked box10569_7_gram31_checked

def box10569_7_gram21 : Tree 12 := .split 48 0x93a8b0a6a04160a8a874a174a07487a380a371837083a04140314310a3974397817487a371834031431093a893a7a3974397a874a174817487a37183403186a093a893a7a397439793a893a7a387a874817487a3a38787a3a387b9849874a873 4 11 (-90745389818229) box10569_7_gram22 box10569_7_gram29
private theorem box10569_7_gram21_checked : box10569_7_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram21_run box10569_7_gram21_left_eq box10569_7_gram21_right_eq box10569_7_gram22_checked box10569_7_gram29_checked

def box10569_7_gram15 : Tree 12 := .split 0 0x0 7 8 (108684604169854) box10569_7_gram16 box10569_7_gram21
private theorem box10569_7_gram15_checked : box10569_7_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box10569_7_gram15_run box10569_7_gram15_left_eq box10569_7_gram15_right_eq box10569_7_gram16_checked box10569_7_gram21_checked

private def box10569_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram14_right.bind (run row10569Orientation.signs 15 0x87a3a38787a3a38787a385baba85a894632060a8b2a698b4ba94b984b184))).map Grid.toRows)
private def box10569_7_gram32_run0 : Option (Grid 12) := box10569_7_gram32_run0Rows.map Grid.ofRows
private theorem box10569_7_gram32_run0_eq : (box10569_7_gram14_right.bind (run row10569Orientation.signs 15 0x87a3a38787a3a38787a385baba85a894632060a8b2a698b4ba94b984b184)) = box10569_7_gram32_run0 := by decide +kernel

private theorem box10569_7_gram32_run : box10569_7_gram14_right.bind (run row10569Orientation.signs 15 0x87a3a38787a3a38787a385baba85a894632060a8b2a698b4ba94b984b184) = box10569_7_gram32_run0 :=
  box10569_7_gram32_run0_eq

private def box10569_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram32_run0 0 0 7 8 (108307308336308) false).map Grid.toRows)
private def box10569_7_gram32_left : Option (Grid 12) := box10569_7_gram32_leftRows.map Grid.ofRows
private theorem box10569_7_gram32_left_eq : splitChild? row10569Orientation.signs box10569_7_gram32_run0 0 0 7 8 (108307308336308) false = box10569_7_gram32_left := by decide +kernel

private def box10569_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram32_run0 0 0 7 8 (108307308336308) true).map Grid.toRows)
private def box10569_7_gram32_right : Option (Grid 12) := box10569_7_gram32_rightRows.map Grid.ofRows
private theorem box10569_7_gram32_right_eq : splitChild? row10569Orientation.signs box10569_7_gram32_run0 0 0 7 8 (108307308336308) true = box10569_7_gram32_right := by decide +kernel

private def box10569_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram32_left.bind (run row10569Orientation.signs 16 0x4031431043b8b3a8ba85403185ba43b8b3a8ba85b19893a7a387a89498748174))).map Grid.toRows)
private def box10569_7_gram33_run0 : Option (Grid 12) := box10569_7_gram33_run0Rows.map Grid.ofRows
private theorem box10569_7_gram33_run0_eq : (box10569_7_gram32_left.bind (run row10569Orientation.signs 16 0x4031431043b8b3a8ba85403185ba43b8b3a8ba85b19893a7a387a89498748174)) = box10569_7_gram33_run0 := by decide +kernel

private theorem box10569_7_gram33_run : box10569_7_gram32_left.bind (run row10569Orientation.signs 16 0x4031431043b8b3a8ba85403185ba43b8b3a8ba85b19893a7a387a89498748174) = box10569_7_gram33_run0 :=
  box10569_7_gram33_run0_eq

private def box10569_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram33_run0 0 0 4 11 (-44346197587930) false).map Grid.toRows)
private def box10569_7_gram33_left : Option (Grid 12) := box10569_7_gram33_leftRows.map Grid.ofRows
private theorem box10569_7_gram33_left_eq : splitChild? row10569Orientation.signs box10569_7_gram33_run0 0 0 4 11 (-44346197587930) false = box10569_7_gram33_left := by decide +kernel

private def box10569_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram33_run0 0 0 4 11 (-44346197587930) true).map Grid.toRows)
private def box10569_7_gram33_right : Option (Grid 12) := box10569_7_gram33_rightRows.map Grid.ofRows
private theorem box10569_7_gram33_right_eq : splitChild? row10569Orientation.signs box10569_7_gram33_run0 0 0 4 11 (-44346197587930) true = box10569_7_gram33_right := by decide +kernel

private theorem box10569_7_gram34_run : box10569_7_gram33_left.bind (run row10569Orientation.signs 0 0x0) = box10569_7_gram33_left :=
  run_from_zero row10569Orientation.signs 0 box10569_7_gram33_left

private def box10569_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram33_left 0 0 7 8 (94718403775837) false).map Grid.toRows)
private def box10569_7_gram34_left : Option (Grid 12) := box10569_7_gram34_leftRows.map Grid.ofRows
private theorem box10569_7_gram34_left_eq : splitChild? row10569Orientation.signs box10569_7_gram33_left 0 0 7 8 (94718403775837) false = box10569_7_gram34_left := by decide +kernel

private def box10569_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_7_gram33_left 0 0 7 8 (94718403775837) true).map Grid.toRows)
private def box10569_7_gram34_right : Option (Grid 12) := box10569_7_gram34_rightRows.map Grid.ofRows
private theorem box10569_7_gram34_right_eq : splitChild? row10569Orientation.signs box10569_7_gram33_left 0 0 7 8 (94718403775837) true = box10569_7_gram34_right := by decide +kernel

private def box10569_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram34_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_7_gram35_run0 : Option (Grid 12) := box10569_7_gram35_run0Rows.map Grid.ofRows
private theorem box10569_7_gram35_run0_eq : (box10569_7_gram34_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_7_gram35_run0 := by decide +kernel

private theorem box10569_7_gram35_run : box10569_7_gram34_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_7_gram35_run0 :=
  box10569_7_gram35_run0_eq

def box10569_7_gram35 : Tree 12 := .close 2 0x30414387
private theorem box10569_7_gram35_checked : box10569_7_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box10569_7_gram35_run (by decide +kernel)

private def box10569_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram34_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_7_gram36_run0 : Option (Grid 12) := box10569_7_gram36_run0Rows.map Grid.ofRows
private theorem box10569_7_gram36_run0_eq : (box10569_7_gram34_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_7_gram36_run0 := by decide +kernel

private theorem box10569_7_gram36_run : box10569_7_gram34_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_7_gram36_run0 :=
  box10569_7_gram36_run0_eq

def box10569_7_gram36 : Tree 12 := .close 2 0x30414387
private theorem box10569_7_gram36_checked : box10569_7_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram36_run (by decide +kernel)

def box10569_7_gram34 : Tree 12 := .split 0 0x0 7 8 (94718403775837) box10569_7_gram35 box10569_7_gram36
private theorem box10569_7_gram34_checked : box10569_7_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box10569_7_gram34_run box10569_7_gram34_left_eq box10569_7_gram34_right_eq box10569_7_gram35_checked box10569_7_gram36_checked

private def box10569_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram33_right.bind (run row10569Orientation.signs 32 0x21b6b2a5b1a5a1b451a46174b2a3a293a263936263b192b17691b29121306120321054ba21ba64b954b963a861a860a8b2a6a2b5b2a5b1a586b4b1a4ba94b984b3844310))).map Grid.toRows)
private def box10569_7_gram37_run0 : Option (Grid 12) := box10569_7_gram37_run0Rows.map Grid.ofRows
private theorem box10569_7_gram37_run0_eq : (box10569_7_gram33_right.bind (run row10569Orientation.signs 32 0x21b6b2a5b1a5a1b451a46174b2a3a293a263936263b192b17691b29121306120321054ba21ba64b954b963a861a860a8b2a6a2b5b2a5b1a586b4b1a4ba94b984b3844310)) = box10569_7_gram37_run0 := by decide +kernel

private def box10569_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram37_run0.bind (run row10569Orientation.signs 2 0x21b6b2a5))).map Grid.toRows)
private def box10569_7_gram37_run32 : Option (Grid 12) := box10569_7_gram37_run32Rows.map Grid.ofRows
private theorem box10569_7_gram37_run32_eq : (box10569_7_gram37_run0.bind (run row10569Orientation.signs 2 0x21b6b2a5)) = box10569_7_gram37_run32 := by decide +kernel

private theorem box10569_7_gram37_run : box10569_7_gram33_right.bind (run row10569Orientation.signs 34 0x21b6b2a5b1a5a1b451a46174b2a3a293a263936263b192b17691b29121306120321054ba21ba64b954b963a861a860a8b2a6a2b5b2a5b1a586b4b1a4ba94b984b3844310) = box10569_7_gram37_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0x21b6b2a5b1a5a1b451a46174b2a3a293a263936263b192b17691b29121306120321054ba21ba64b954b963a861a860a8b2a6a2b5b2a5b1a586b4b1a4ba94b984b3844310 box10569_7_gram37_run0_eq (box10569_7_gram37_run32_eq)

def box10569_7_gram37 : Tree 12 := .close 34 0x21b6b2a5b1a5a1b451a46174b2a3a293a263936263b192b17691b29121306120321054ba21ba64b954b963a861a860a8b2a6a2b5b2a5b1a586b4b1a4ba94b984b3844310
private theorem box10569_7_gram37_checked : box10569_7_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram37_run (by decide +kernel)

def box10569_7_gram33 : Tree 12 := .split 16 0x4031431043b8b3a8ba85403185ba43b8b3a8ba85b19893a7a387a89498748174 4 11 (-44346197587930) box10569_7_gram34 box10569_7_gram37
private theorem box10569_7_gram33_checked : box10569_7_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box10569_7_gram33_run box10569_7_gram33_left_eq box10569_7_gram33_right_eq box10569_7_gram34_checked box10569_7_gram37_checked

private def box10569_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_7_gram32_right.bind (run row10569Orientation.signs 29 0xb0a880a6b0a5ba85a085a87487a350626052a04185b995a865a860a850a8a387a8749874a17487a3718386ba85b9a387ba94b98498748174a873))).map Grid.toRows)
private def box10569_7_gram38_run0 : Option (Grid 12) := box10569_7_gram38_run0Rows.map Grid.ofRows
private theorem box10569_7_gram38_run0_eq : (box10569_7_gram32_right.bind (run row10569Orientation.signs 29 0xb0a880a6b0a5ba85a085a87487a350626052a04185b995a865a860a850a8a387a8749874a17487a3718386ba85b9a387ba94b98498748174a873)) = box10569_7_gram38_run0 := by decide +kernel

private theorem box10569_7_gram38_run : box10569_7_gram32_right.bind (run row10569Orientation.signs 29 0xb0a880a6b0a5ba85a085a87487a350626052a04185b995a865a860a850a8a387a8749874a17487a3718386ba85b9a387ba94b98498748174a873) = box10569_7_gram38_run0 :=
  box10569_7_gram38_run0_eq

def box10569_7_gram38 : Tree 12 := .close 29 0xb0a880a6b0a5ba85a085a87487a350626052a04185b995a865a860a850a8a387a8749874a17487a3718386ba85b9a387ba94b98498748174a873
private theorem box10569_7_gram38_checked : box10569_7_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box10569_7_gram38_run (by decide +kernel)

def box10569_7_gram32 : Tree 12 := .split 15 0x87a3a38787a3a38787a385baba85a894632060a8b2a698b4ba94b984b184 7 8 (108307308336308) box10569_7_gram33 box10569_7_gram38
private theorem box10569_7_gram32_checked : box10569_7_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram32_run box10569_7_gram32_left_eq box10569_7_gram32_right_eq box10569_7_gram33_checked box10569_7_gram38_checked

def box10569_7_gram14 : Tree 12 := .split 2 0x98744310 4 11 (-67545793703079) box10569_7_gram15 box10569_7_gram32
private theorem box10569_7_gram14_checked : box10569_7_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram14_run box10569_7_gram14_left_eq box10569_7_gram14_right_eq box10569_7_gram15_checked box10569_7_gram32_checked

def box10569_7_gram12 : Tree 12 := .split 11 0x4031431040314380431040314380431090a440314380 7 8 (81129499215366) box10569_7_gram13 box10569_7_gram14
theorem box10569_7_gram12_checked : box10569_7_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_7_gram12_run box10569_7_gram12_left_eq box10569_7_gram12_right_eq box10569_7_gram13_checked box10569_7_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
