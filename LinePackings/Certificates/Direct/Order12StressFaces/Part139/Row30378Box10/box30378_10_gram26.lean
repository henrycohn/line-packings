module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10.Bounds

/-! # Gram checks for row 30378 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram10_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_10_gram26_run0 : Option (Grid 12) := box30378_10_gram26_run0Rows.map Grid.ofRows
private theorem box30378_10_gram26_run0_eq : (box30378_10_gram10_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_10_gram26_run0 := by decide +kernel

private theorem box30378_10_gram26_run : box30378_10_gram10_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_10_gram26_run0 :=
  box30378_10_gram26_run0_eq

private def box30378_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram26_run0 0 0 7 8 (185801805504874) false).map Grid.toRows)
private def box30378_10_gram26_left : Option (Grid 12) := box30378_10_gram26_leftRows.map Grid.ofRows
private theorem box30378_10_gram26_left_eq : splitChild? row30378Orientation.signs box30378_10_gram26_run0 0 0 7 8 (185801805504874) false = box30378_10_gram26_left := by decide +kernel

private def box30378_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram26_run0 0 0 7 8 (185801805504874) true).map Grid.toRows)
private def box30378_10_gram26_right : Option (Grid 12) := box30378_10_gram26_rightRows.map Grid.ofRows
private theorem box30378_10_gram26_right_eq : splitChild? row30378Orientation.signs box30378_10_gram26_run0 0 0 7 8 (185801805504874) true = box30378_10_gram26_right := by decide +kernel

private def box30378_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram26_left.bind (run row30378Orientation.signs 17 0x8093908696b798a7a073975375b853b831b875a8b3a8a59898a7b3a7a38763879783))).map Grid.toRows)
private def box30378_10_gram27_run0 : Option (Grid 12) := box30378_10_gram27_run0Rows.map Grid.ofRows
private theorem box30378_10_gram27_run0_eq : (box30378_10_gram26_left.bind (run row30378Orientation.signs 17 0x8093908696b798a7a073975375b853b831b875a8b3a8a59898a7b3a7a38763879783)) = box30378_10_gram27_run0 := by decide +kernel

private theorem box30378_10_gram27_run : box30378_10_gram26_left.bind (run row30378Orientation.signs 17 0x8093908696b798a7a073975375b853b831b875a8b3a8a59898a7b3a7a38763879783) = box30378_10_gram27_run0 :=
  box30378_10_gram27_run0_eq

private def box30378_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram27_run0 0 0 7 11 (43838377493623) false).map Grid.toRows)
private def box30378_10_gram27_left : Option (Grid 12) := box30378_10_gram27_leftRows.map Grid.ofRows
private theorem box30378_10_gram27_left_eq : splitChild? row30378Orientation.signs box30378_10_gram27_run0 0 0 7 11 (43838377493623) false = box30378_10_gram27_left := by decide +kernel

private def box30378_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram27_run0 0 0 7 11 (43838377493623) true).map Grid.toRows)
private def box30378_10_gram27_right : Option (Grid 12) := box30378_10_gram27_rightRows.map Grid.ofRows
private theorem box30378_10_gram27_right_eq : splitChild? row30378Orientation.signs box30378_10_gram27_run0 0 0 7 11 (43838377493623) true = box30378_10_gram27_right := by decide +kernel

private def box30378_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram27_left.bind (run row30378Orientation.signs 20 0x8093608298a790868093978398a7978398a771869086b09397836082613096b786b798a797836082))).map Grid.toRows)
private def box30378_10_gram28_run0 : Option (Grid 12) := box30378_10_gram28_run0Rows.map Grid.ofRows
private theorem box30378_10_gram28_run0_eq : (box30378_10_gram27_left.bind (run row30378Orientation.signs 20 0x8093608298a790868093978398a7978398a771869086b09397836082613096b786b798a797836082)) = box30378_10_gram28_run0 := by decide +kernel

private theorem box30378_10_gram28_run : box30378_10_gram27_left.bind (run row30378Orientation.signs 20 0x8093608298a790868093978398a7978398a771869086b09397836082613096b786b798a797836082) = box30378_10_gram28_run0 :=
  box30378_10_gram28_run0_eq

private def box30378_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram28_run0 0 0 7 8 (175940384747424) false).map Grid.toRows)
private def box30378_10_gram28_left : Option (Grid 12) := box30378_10_gram28_leftRows.map Grid.ofRows
private theorem box30378_10_gram28_left_eq : splitChild? row30378Orientation.signs box30378_10_gram28_run0 0 0 7 8 (175940384747424) false = box30378_10_gram28_left := by decide +kernel

private def box30378_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram28_run0 0 0 7 8 (175940384747424) true).map Grid.toRows)
private def box30378_10_gram28_right : Option (Grid 12) := box30378_10_gram28_rightRows.map Grid.ofRows
private theorem box30378_10_gram28_right_eq : splitChild? row30378Orientation.signs box30378_10_gram28_run0 0 0 7 8 (175940384747424) true = box30378_10_gram28_right := by decide +kernel

private def box30378_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram28_left.bind (run row30378Orientation.signs 32 0x504150b840b75497b08774867086b076978380736082705171b0648071ba84a974a995b898a764977086b076b0a380935093978370836082a0b1a0514051a1b0a1b798a75497a587a0869086b09380935093a9839783a063715371b0b4a974a995b875b853b875a8b3a886b7a5b798a763a7a697b097ba87a987a687b387a38763877086b07697837083))).map Grid.toRows)
private def box30378_10_gram29_run0 : Option (Grid 12) := box30378_10_gram29_run0Rows.map Grid.ofRows
private theorem box30378_10_gram29_run0_eq : (box30378_10_gram28_left.bind (run row30378Orientation.signs 32 0x504150b840b75497b08774867086b076978380736082705171b0648071ba84a974a995b898a764977086b076b0a380935093978370836082a0b1a0514051a1b0a1b798a75497a587a0869086b09380935093a9839783a063715371b0b4a974a995b875b853b875a8b3a886b7a5b798a763a7a697b097ba87a987a687b387a38763877086b07697837083)) = box30378_10_gram29_run0 := by decide +kernel

private def box30378_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram29_run0.bind (run row30378Orientation.signs 32 0x504150b840b75497b08774867086b076978380736082705171b0648071ba84a974a995b898a764977086b076b0a380935093978370836082a0b1a0514051a1b0a1b798a75497a587a086))).map Grid.toRows)
private def box30378_10_gram29_run32 : Option (Grid 12) := box30378_10_gram29_run32Rows.map Grid.ofRows
private theorem box30378_10_gram29_run32_eq : (box30378_10_gram29_run0.bind (run row30378Orientation.signs 32 0x504150b840b75497b08774867086b076978380736082705171b0648071ba84a974a995b898a764977086b076b0a380935093978370836082a0b1a0514051a1b0a1b798a75497a587a086)) = box30378_10_gram29_run32 := by decide +kernel

private def box30378_10_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram29_run32.bind (run row30378Orientation.signs 5 0x504150b840b75497b087))).map Grid.toRows)
private def box30378_10_gram29_run64 : Option (Grid 12) := box30378_10_gram29_run64Rows.map Grid.ofRows
private theorem box30378_10_gram29_run64_eq : (box30378_10_gram29_run32.bind (run row30378Orientation.signs 5 0x504150b840b75497b087)) = box30378_10_gram29_run64 := by decide +kernel

private theorem box30378_10_gram29_run : box30378_10_gram28_left.bind (run row30378Orientation.signs 69 0x504150b840b75497b08774867086b076978380736082705171b0648071ba84a974a995b898a764977086b076b0a380935093978370836082a0b1a0514051a1b0a1b798a75497a587a0869086b09380935093a9839783a063715371b0b4a974a995b875b853b875a8b3a886b7a5b798a763a7a697b097ba87a987a687b387a38763877086b07697837083) = box30378_10_gram29_run64 :=
  run_from_eq row30378Orientation.signs 32 37 0x504150b840b75497b08774867086b076978380736082705171b0648071ba84a974a995b898a764977086b076b0a380935093978370836082a0b1a0514051a1b0a1b798a75497a587a0869086b09380935093a9839783a063715371b0b4a974a995b875b853b875a8b3a886b7a5b798a763a7a697b097ba87a987a687b387a38763877086b07697837083 box30378_10_gram29_run0_eq (run_from_eq row30378Orientation.signs 32 5 0x504150b840b75497b08774867086b076978380736082705171b0648071ba84a974a995b898a764977086b076b0a380935093978370836082a0b1a0514051a1b0a1b798a75497a587a086 box30378_10_gram29_run32_eq (box30378_10_gram29_run64_eq))

def box30378_10_gram29 : Tree 12 := .close 69 0x504150b840b75497b08774867086b076978380736082705171b0648071ba84a974a995b898a764977086b076b0a380935093978370836082a0b1a0514051a1b0a1b798a75497a587a0869086b09380935093a9839783a063715371b0b4a974a995b875b853b875a8b3a886b7a5b798a763a7a697b097ba87a987a687b387a38763877086b07697837083
private theorem box30378_10_gram29_checked : box30378_10_gram29.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box30378_10_gram29_run (by decide +kernel)

private def box30378_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram28_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_10_gram30_run0 : Option (Grid 12) := box30378_10_gram30_run0Rows.map Grid.ofRows
private theorem box30378_10_gram30_run0_eq : (box30378_10_gram28_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_10_gram30_run0 := by decide +kernel

private theorem box30378_10_gram30_run : box30378_10_gram28_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_10_gram30_run0 :=
  box30378_10_gram30_run0_eq

def box30378_10_gram30 : Tree 12 := .close 1 0x8076
private theorem box30378_10_gram30_checked : box30378_10_gram30.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box30378_10_gram30_run (by decide +kernel)

def box30378_10_gram28 : Tree 12 := .split 20 0x8093608298a790868093978398a7978398a771869086b09397836082613096b786b798a797836082 7 8 (175940384747424) box30378_10_gram29 box30378_10_gram30
private theorem box30378_10_gram28_checked : box30378_10_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box30378_10_gram28_run box30378_10_gram28_left_eq box30378_10_gram28_right_eq box30378_10_gram29_checked box30378_10_gram30_checked

private def box30378_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram27_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_10_gram31_run0 : Option (Grid 12) := box30378_10_gram31_run0Rows.map Grid.ofRows
private theorem box30378_10_gram31_run0_eq : (box30378_10_gram27_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_10_gram31_run0 := by decide +kernel

private theorem box30378_10_gram31_run : box30378_10_gram27_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_10_gram31_run0 :=
  box30378_10_gram31_run0_eq

def box30378_10_gram31 : Tree 12 := .close 1 0xb087
private theorem box30378_10_gram31_checked : box30378_10_gram31.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box30378_10_gram31_run (by decide +kernel)

def box30378_10_gram27 : Tree 12 := .split 17 0x8093908696b798a7a073975375b853b831b875a8b3a8a59898a7b3a7a38763879783 7 11 (43838377493623) box30378_10_gram28 box30378_10_gram31
private theorem box30378_10_gram27_checked : box30378_10_gram27.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box30378_10_gram27_run box30378_10_gram27_left_eq box30378_10_gram27_right_eq box30378_10_gram28_checked box30378_10_gram31_checked

private def box30378_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram26_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_10_gram32_run0 : Option (Grid 12) := box30378_10_gram32_run0Rows.map Grid.ofRows
private theorem box30378_10_gram32_run0_eq : (box30378_10_gram26_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_10_gram32_run0 := by decide +kernel

private theorem box30378_10_gram32_run : box30378_10_gram26_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_10_gram32_run0 :=
  box30378_10_gram32_run0_eq

def box30378_10_gram32 : Tree 12 := .close 1 0x8076
private theorem box30378_10_gram32_checked : box30378_10_gram32.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box30378_10_gram32_run (by decide +kernel)

def box30378_10_gram26 : Tree 12 := .split 1 0x98b7 7 8 (185801805504874) box30378_10_gram27 box30378_10_gram32
theorem box30378_10_gram26_checked : box30378_10_gram26.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box30378_10_gram26_run box30378_10_gram26_left_eq box30378_10_gram26_right_eq box30378_10_gram27_checked box30378_10_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
