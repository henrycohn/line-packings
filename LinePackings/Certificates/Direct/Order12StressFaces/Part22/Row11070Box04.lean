module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11070_4_start : Option (Grid 12) := box11070_4_startRows.map Grid.ofRows
private theorem box11070_4_start_eq : (some (angleStart row11070Pattern row11070Cuts (205265626766245, 205635062673177))) = box11070_4_start := by decide +kernel

private def box11070_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_start.bind (run row11070Orientation.signs 5 0x214040212140a6b97452))).map Grid.toRows)
private def box11070_4_gram0_run0 : Option (Grid 12) := box11070_4_gram0_run0Rows.map Grid.ofRows
private theorem box11070_4_gram0_run0_eq : (box11070_4_start.bind (run row11070Orientation.signs 5 0x214040212140a6b97452)) = box11070_4_gram0_run0 := by decide +kernel

private theorem box11070_4_gram0_run : box11070_4_start.bind (run row11070Orientation.signs 5 0x214040212140a6b97452) = box11070_4_gram0_run0 :=
  box11070_4_gram0_run0_eq

private def box11070_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram0_run0 0 0 4 5 (111770001300543) false).map Grid.toRows)
private def box11070_4_gram0_left : Option (Grid 12) := box11070_4_gram0_leftRows.map Grid.ofRows
private theorem box11070_4_gram0_left_eq : splitChild? row11070Orientation.signs box11070_4_gram0_run0 0 0 4 5 (111770001300543) false = box11070_4_gram0_left := by decide +kernel

private def box11070_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram0_run0 0 0 4 5 (111770001300543) true).map Grid.toRows)
private def box11070_4_gram0_right : Option (Grid 12) := box11070_4_gram0_rightRows.map Grid.ofRows
private theorem box11070_4_gram0_right_eq : splitChild? row11070Orientation.signs box11070_4_gram0_run0 0 0 4 5 (111770001300543) true = box11070_4_gram0_right := by decide +kernel

private theorem box11070_4_gram1_run : box11070_4_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_4_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_4_gram0_left

private def box11070_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram0_left 0 0 6 10 (-124692501956673) false).map Grid.toRows)
private def box11070_4_gram1_left : Option (Grid 12) := box11070_4_gram1_leftRows.map Grid.ofRows
private theorem box11070_4_gram1_left_eq : splitChild? row11070Orientation.signs box11070_4_gram0_left 0 0 6 10 (-124692501956673) false = box11070_4_gram1_left := by decide +kernel

private def box11070_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram0_left 0 0 6 10 (-124692501956673) true).map Grid.toRows)
private def box11070_4_gram1_right : Option (Grid 12) := box11070_4_gram1_rightRows.map Grid.ofRows
private theorem box11070_4_gram1_right_eq : splitChild? row11070Orientation.signs box11070_4_gram0_left 0 0 6 10 (-124692501956673) true = box11070_4_gram1_right := by decide +kernel

private theorem box11070_4_gram2_run : box11070_4_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_4_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_4_gram1_left

private def box11070_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram1_left 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box11070_4_gram2_left : Option (Grid 12) := box11070_4_gram2_leftRows.map Grid.ofRows
private theorem box11070_4_gram2_left_eq : splitChild? row11070Orientation.signs box11070_4_gram1_left 0 0 4 5 (64837470614226) false = box11070_4_gram2_left := by decide +kernel

private def box11070_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram1_left 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box11070_4_gram2_right : Option (Grid 12) := box11070_4_gram2_rightRows.map Grid.ofRows
private theorem box11070_4_gram2_right_eq : splitChild? row11070Orientation.signs box11070_4_gram1_left 0 0 4 5 (64837470614226) true = box11070_4_gram2_right := by decide +kernel

private def box11070_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram2_left.bind (run row11070Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box11070_4_gram3_run0 : Option (Grid 12) := box11070_4_gram3_run0Rows.map Grid.ofRows
private theorem box11070_4_gram3_run0_eq : (box11070_4_gram2_left.bind (run row11070Orientation.signs 1 0x65a4)) = box11070_4_gram3_run0 := by decide +kernel

private theorem box11070_4_gram3_run : box11070_4_gram2_left.bind (run row11070Orientation.signs 1 0x65a4) = box11070_4_gram3_run0 :=
  box11070_4_gram3_run0_eq

private def box11070_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram3_run0 0 0 6 10 (-165163782314925) false).map Grid.toRows)
private def box11070_4_gram3_left : Option (Grid 12) := box11070_4_gram3_leftRows.map Grid.ofRows
private theorem box11070_4_gram3_left_eq : splitChild? row11070Orientation.signs box11070_4_gram3_run0 0 0 6 10 (-165163782314925) false = box11070_4_gram3_left := by decide +kernel

private def box11070_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram3_run0 0 0 6 10 (-165163782314925) true).map Grid.toRows)
private def box11070_4_gram3_right : Option (Grid 12) := box11070_4_gram3_rightRows.map Grid.ofRows
private theorem box11070_4_gram3_right_eq : splitChild? row11070Orientation.signs box11070_4_gram3_run0 0 0 6 10 (-165163782314925) true = box11070_4_gram3_right := by decide +kernel

private def box11070_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_4_gram4_run0 : Option (Grid 12) := box11070_4_gram4_run0Rows.map Grid.ofRows
private theorem box11070_4_gram4_run0_eq : (box11070_4_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264)) = box11070_4_gram4_run0 := by decide +kernel

private theorem box11070_4_gram4_run : box11070_4_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264) = box11070_4_gram4_run0 :=
  box11070_4_gram4_run0_eq

def box11070_4_gram4 : Tree 12 := .close 7 0x9486869484a2849686a582a5a264
private theorem box11070_4_gram4_checked : box11070_4_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_4_gram4_run (by decide +kernel)

private def box11070_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram3_right.bind (run row11070Orientation.signs 3 0x84a9b4a6a964))).map Grid.toRows)
private def box11070_4_gram5_run0 : Option (Grid 12) := box11070_4_gram5_run0Rows.map Grid.ofRows
private theorem box11070_4_gram5_run0_eq : (box11070_4_gram3_right.bind (run row11070Orientation.signs 3 0x84a9b4a6a964)) = box11070_4_gram5_run0 := by decide +kernel

private theorem box11070_4_gram5_run : box11070_4_gram3_right.bind (run row11070Orientation.signs 3 0x84a9b4a6a964) = box11070_4_gram5_run0 :=
  box11070_4_gram5_run0_eq

private def box11070_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram5_run0 0 0 4 5 (41371205271068) false).map Grid.toRows)
private def box11070_4_gram5_left : Option (Grid 12) := box11070_4_gram5_leftRows.map Grid.ofRows
private theorem box11070_4_gram5_left_eq : splitChild? row11070Orientation.signs box11070_4_gram5_run0 0 0 4 5 (41371205271068) false = box11070_4_gram5_left := by decide +kernel

private def box11070_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram5_run0 0 0 4 5 (41371205271068) true).map Grid.toRows)
private def box11070_4_gram5_right : Option (Grid 12) := box11070_4_gram5_rightRows.map Grid.ofRows
private theorem box11070_4_gram5_right_eq : splitChild? row11070Orientation.signs box11070_4_gram5_run0 0 0 4 5 (41371205271068) true = box11070_4_gram5_right := by decide +kernel

private def box11070_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram5_left.bind (run row11070Orientation.signs 5 0x975474baa76586949564))).map Grid.toRows)
private def box11070_4_gram6_run0 : Option (Grid 12) := box11070_4_gram6_run0Rows.map Grid.ofRows
private theorem box11070_4_gram6_run0_eq : (box11070_4_gram5_left.bind (run row11070Orientation.signs 5 0x975474baa76586949564)) = box11070_4_gram6_run0 := by decide +kernel

private theorem box11070_4_gram6_run : box11070_4_gram5_left.bind (run row11070Orientation.signs 5 0x975474baa76586949564) = box11070_4_gram6_run0 :=
  box11070_4_gram6_run0_eq

private def box11070_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram6_run0 0 0 6 10 (-144928142135799) false).map Grid.toRows)
private def box11070_4_gram6_left : Option (Grid 12) := box11070_4_gram6_leftRows.map Grid.ofRows
private theorem box11070_4_gram6_left_eq : splitChild? row11070Orientation.signs box11070_4_gram6_run0 0 0 6 10 (-144928142135799) false = box11070_4_gram6_left := by decide +kernel

private def box11070_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram6_run0 0 0 6 10 (-144928142135799) true).map Grid.toRows)
private def box11070_4_gram6_right : Option (Grid 12) := box11070_4_gram6_rightRows.map Grid.ofRows
private theorem box11070_4_gram6_right_eq : splitChild? row11070Orientation.signs box11070_4_gram6_run0 0 0 6 10 (-144928142135799) true = box11070_4_gram6_right := by decide +kernel

private def box11070_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram6_left.bind (run row11070Orientation.signs 10 0x97859564876197ba76ba86a9b9a6a76565a4a964))).map Grid.toRows)
private def box11070_4_gram7_run0 : Option (Grid 12) := box11070_4_gram7_run0Rows.map Grid.ofRows
private theorem box11070_4_gram7_run0_eq : (box11070_4_gram6_left.bind (run row11070Orientation.signs 10 0x97859564876197ba76ba86a9b9a6a76565a4a964)) = box11070_4_gram7_run0 := by decide +kernel

private theorem box11070_4_gram7_run : box11070_4_gram6_left.bind (run row11070Orientation.signs 10 0x97859564876197ba76ba86a9b9a6a76565a4a964) = box11070_4_gram7_run0 :=
  box11070_4_gram7_run0_eq

def box11070_4_gram7 : Tree 12 := .close 10 0x97859564876197ba76ba86a9b9a6a76565a4a964
private theorem box11070_4_gram7_checked : box11070_4_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_4_gram7_run (by decide +kernel)

private def box11070_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a76565a4a964))).map Grid.toRows)
private def box11070_4_gram8_run0 : Option (Grid 12) := box11070_4_gram8_run0Rows.map Grid.ofRows
private theorem box11070_4_gram8_run0_eq : (box11070_4_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a76565a4a964)) = box11070_4_gram8_run0 := by decide +kernel

private theorem box11070_4_gram8_run : box11070_4_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a76565a4a964) = box11070_4_gram8_run0 :=
  box11070_4_gram8_run0_eq

def box11070_4_gram8 : Tree 12 := .close 18 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a76565a4a964
private theorem box11070_4_gram8_checked : box11070_4_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_4_gram8_run (by decide +kernel)

def box11070_4_gram6 : Tree 12 := .split 5 0x975474baa76586949564 6 10 (-144928142135799) box11070_4_gram7 box11070_4_gram8
private theorem box11070_4_gram6_checked : box11070_4_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_4_gram6_run box11070_4_gram6_left_eq box11070_4_gram6_right_eq box11070_4_gram7_checked box11070_4_gram8_checked

private def box11070_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram5_right.bind (run row11070Orientation.signs 32 0xa7427432a2714321213043103210a7b9a7b697857685a1545142876140212130321097ba86a98694217495649754765484a2a75274a582a5a765746565a49564a254))).map Grid.toRows)
private def box11070_4_gram9_run0 : Option (Grid 12) := box11070_4_gram9_run0Rows.map Grid.ofRows
private theorem box11070_4_gram9_run0_eq : (box11070_4_gram5_right.bind (run row11070Orientation.signs 32 0xa7427432a2714321213043103210a7b9a7b697857685a1545142876140212130321097ba86a98694217495649754765484a2a75274a582a5a765746565a49564a254)) = box11070_4_gram9_run0 := by decide +kernel

private def box11070_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram9_run0.bind (run row11070Orientation.signs 1 0xa742))).map Grid.toRows)
private def box11070_4_gram9_run32 : Option (Grid 12) := box11070_4_gram9_run32Rows.map Grid.ofRows
private theorem box11070_4_gram9_run32_eq : (box11070_4_gram9_run0.bind (run row11070Orientation.signs 1 0xa742)) = box11070_4_gram9_run32 := by decide +kernel

private theorem box11070_4_gram9_run : box11070_4_gram5_right.bind (run row11070Orientation.signs 33 0xa7427432a2714321213043103210a7b9a7b697857685a1545142876140212130321097ba86a98694217495649754765484a2a75274a582a5a765746565a49564a254) = box11070_4_gram9_run32 :=
  run_from_eq row11070Orientation.signs 32 1 0xa7427432a2714321213043103210a7b9a7b697857685a1545142876140212130321097ba86a98694217495649754765484a2a75274a582a5a765746565a49564a254 box11070_4_gram9_run0_eq (box11070_4_gram9_run32_eq)

def box11070_4_gram9 : Tree 12 := .close 33 0xa7427432a2714321213043103210a7b9a7b697857685a1545142876140212130321097ba86a98694217495649754765484a2a75274a582a5a765746565a49564a254
private theorem box11070_4_gram9_checked : box11070_4_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11070_4_gram9_run (by decide +kernel)

def box11070_4_gram5 : Tree 12 := .split 3 0x84a9b4a6a964 4 5 (41371205271068) box11070_4_gram6 box11070_4_gram9
private theorem box11070_4_gram5_checked : box11070_4_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_4_gram5_run box11070_4_gram5_left_eq box11070_4_gram5_right_eq box11070_4_gram6_checked box11070_4_gram9_checked

def box11070_4_gram3 : Tree 12 := .split 1 0x65a4 6 10 (-165163782314925) box11070_4_gram4 box11070_4_gram5
private theorem box11070_4_gram3_checked : box11070_4_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_4_gram3_run box11070_4_gram3_left_eq box11070_4_gram3_right_eq box11070_4_gram4_checked box11070_4_gram5_checked

private def box11070_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram2_right.bind (run row11070Orientation.signs 32 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a3427432713242318470874021304310321084752174a76476547043437274327132403143212130321074a52174a76476544372743243212130321074a52174a7427432703243212130321074a52174a742743243212130321074a521749754a742a341742121304310321074a521744372a172a742742140212130321074a5a742742121303210217474a5a76565a4a2547452))).map Grid.toRows)
private def box11070_4_gram10_run0 : Option (Grid 12) := box11070_4_gram10_run0Rows.map Grid.ofRows
private theorem box11070_4_gram10_run0_eq : (box11070_4_gram2_right.bind (run row11070Orientation.signs 32 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a3427432713242318470874021304310321084752174a76476547043437274327132403143212130321074a52174a76476544372743243212130321074a52174a7427432703243212130321074a52174a742743243212130321074a521749754a742a341742121304310321074a521744372a172a742742140212130321074a5a742742121303210217474a5a76565a4a2547452)) = box11070_4_gram10_run0 := by decide +kernel

private def box11070_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram10_run0.bind (run row11070Orientation.signs 32 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a3427432713242318470874021304310321084752174a76476547043437274327132403143212130321074a52174a76476544372743243212130321074a52174a7427432703243212130321074a52174a7427432))).map Grid.toRows)
private def box11070_4_gram10_run32 : Option (Grid 12) := box11070_4_gram10_run32Rows.map Grid.ofRows
private theorem box11070_4_gram10_run32_eq : (box11070_4_gram10_run0.bind (run row11070Orientation.signs 32 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a3427432713242318470874021304310321084752174a76476547043437274327132403143212130321074a52174a76476544372743243212130321074a52174a7427432703243212130321074a52174a7427432)) = box11070_4_gram10_run32 := by decide +kernel

private def box11070_4_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram10_run32.bind (run row11070Orientation.signs 28 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a342743271324231847087402130431032108475))).map Grid.toRows)
private def box11070_4_gram10_run64 : Option (Grid 12) := box11070_4_gram10_run64Rows.map Grid.ofRows
private theorem box11070_4_gram10_run64_eq : (box11070_4_gram10_run32.bind (run row11070Orientation.signs 28 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a342743271324231847087402130431032108475)) = box11070_4_gram10_run64 := by decide +kernel

private theorem box11070_4_gram10_run : box11070_4_gram2_right.bind (run row11070Orientation.signs 92 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a3427432713242318470874021304310321084752174a76476547043437274327132403143212130321074a52174a76476544372743243212130321074a52174a7427432703243212130321074a52174a742743243212130321074a521749754a742a341742121304310321074a521744372a172a742742140212130321074a5a742742121303210217474a5a76565a4a2547452) = box11070_4_gram10_run64 :=
  run_from_eq row11070Orientation.signs 32 60 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a3427432713242318470874021304310321084752174a76476547043437274327132403143212130321074a52174a76476544372743243212130321074a52174a7427432703243212130321074a52174a742743243212130321074a521749754a742a341742121304310321074a521744372a172a742742140212130321074a5a742742121303210217474a5a76565a4a2547452 box11070_4_gram10_run0_eq (run_from_eq row11070Orientation.signs 32 28 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a3427432713242318470874021304310321084752174a76476547043437274327132403143212130321074a52174a76476544372743243212130321074a52174a7427432703243212130321074a52174a7427432 box11070_4_gram10_run32_eq (box11070_4_gram10_run64_eq))

def box11070_4_gram10 : Tree 12 := .close 92 0x978393a2a3729732321097ba93a8a7b692867685869465742174a25484738273a3724372a3427432713242318470874021304310321084752174a76476547043437274327132403143212130321074a52174a76476544372743243212130321074a52174a7427432703243212130321074a52174a742743243212130321074a521749754a742a341742121304310321074a521744372a172a742742140212130321074a5a742742121303210217474a5a76565a4a2547452
private theorem box11070_4_gram10_checked : box11070_4_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box11070_4_gram10_run (by decide +kernel)

def box11070_4_gram2 : Tree 12 := .split 0 0x0 4 5 (64837470614226) box11070_4_gram3 box11070_4_gram10
private theorem box11070_4_gram2_checked : box11070_4_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_4_gram2_run box11070_4_gram2_left_eq box11070_4_gram2_right_eq box11070_4_gram3_checked box11070_4_gram10_checked

private def box11070_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box11070_4_gram11_run0 : Option (Grid 12) := box11070_4_gram11_run0Rows.map Grid.ofRows
private theorem box11070_4_gram11_run0_eq : (box11070_4_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6)) = box11070_4_gram11_run0 := by decide +kernel

private theorem box11070_4_gram11_run : box11070_4_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6) = box11070_4_gram11_run0 :=
  box11070_4_gram11_run0_eq

private def box11070_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram11_run0 0 0 4 5 (64837470614226) false).map Grid.toRows)
private def box11070_4_gram11_left : Option (Grid 12) := box11070_4_gram11_leftRows.map Grid.ofRows
private theorem box11070_4_gram11_left_eq : splitChild? row11070Orientation.signs box11070_4_gram11_run0 0 0 4 5 (64837470614226) false = box11070_4_gram11_left := by decide +kernel

private def box11070_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram11_run0 0 0 4 5 (64837470614226) true).map Grid.toRows)
private def box11070_4_gram11_right : Option (Grid 12) := box11070_4_gram11_rightRows.map Grid.ofRows
private theorem box11070_4_gram11_right_eq : splitChild? row11070Orientation.signs box11070_4_gram11_run0 0 0 4 5 (64837470614226) true = box11070_4_gram11_right := by decide +kernel

private def box11070_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram11_left.bind (run row11070Orientation.signs 3 0x74a582a5a254))).map Grid.toRows)
private def box11070_4_gram12_run0 : Option (Grid 12) := box11070_4_gram12_run0Rows.map Grid.ofRows
private theorem box11070_4_gram12_run0_eq : (box11070_4_gram11_left.bind (run row11070Orientation.signs 3 0x74a582a5a254)) = box11070_4_gram12_run0 := by decide +kernel

private theorem box11070_4_gram12_run : box11070_4_gram11_left.bind (run row11070Orientation.signs 3 0x74a582a5a254) = box11070_4_gram12_run0 :=
  box11070_4_gram12_run0_eq

private def box11070_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram12_run0 0 0 6 10 (-84221221598421) false).map Grid.toRows)
private def box11070_4_gram12_left : Option (Grid 12) := box11070_4_gram12_leftRows.map Grid.ofRows
private theorem box11070_4_gram12_left_eq : splitChild? row11070Orientation.signs box11070_4_gram12_run0 0 0 6 10 (-84221221598421) false = box11070_4_gram12_left := by decide +kernel

private def box11070_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_4_gram12_run0 0 0 6 10 (-84221221598421) true).map Grid.toRows)
private def box11070_4_gram12_right : Option (Grid 12) := box11070_4_gram12_rightRows.map Grid.ofRows
private theorem box11070_4_gram12_right_eq : splitChild? row11070Orientation.signs box11070_4_gram12_run0 0 0 6 10 (-84221221598421) true = box11070_4_gram12_right := by decide +kernel

private def box11070_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram12_left.bind (run row11070Orientation.signs 30 0x65a8a8b6b875b5a487baa8b986a9a6b8b5a8b486b875a7658742b5a87685b87582548742b8a9b5a865a8b8a6b89684968265658286a9869484a9a964))).map Grid.toRows)
private def box11070_4_gram13_run0 : Option (Grid 12) := box11070_4_gram13_run0Rows.map Grid.ofRows
private theorem box11070_4_gram13_run0_eq : (box11070_4_gram12_left.bind (run row11070Orientation.signs 30 0x65a8a8b6b875b5a487baa8b986a9a6b8b5a8b486b875a7658742b5a87685b87582548742b8a9b5a865a8b8a6b89684968265658286a9869484a9a964)) = box11070_4_gram13_run0 := by decide +kernel

private theorem box11070_4_gram13_run : box11070_4_gram12_left.bind (run row11070Orientation.signs 30 0x65a8a8b6b875b5a487baa8b986a9a6b8b5a8b486b875a7658742b5a87685b87582548742b8a9b5a865a8b8a6b89684968265658286a9869484a9a964) = box11070_4_gram13_run0 :=
  box11070_4_gram13_run0_eq

def box11070_4_gram13 : Tree 12 := .close 30 0x65a8a8b6b875b5a487baa8b986a9a6b8b5a8b486b875a7658742b5a87685b87582548742b8a9b5a865a8b8a6b89684968265658286a9869484a9a964
private theorem box11070_4_gram13_checked : box11070_4_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_4_gram13_run (by decide +kernel)

private def box11070_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram12_right.bind (run row11070Orientation.signs 18 0xa9b8b8758742b5a88496b8758265b5a48761b8a9b5a865a8b8a6b4a681a6b89686a9a964))).map Grid.toRows)
private def box11070_4_gram14_run0 : Option (Grid 12) := box11070_4_gram14_run0Rows.map Grid.ofRows
private theorem box11070_4_gram14_run0_eq : (box11070_4_gram12_right.bind (run row11070Orientation.signs 18 0xa9b8b8758742b5a88496b8758265b5a48761b8a9b5a865a8b8a6b4a681a6b89686a9a964)) = box11070_4_gram14_run0 := by decide +kernel

private theorem box11070_4_gram14_run : box11070_4_gram12_right.bind (run row11070Orientation.signs 18 0xa9b8b8758742b5a88496b8758265b5a48761b8a9b5a865a8b8a6b4a681a6b89686a9a964) = box11070_4_gram14_run0 :=
  box11070_4_gram14_run0_eq

def box11070_4_gram14 : Tree 12 := .close 18 0xa9b8b8758742b5a88496b8758265b5a48761b8a9b5a865a8b8a6b4a681a6b89686a9a964
private theorem box11070_4_gram14_checked : box11070_4_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box11070_4_gram14_run (by decide +kernel)

def box11070_4_gram12 : Tree 12 := .split 3 0x74a582a5a254 6 10 (-84221221598421) box11070_4_gram13 box11070_4_gram14
private theorem box11070_4_gram12_checked : box11070_4_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box11070_4_gram12_run box11070_4_gram12_left_eq box11070_4_gram12_right_eq box11070_4_gram13_checked box11070_4_gram14_checked

private def box11070_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram11_right.bind (run row11070Orientation.signs 32 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a34163214321874021306320321060a8b896849674a5768565742174a742a04274324031432187402130321086a974a5847586942174a74274324031432184702130321074a521744372a742704274327032403143212130321074a521744372a742742121304310321074a5a74274212130321021303210217474a5a7b5b5a4a2547452))).map Grid.toRows)
private def box11070_4_gram15_run0 : Option (Grid 12) := box11070_4_gram15_run0Rows.map Grid.ofRows
private theorem box11070_4_gram15_run0_eq : (box11070_4_gram11_right.bind (run row11070Orientation.signs 32 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a34163214321874021306320321060a8b896849674a5768565742174a742a04274324031432187402130321086a974a5847586942174a74274324031432184702130321074a521744372a742704274327032403143212130321074a521744372a742742121304310321074a5a74274212130321021303210217474a5a7b5b5a4a2547452)) = box11070_4_gram15_run0 := by decide +kernel

private def box11070_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram15_run0.bind (run row11070Orientation.signs 32 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a34163214321874021306320321060a8b896849674a5768565742174a742a04274324031432187402130321086a974a5847586942174a742743240314321847021303210))).map Grid.toRows)
private def box11070_4_gram15_run32 : Option (Grid 12) := box11070_4_gram15_run32Rows.map Grid.ofRows
private theorem box11070_4_gram15_run32_eq : (box11070_4_gram15_run0.bind (run row11070Orientation.signs 32 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a34163214321874021306320321060a8b896849674a5768565742174a742a04274324031432187402130321086a974a5847586942174a742743240314321847021303210)) = box11070_4_gram15_run32 := by decide +kernel

private def box11070_4_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram15_run32.bind (run row11070Orientation.signs 22 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a3416321))).map Grid.toRows)
private def box11070_4_gram15_run64 : Option (Grid 12) := box11070_4_gram15_run64Rows.map Grid.ofRows
private theorem box11070_4_gram15_run64_eq : (box11070_4_gram15_run32.bind (run row11070Orientation.signs 22 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a3416321)) = box11070_4_gram15_run64 := by decide +kernel

private theorem box11070_4_gram15_run : box11070_4_gram11_right.bind (run row11070Orientation.signs 86 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a34163214321874021306320321060a8b896849674a5768565742174a742a04274324031432187402130321086a974a5847586942174a74274324031432184702130321074a521744372a742704274327032403143212130321074a521744372a742742121304310321074a5a74274212130321021303210217474a5a7b5b5a4a2547452) = box11070_4_gram15_run64 :=
  run_from_eq row11070Orientation.signs 32 54 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a34163214321874021306320321060a8b896849674a5768565742174a742a04274324031432187402130321086a974a5847586942174a74274324031432184702130321074a521744372a742704274327032403143212130321074a521744372a742742121304310321074a5a74274212130321021303210217474a5a7b5b5a4a2547452 box11070_4_gram15_run0_eq (run_from_eq row11070Orientation.signs 32 22 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a34163214321874021306320321060a8b896849674a5768565742174a742a04274324031432187402130321086a974a5847586942174a742743240314321847021303210 box11070_4_gram15_run32_eq (box11070_4_gram15_run64_eq))

def box11070_4_gram15 : Tree 12 := .close 86 0xb873b372b8a9b3a993a8b276768572858265869493846574b864a36476548473827387434372a342a34163214321874021306320321060a8b896849674a5768565742174a742a04274324031432187402130321086a974a5847586942174a74274324031432184702130321074a521744372a742704274327032403143212130321074a521744372a742742121304310321074a5a74274212130321021303210217474a5a7b5b5a4a2547452
private theorem box11070_4_gram15_checked : box11070_4_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box11070_4_gram15_run (by decide +kernel)

def box11070_4_gram11 : Tree 12 := .split 1 0xb4a6 4 5 (64837470614226) box11070_4_gram12 box11070_4_gram15
private theorem box11070_4_gram11_checked : box11070_4_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_4_gram11_run box11070_4_gram11_left_eq box11070_4_gram11_right_eq box11070_4_gram12_checked box11070_4_gram15_checked

def box11070_4_gram1 : Tree 12 := .split 0 0x0 6 10 (-124692501956673) box11070_4_gram2 box11070_4_gram11
private theorem box11070_4_gram1_checked : box11070_4_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_4_gram1_run box11070_4_gram1_left_eq box11070_4_gram1_right_eq box11070_4_gram2_checked box11070_4_gram11_checked

private def box11070_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_4_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_4_gram16_run0 : Option (Grid 12) := box11070_4_gram16_run0Rows.map Grid.ofRows
private theorem box11070_4_gram16_run0_eq : (box11070_4_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_4_gram16_run0 := by decide +kernel

private theorem box11070_4_gram16_run : box11070_4_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_4_gram16_run0 :=
  box11070_4_gram16_run0_eq

def box11070_4_gram16 : Tree 12 := .close 1 0x42a5
private theorem box11070_4_gram16_checked : box11070_4_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_4_gram16_run (by decide +kernel)

def box11070_4_gram0 : Tree 12 := .split 5 0x214040212140a6b97452 4 5 (111770001300543) box11070_4_gram1 box11070_4_gram16
private theorem box11070_4_gram0_checked : box11070_4_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_4_start = true :=
  Tree.checkToFrom_split_eq box11070_4_gram0_run box11070_4_gram0_left_eq box11070_4_gram0_right_eq box11070_4_gram1_checked box11070_4_gram16_checked

def box11070_4 : CoherenceTree 12 := .box box11070_4_gram0

theorem box11070_4_checked : box11070_4.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11070_4_gram0)
    box11070_4_start_eq box11070_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
