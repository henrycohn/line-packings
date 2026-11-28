module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram730_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_2_gram746_run0 : Option (Grid 12) := box27686_2_gram746_run0Rows.map Grid.ofRows
private theorem box27686_2_gram746_run0_eq : (box27686_2_gram730_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_2_gram746_run0 := by decide +kernel

private theorem box27686_2_gram746_run : box27686_2_gram730_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_2_gram746_run0 :=
  box27686_2_gram746_run0_eq

private def box27686_2_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram746_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram746_left : Option (Grid 12) := box27686_2_gram746_leftRows.map Grid.ofRows
private theorem box27686_2_gram746_left_eq : splitChild? row27686Orientation.signs box27686_2_gram746_run0 0 0 1 10 (133219048460435) false = box27686_2_gram746_left := by decide +kernel

private def box27686_2_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram746_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram746_right : Option (Grid 12) := box27686_2_gram746_rightRows.map Grid.ofRows
private theorem box27686_2_gram746_right_eq : splitChild? row27686Orientation.signs box27686_2_gram746_run0 0 0 1 10 (133219048460435) true = box27686_2_gram746_right := by decide +kernel

private def box27686_2_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram746_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_2_gram747_run0 : Option (Grid 12) := box27686_2_gram747_run0Rows.map Grid.ofRows
private theorem box27686_2_gram747_run0_eq : (box27686_2_gram746_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_2_gram747_run0 := by decide +kernel

private theorem box27686_2_gram747_run : box27686_2_gram746_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_2_gram747_run0 :=
  box27686_2_gram747_run0_eq

private def box27686_2_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram747_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram747_left : Option (Grid 12) := box27686_2_gram747_leftRows.map Grid.ofRows
private theorem box27686_2_gram747_left_eq : splitChild? row27686Orientation.signs box27686_2_gram747_run0 0 0 3 7 (95169813882844) false = box27686_2_gram747_left := by decide +kernel

private def box27686_2_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram747_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram747_right : Option (Grid 12) := box27686_2_gram747_rightRows.map Grid.ofRows
private theorem box27686_2_gram747_right_eq : splitChild? row27686Orientation.signs box27686_2_gram747_run0 0 0 3 7 (95169813882844) true = box27686_2_gram747_right := by decide +kernel

private def box27686_2_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram747_left.bind (run row27686Orientation.signs 9 0x40313270923043a787a3a273a37170313270))).map Grid.toRows)
private def box27686_2_gram748_run0 : Option (Grid 12) := box27686_2_gram748_run0Rows.map Grid.ofRows
private theorem box27686_2_gram748_run0_eq : (box27686_2_gram747_left.bind (run row27686Orientation.signs 9 0x40313270923043a787a3a273a37170313270)) = box27686_2_gram748_run0 := by decide +kernel

private theorem box27686_2_gram748_run : box27686_2_gram747_left.bind (run row27686Orientation.signs 9 0x40313270923043a787a3a273a37170313270) = box27686_2_gram748_run0 :=
  box27686_2_gram748_run0_eq

private def box27686_2_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram748_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram748_left : Option (Grid 12) := box27686_2_gram748_leftRows.map Grid.ofRows
private theorem box27686_2_gram748_left_eq : splitChild? row27686Orientation.signs box27686_2_gram748_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram748_left := by decide +kernel

private def box27686_2_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram748_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram748_right : Option (Grid 12) := box27686_2_gram748_rightRows.map Grid.ofRows
private theorem box27686_2_gram748_right_eq : splitChild? row27686Orientation.signs box27686_2_gram748_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram748_right := by decide +kernel

private def box27686_2_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram748_left.bind (run row27686Orientation.signs 23 0x32a08193a27398405371403184a084903270984084a7a07380739143a072607287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_2_gram749_run0 : Option (Grid 12) := box27686_2_gram749_run0Rows.map Grid.ofRows
private theorem box27686_2_gram749_run0_eq : (box27686_2_gram748_left.bind (run row27686Orientation.signs 23 0x32a08193a27398405371403184a084903270984084a7a07380739143a072607287a175a1a4715471a37143717031)) = box27686_2_gram749_run0 := by decide +kernel

private theorem box27686_2_gram749_run : box27686_2_gram748_left.bind (run row27686Orientation.signs 23 0x32a08193a27398405371403184a084903270984084a7a07380739143a072607287a175a1a4715471a37143717031) = box27686_2_gram749_run0 :=
  box27686_2_gram749_run0_eq

private def box27686_2_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram749_run0 0 0 1 10 (121365217037355) false).map Grid.toRows)
private def box27686_2_gram749_left : Option (Grid 12) := box27686_2_gram749_leftRows.map Grid.ofRows
private theorem box27686_2_gram749_left_eq : splitChild? row27686Orientation.signs box27686_2_gram749_run0 0 0 1 10 (121365217037355) false = box27686_2_gram749_left := by decide +kernel

private def box27686_2_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram749_run0 0 0 1 10 (121365217037355) true).map Grid.toRows)
private def box27686_2_gram749_right : Option (Grid 12) := box27686_2_gram749_rightRows.map Grid.ofRows
private theorem box27686_2_gram749_right_eq : splitChild? row27686Orientation.signs box27686_2_gram749_run0 0 0 1 10 (121365217037355) true = box27686_2_gram749_right := by decide +kernel

private def box27686_2_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram749_left.bind (run row27686Orientation.signs 32 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a032a0a980a940984086b996b882a721a786a561a591749783a2738273217380739753a65376929672635287a185718471a05170519541503192a032a0a9409840632084938193a2735273a07380739753914360728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_2_gram750_run0 : Option (Grid 12) := box27686_2_gram750_run0Rows.map Grid.ofRows
private theorem box27686_2_gram750_run0_eq : (box27686_2_gram749_left.bind (run row27686Orientation.signs 32 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a032a0a980a940984086b996b882a721a786a561a591749783a2738273217380739753a65376929672635287a185718471a05170519541503192a032a0a9409840632084938193a2735273a07380739753914360728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320)) = box27686_2_gram750_run0 := by decide +kernel

private def box27686_2_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram750_run0.bind (run row27686Orientation.signs 32 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a032a0a980a940984086b996b882a721a786a561a591749783a2738273217380739753a65376929672635287a185718471a05170519541503192a032a0a9409840))).map Grid.toRows)
private def box27686_2_gram750_run32 : Option (Grid 12) := box27686_2_gram750_run32Rows.map Grid.ofRows
private theorem box27686_2_gram750_run32_eq : (box27686_2_gram750_run0.bind (run row27686Orientation.signs 32 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a032a0a980a940984086b996b882a721a786a561a591749783a2738273217380739753a65376929672635287a185718471a05170519541503192a032a0a9409840)) = box27686_2_gram750_run32 := by decide +kernel

private def box27686_2_gram750_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram750_run32.bind (run row27686Orientation.signs 17 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a0))).map Grid.toRows)
private def box27686_2_gram750_run64 : Option (Grid 12) := box27686_2_gram750_run64Rows.map Grid.ofRows
private theorem box27686_2_gram750_run64_eq : (box27686_2_gram750_run32.bind (run row27686Orientation.signs 17 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a0)) = box27686_2_gram750_run64 := by decide +kernel

private theorem box27686_2_gram750_run : box27686_2_gram749_left.bind (run row27686Orientation.signs 81 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a032a0a980a940984086b996b882a721a786a561a591749783a2738273217380739753a65376929672635287a185718471a05170519541503192a032a0a9409840632084938193a2735273a07380739753914360728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320) = box27686_2_gram750_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a032a0a980a940984086b996b882a721a786a561a591749783a2738273217380739753a65376929672635287a185718471a05170519541503192a032a0a9409840632084938193a2735273a07380739753914360728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320 box27686_2_gram750_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a032a0a980a940984086b996b882a721a786a561a591749783a2738273217380739753a65376929672635287a185718471a05170519541503192a032a0a9409840 box27686_2_gram750_run32_eq (box27686_2_gram750_run64_eq))

def box27686_2_gram750 : Tree 12 := .close 81 0x8621618086b961a960a996b861a5a685819382732173967260728571a621862192a032a0a980a940984086b996b882a721a786a561a591749783a2738273217380739753a65376929672635287a185718471a05170519541503192a032a0a9409840632084938193a2735273a07380739753914360728471537170519541403184a032a043a79174a9839783a273a07380735073765387a175a154a1a471a3716320
private theorem box27686_2_gram750_checked : box27686_2_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram749_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram750_run (by decide +kernel)

private def box27686_2_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram749_right.bind (run row27686Orientation.signs 17 0x817661a587a3a672a37276212130321021a761a5a271a621213032a721a761a5a371))).map Grid.toRows)
private def box27686_2_gram751_run0 : Option (Grid 12) := box27686_2_gram751_run0Rows.map Grid.ofRows
private theorem box27686_2_gram751_run0_eq : (box27686_2_gram749_right.bind (run row27686Orientation.signs 17 0x817661a587a3a672a37276212130321021a761a5a271a621213032a721a761a5a371)) = box27686_2_gram751_run0 := by decide +kernel

private theorem box27686_2_gram751_run : box27686_2_gram749_right.bind (run row27686Orientation.signs 17 0x817661a587a3a672a37276212130321021a761a5a271a621213032a721a761a5a371) = box27686_2_gram751_run0 :=
  box27686_2_gram751_run0_eq

def box27686_2_gram751 : Tree 12 := .close 17 0x817661a587a3a672a37276212130321021a761a5a271a621213032a721a761a5a371
private theorem box27686_2_gram751_checked : box27686_2_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram749_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram751_run (by decide +kernel)

def box27686_2_gram749 : Tree 12 := .split 23 0x32a08193a27398405371403184a084903270984084a7a07380739143a072607287a175a1a4715471a37143717031 1 10 (121365217037355) box27686_2_gram750 box27686_2_gram751
private theorem box27686_2_gram749_checked : box27686_2_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram748_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram749_run box27686_2_gram749_left_eq box27686_2_gram749_right_eq box27686_2_gram750_checked box27686_2_gram751_checked

private def box27686_2_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram748_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273817321738073a37287a18671762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635287a121306320321021a787a3a27352739753a3728471954132a097402130321021a7a273817321739143a0725371403132a043a7a97487a3a273a073a072607287a175a1a4715471a371437176517031))).map Grid.toRows)
private def box27686_2_gram752_run0 : Option (Grid 12) := box27686_2_gram752_run0Rows.map Grid.ofRows
private theorem box27686_2_gram752_run0_eq : (box27686_2_gram748_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273817321738073a37287a18671762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635287a121306320321021a787a3a27352739753a3728471954132a097402130321021a7a273817321739143a0725371403132a043a7a97487a3a273a073a072607287a175a1a4715471a371437176517031)) = box27686_2_gram752_run0 := by decide +kernel

private def box27686_2_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram752_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273817321738073a37287a18671762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635287a121306320321021a787a3a2735273))).map Grid.toRows)
private def box27686_2_gram752_run32 : Option (Grid 12) := box27686_2_gram752_run32Rows.map Grid.ofRows
private theorem box27686_2_gram752_run32_eq : (box27686_2_gram752_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273817321738073a37287a18671762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635287a121306320321021a787a3a2735273)) = box27686_2_gram752_run32 := by decide +kernel

private def box27686_2_gram752_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram752_run32.bind (run row27686Orientation.signs 24 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273))).map Grid.toRows)
private def box27686_2_gram752_run64 : Option (Grid 12) := box27686_2_gram752_run64Rows.map Grid.ofRows
private theorem box27686_2_gram752_run64_eq : (box27686_2_gram752_run32.bind (run row27686Orientation.signs 24 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273)) = box27686_2_gram752_run64 := by decide +kernel

private theorem box27686_2_gram752_run : box27686_2_gram748_right.bind (run row27686Orientation.signs 88 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273817321738073a37287a18671762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635287a121306320321021a787a3a27352739753a3728471954132a097402130321021a7a273817321739143a0725371403132a043a7a97487a3a273a073a072607287a175a1a4715471a371437176517031) = box27686_2_gram752_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273817321738073a37287a18671762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635287a121306320321021a787a3a27352739753a3728471954132a097402130321021a7a273817321739143a0725371403132a043a7a97487a3a273a073a072607287a175a1a4715471a371437176517031 box27686_2_gram752_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273817321738073a37287a18671762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635287a121306320321021a787a3a2735273 box27686_2_gram752_run32_eq (box27686_2_gram752_run64_eq))

def box27686_2_gram752 : Tree 12 := .close 88 0x409884a798b687a380a3a07380a2a382a372a0728732967186718261862176219840321096b821a7617587a3a2738273817321738073a37287a18671762198a084a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635287a121306320321021a787a3a27352739753a3728471954132a097402130321021a7a273817321739143a0725371403132a043a7a97487a3a273a073a072607287a175a1a4715471a371437176517031
private theorem box27686_2_gram752_checked : box27686_2_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram748_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram752_run (by decide +kernel)

def box27686_2_gram748 : Tree 12 := .split 9 0x40313270923043a787a3a273a37170313270 1 7 (-26534565652720) box27686_2_gram749 box27686_2_gram752
private theorem box27686_2_gram748_checked : box27686_2_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram747_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram748_run box27686_2_gram748_left_eq box27686_2_gram748_right_eq box27686_2_gram749_checked box27686_2_gram752_checked

private def box27686_2_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram747_right.bind (run row27686Orientation.signs 8 0x213021a7a273327043a732a7a3717031))).map Grid.toRows)
private def box27686_2_gram753_run0 : Option (Grid 12) := box27686_2_gram753_run0Rows.map Grid.ofRows
private theorem box27686_2_gram753_run0_eq : (box27686_2_gram747_right.bind (run row27686Orientation.signs 8 0x213021a7a273327043a732a7a3717031)) = box27686_2_gram753_run0 := by decide +kernel

private theorem box27686_2_gram753_run : box27686_2_gram747_right.bind (run row27686Orientation.signs 8 0x213021a7a273327043a732a7a3717031) = box27686_2_gram753_run0 :=
  box27686_2_gram753_run0_eq

private def box27686_2_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram753_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram753_left : Option (Grid 12) := box27686_2_gram753_leftRows.map Grid.ofRows
private theorem box27686_2_gram753_left_eq : splitChild? row27686Orientation.signs box27686_2_gram753_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram753_left := by decide +kernel

private def box27686_2_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram753_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram753_right : Option (Grid 12) := box27686_2_gram753_rightRows.map Grid.ofRows
private theorem box27686_2_gram753_right_eq : splitChild? row27686Orientation.signs box27686_2_gram753_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram753_right := by decide +kernel

private def box27686_2_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram753_left.bind (run row27686Orientation.signs 32 0x2186617582a38193a273a3728671a2717621a3212130321082a721a761a587a3a37287a1a271a621984021306120321021a7a27184a02130321021a7a2714031213084a732a721a787a3a07380739143a072607275a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_2_gram754_run0 : Option (Grid 12) := box27686_2_gram754_run0Rows.map Grid.ofRows
private theorem box27686_2_gram754_run0_eq : (box27686_2_gram753_left.bind (run row27686Orientation.signs 32 0x2186617582a38193a273a3728671a2717621a3212130321082a721a761a587a3a37287a1a271a621984021306120321021a7a27184a02130321021a7a2714031213084a732a721a787a3a07380739143a072607275a1a471a3714371a2717031)) = box27686_2_gram754_run0 := by decide +kernel

private def box27686_2_gram754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram754_run0.bind (run row27686Orientation.signs 16 0x2186617582a38193a273a3728671a2717621a3212130321082a721a761a587a3))).map Grid.toRows)
private def box27686_2_gram754_run32 : Option (Grid 12) := box27686_2_gram754_run32Rows.map Grid.ofRows
private theorem box27686_2_gram754_run32_eq : (box27686_2_gram754_run0.bind (run row27686Orientation.signs 16 0x2186617582a38193a273a3728671a2717621a3212130321082a721a761a587a3)) = box27686_2_gram754_run32 := by decide +kernel

private theorem box27686_2_gram754_run : box27686_2_gram753_left.bind (run row27686Orientation.signs 48 0x2186617582a38193a273a3728671a2717621a3212130321082a721a761a587a3a37287a1a271a621984021306120321021a7a27184a02130321021a7a2714031213084a732a721a787a3a07380739143a072607275a1a471a3714371a2717031) = box27686_2_gram754_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x2186617582a38193a273a3728671a2717621a3212130321082a721a761a587a3a37287a1a271a621984021306120321021a7a27184a02130321021a7a2714031213084a732a721a787a3a07380739143a072607275a1a471a3714371a2717031 box27686_2_gram754_run0_eq (box27686_2_gram754_run32_eq)

def box27686_2_gram754 : Tree 12 := .close 48 0x2186617582a38193a273a3728671a2717621a3212130321082a721a761a587a3a37287a1a271a621984021306120321021a7a27184a02130321021a7a2714031213084a732a721a787a3a07380739143a072607275a1a471a3714371a2717031
private theorem box27686_2_gram754_checked : box27686_2_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram753_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram754_run (by decide +kernel)

private def box27686_2_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram753_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_2_gram755_run0 : Option (Grid 12) := box27686_2_gram755_run0Rows.map Grid.ofRows
private theorem box27686_2_gram755_run0_eq : (box27686_2_gram753_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271)) = box27686_2_gram755_run0 := by decide +kernel

private theorem box27686_2_gram755_run : box27686_2_gram753_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a371a271) = box27686_2_gram755_run0 :=
  box27686_2_gram755_run0_eq

def box27686_2_gram755 : Tree 12 := .close 12 0x321021a7a273a372a27132712130321032a721a7a371a271
private theorem box27686_2_gram755_checked : box27686_2_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram753_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram755_run (by decide +kernel)

def box27686_2_gram753 : Tree 12 := .split 8 0x213021a7a273327043a732a7a3717031 1 7 (-26534565652720) box27686_2_gram754 box27686_2_gram755
private theorem box27686_2_gram753_checked : box27686_2_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram747_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram753_run box27686_2_gram753_left_eq box27686_2_gram753_right_eq box27686_2_gram754_checked box27686_2_gram755_checked

def box27686_2_gram747 : Tree 12 := .split 1 0xa471 3 7 (95169813882844) box27686_2_gram748 box27686_2_gram753
private theorem box27686_2_gram747_checked : box27686_2_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram747_run box27686_2_gram747_left_eq box27686_2_gram747_right_eq box27686_2_gram748_checked box27686_2_gram753_checked

private def box27686_2_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram746_right.bind (run row27686Orientation.signs 23 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a271213032a721a7a273a371))).map Grid.toRows)
private def box27686_2_gram756_run0 : Option (Grid 12) := box27686_2_gram756_run0Rows.map Grid.ofRows
private theorem box27686_2_gram756_run0_eq : (box27686_2_gram746_right.bind (run row27686Orientation.signs 23 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a271213032a721a7a273a371)) = box27686_2_gram756_run0 := by decide +kernel

private theorem box27686_2_gram756_run : box27686_2_gram746_right.bind (run row27686Orientation.signs 23 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a271213032a721a7a273a371) = box27686_2_gram756_run0 :=
  box27686_2_gram756_run0_eq

def box27686_2_gram756 : Tree 12 := .close 23 0x32a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a271213032a721a7a273a371
private theorem box27686_2_gram756_checked : box27686_2_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram756_run (by decide +kernel)

def box27686_2_gram746 : Tree 12 := .split 2 0x32707031 1 10 (133219048460435) box27686_2_gram747 box27686_2_gram756
theorem box27686_2_gram746_checked : box27686_2_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram730_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram746_run box27686_2_gram746_left_eq box27686_2_gram746_right_eq box27686_2_gram747_checked box27686_2_gram756_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
