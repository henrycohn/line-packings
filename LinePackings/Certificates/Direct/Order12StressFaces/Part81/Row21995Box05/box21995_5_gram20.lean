module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_5_gram20_run : box21995_5_gram19_left.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram19_left :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram19_left

private def box21995_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram19_left 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box21995_5_gram20_left : Option (Grid 12) := box21995_5_gram20_leftRows.map Grid.ofRows
private theorem box21995_5_gram20_left_eq : splitChild? row21995Orientation.signs box21995_5_gram19_left 0 0 0 5 (184471777903999) false = box21995_5_gram20_left := by decide +kernel

private def box21995_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram19_left 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box21995_5_gram20_right : Option (Grid 12) := box21995_5_gram20_rightRows.map Grid.ofRows
private theorem box21995_5_gram20_right_eq : splitChild? row21995Orientation.signs box21995_5_gram19_left 0 0 0 5 (184471777903999) true = box21995_5_gram20_right := by decide +kernel

private def box21995_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram20_left.bind (run row21995Orientation.signs 9 0x215321303210213032102130321021505310))).map Grid.toRows)
private def box21995_5_gram21_run0 : Option (Grid 12) := box21995_5_gram21_run0Rows.map Grid.ofRows
private theorem box21995_5_gram21_run0_eq : (box21995_5_gram20_left.bind (run row21995Orientation.signs 9 0x215321303210213032102130321021505310)) = box21995_5_gram21_run0 := by decide +kernel

private theorem box21995_5_gram21_run : box21995_5_gram20_left.bind (run row21995Orientation.signs 9 0x215321303210213032102130321021505310) = box21995_5_gram21_run0 :=
  box21995_5_gram21_run0_eq

private def box21995_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram21_run0 0 0 1 11 (77427599344693) false).map Grid.toRows)
private def box21995_5_gram21_left : Option (Grid 12) := box21995_5_gram21_leftRows.map Grid.ofRows
private theorem box21995_5_gram21_left_eq : splitChild? row21995Orientation.signs box21995_5_gram21_run0 0 0 1 11 (77427599344693) false = box21995_5_gram21_left := by decide +kernel

private def box21995_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram21_run0 0 0 1 11 (77427599344693) true).map Grid.toRows)
private def box21995_5_gram21_right : Option (Grid 12) := box21995_5_gram21_rightRows.map Grid.ofRows
private theorem box21995_5_gram21_right_eq : splitChild? row21995Orientation.signs box21995_5_gram21_run0 0 0 1 11 (77427599344693) true = box21995_5_gram21_right := by decide +kernel

private def box21995_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram21_left.bind (run row21995Orientation.signs 7 0x7385753273857532b6907385b051))).map Grid.toRows)
private def box21995_5_gram22_run0 : Option (Grid 12) := box21995_5_gram22_run0Rows.map Grid.ofRows
private theorem box21995_5_gram22_run0_eq : (box21995_5_gram21_left.bind (run row21995Orientation.signs 7 0x7385753273857532b6907385b051)) = box21995_5_gram22_run0 := by decide +kernel

private theorem box21995_5_gram22_run : box21995_5_gram21_left.bind (run row21995Orientation.signs 7 0x7385753273857532b6907385b051) = box21995_5_gram22_run0 :=
  box21995_5_gram22_run0_eq

private def box21995_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram22_run0 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box21995_5_gram22_left : Option (Grid 12) := box21995_5_gram22_leftRows.map Grid.ofRows
private theorem box21995_5_gram22_left_eq : splitChild? row21995Orientation.signs box21995_5_gram22_run0 0 0 0 5 (173705417565943) false = box21995_5_gram22_left := by decide +kernel

private def box21995_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram22_run0 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box21995_5_gram22_right : Option (Grid 12) := box21995_5_gram22_rightRows.map Grid.ofRows
private theorem box21995_5_gram22_right_eq : splitChild? row21995Orientation.signs box21995_5_gram22_run0 0 0 0 5 (173705417565943) true = box21995_5_gram22_right := by decide +kernel

private def box21995_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram22_left.bind (run row21995Orientation.signs 14 0xb1a4b4909460a1b8a8b7b781405171207153705354b1b46021505310))).map Grid.toRows)
private def box21995_5_gram23_run0 : Option (Grid 12) := box21995_5_gram23_run0Rows.map Grid.ofRows
private theorem box21995_5_gram23_run0_eq : (box21995_5_gram22_left.bind (run row21995Orientation.signs 14 0xb1a4b4909460a1b8a8b7b781405171207153705354b1b46021505310)) = box21995_5_gram23_run0 := by decide +kernel

private theorem box21995_5_gram23_run : box21995_5_gram22_left.bind (run row21995Orientation.signs 14 0xb1a4b4909460a1b8a8b7b781405171207153705354b1b46021505310) = box21995_5_gram23_run0 :=
  box21995_5_gram23_run0_eq

def box21995_5_gram23 : Tree 12 := .close 14 0xb1a4b4909460a1b8a8b7b781405171207153705354b1b46021505310
private theorem box21995_5_gram23_checked : box21995_5_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram23_run (by decide +kernel)

private def box21995_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram22_right.bind (run row21995Orientation.signs 17 0xb1a4b460a1b8a8b7b78140517153713254b1b460321073857532b051325021505310))).map Grid.toRows)
private def box21995_5_gram24_run0 : Option (Grid 12) := box21995_5_gram24_run0Rows.map Grid.ofRows
private theorem box21995_5_gram24_run0_eq : (box21995_5_gram22_right.bind (run row21995Orientation.signs 17 0xb1a4b460a1b8a8b7b78140517153713254b1b460321073857532b051325021505310)) = box21995_5_gram24_run0 := by decide +kernel

private theorem box21995_5_gram24_run : box21995_5_gram22_right.bind (run row21995Orientation.signs 17 0xb1a4b460a1b8a8b7b78140517153713254b1b460321073857532b051325021505310) = box21995_5_gram24_run0 :=
  box21995_5_gram24_run0_eq

def box21995_5_gram24 : Tree 12 := .close 17 0xb1a4b460a1b8a8b7b78140517153713254b1b460321073857532b051325021505310
private theorem box21995_5_gram24_checked : box21995_5_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram24_run (by decide +kernel)

def box21995_5_gram22 : Tree 12 := .split 7 0x7385753273857532b6907385b051 0 5 (173705417565943) box21995_5_gram23 box21995_5_gram24
private theorem box21995_5_gram22_checked : box21995_5_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram22_run box21995_5_gram22_left_eq box21995_5_gram22_right_eq box21995_5_gram23_checked box21995_5_gram24_checked

private def box21995_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram21_right.bind (run row21995Orientation.signs 17 0x738575327385753273857532738575327385753254b1b4607385b690b05121303210))).map Grid.toRows)
private def box21995_5_gram25_run0 : Option (Grid 12) := box21995_5_gram25_run0Rows.map Grid.ofRows
private theorem box21995_5_gram25_run0_eq : (box21995_5_gram21_right.bind (run row21995Orientation.signs 17 0x738575327385753273857532738575327385753254b1b4607385b690b05121303210)) = box21995_5_gram25_run0 := by decide +kernel

private theorem box21995_5_gram25_run : box21995_5_gram21_right.bind (run row21995Orientation.signs 17 0x738575327385753273857532738575327385753254b1b4607385b690b05121303210) = box21995_5_gram25_run0 :=
  box21995_5_gram25_run0_eq

private def box21995_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram25_run0 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box21995_5_gram25_left : Option (Grid 12) := box21995_5_gram25_leftRows.map Grid.ofRows
private theorem box21995_5_gram25_left_eq : splitChild? row21995Orientation.signs box21995_5_gram25_run0 0 0 0 5 (173705417565943) false = box21995_5_gram25_left := by decide +kernel

private def box21995_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram25_run0 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box21995_5_gram25_right : Option (Grid 12) := box21995_5_gram25_rightRows.map Grid.ofRows
private theorem box21995_5_gram25_right_eq : splitChild? row21995Orientation.signs box21995_5_gram25_run0 0 0 0 5 (173705417565943) true = box21995_5_gram25_right := by decide +kernel

private def box21995_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram25_left.bind (run row21995Orientation.signs 32 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7a187a0877385a094a164a06481536072b732753271327032a091b2514051b321a6b076b0b46021303210a8b7a0877385a16480537053a8b261b2a0b2b732753285b154b1b781b251a6b091b0b690b490b460946021303210a0877385718582538153715380537053a8b2a0b2b762753282b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_5_gram26_run0 : Option (Grid 12) := box21995_5_gram26_run0Rows.map Grid.ofRows
private theorem box21995_5_gram26_run0_eq : (box21995_5_gram25_left.bind (run row21995Orientation.signs 32 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7a187a0877385a094a164a06481536072b732753271327032a091b2514051b321a6b076b0b46021303210a8b7a0877385a16480537053a8b261b2a0b2b732753285b154b1b781b251a6b091b0b690b490b460946021303210a0877385718582538153715380537053a8b2a0b2b762753282b1b351b251b0514051325021505310)) = box21995_5_gram26_run0 := by decide +kernel

private def box21995_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram26_run0.bind (run row21995Orientation.signs 32 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7a187a0877385a094a164a06481536072b732753271327032a091b2514051b321a6b076b0b46021303210a8b7a0877385a16480537053a8b261b2a0b2b7327532))).map Grid.toRows)
private def box21995_5_gram26_run32 : Option (Grid 12) := box21995_5_gram26_run32Rows.map Grid.ofRows
private theorem box21995_5_gram26_run32_eq : (box21995_5_gram26_run0.bind (run row21995Orientation.signs 32 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7a187a0877385a094a164a06481536072b732753271327032a091b2514051b321a6b076b0b46021303210a8b7a0877385a16480537053a8b261b2a0b2b7327532)) = box21995_5_gram26_run32 := by decide +kernel

private def box21995_5_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram26_run32.bind (run row21995Orientation.signs 10 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7))).map Grid.toRows)
private def box21995_5_gram26_run64 : Option (Grid 12) := box21995_5_gram26_run64Rows.map Grid.ofRows
private theorem box21995_5_gram26_run64_eq : (box21995_5_gram26_run32.bind (run row21995Orientation.signs 10 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7)) = box21995_5_gram26_run64 := by decide +kernel

private theorem box21995_5_gram26_run : box21995_5_gram25_left.bind (run row21995Orientation.signs 74 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7a187a0877385a094a164a06481536072b732753271327032a091b2514051b321a6b076b0b46021303210a8b7a0877385a16480537053a8b261b2a0b2b732753285b154b1b781b251a6b091b0b690b490b460946021303210a0877385718582538153715380537053a8b2a0b2b762753282b1b351b251b0514051325021505310) = box21995_5_gram26_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7a187a0877385a094a164a06481536072b732753271327032a091b2514051b321a6b076b0b46021303210a8b7a0877385a16480537053a8b261b2a0b2b732753285b154b1b781b251a6b091b0b690b490b460946021303210a0877385718582538153715380537053a8b2a0b2b762753282b1b351b251b0514051325021505310 box21995_5_gram26_run0_eq (run_from_eq row21995Orientation.signs 32 10 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7a187a0877385a094a164a06481536072b732753271327032a091b2514051b321a6b076b0b46021303210a8b7a0877385a16480537053a8b261b2a0b2b7327532 box21995_5_gram26_run32_eq (box21995_5_gram26_run64_eq))

def box21995_5_gram26 : Tree 12 := .close 74 0x71a4a16461b2713274b1b4a1a6b074baa1b8a8b7a187a0877385a094a164a06481536072b732753271327032a091b2514051b321a6b076b0b46021303210a8b7a0877385a16480537053a8b261b2a0b2b732753285b154b1b781b251a6b091b0b690b490b460946021303210a0877385718582538153715380537053a8b2a0b2b762753282b1b351b251b0514051325021505310
private theorem box21995_5_gram26_checked : box21995_5_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram26_run (by decide +kernel)

private def box21995_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram25_right.bind (run row21995Orientation.signs 19 0xb460a8b7738571537532b781738571537532713232107385b7627532b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram27_run0 : Option (Grid 12) := box21995_5_gram27_run0Rows.map Grid.ofRows
private theorem box21995_5_gram27_run0_eq : (box21995_5_gram25_right.bind (run row21995Orientation.signs 19 0xb460a8b7738571537532b781738571537532713232107385b7627532b251b051325021505310)) = box21995_5_gram27_run0 := by decide +kernel

private theorem box21995_5_gram27_run : box21995_5_gram25_right.bind (run row21995Orientation.signs 19 0xb460a8b7738571537532b781738571537532713232107385b7627532b251b051325021505310) = box21995_5_gram27_run0 :=
  box21995_5_gram27_run0_eq

private def box21995_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram27_run0 0 0 1 11 (83272003855394) false).map Grid.toRows)
private def box21995_5_gram27_left : Option (Grid 12) := box21995_5_gram27_leftRows.map Grid.ofRows
private theorem box21995_5_gram27_left_eq : splitChild? row21995Orientation.signs box21995_5_gram27_run0 0 0 1 11 (83272003855394) false = box21995_5_gram27_left := by decide +kernel

private def box21995_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram27_run0 0 0 1 11 (83272003855394) true).map Grid.toRows)
private def box21995_5_gram27_right : Option (Grid 12) := box21995_5_gram27_rightRows.map Grid.ofRows
private theorem box21995_5_gram27_right_eq : splitChild? row21995Orientation.signs box21995_5_gram27_run0 0 0 1 11 (83272003855394) true = box21995_5_gram27_right := by decide +kernel

private def box21995_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram27_left.bind (run row21995Orientation.signs 18 0xb1a4b460a1b8a8b7a187b7327132b7814051b690b310a8b77385715385b154b1b781b051))).map Grid.toRows)
private def box21995_5_gram28_run0 : Option (Grid 12) := box21995_5_gram28_run0Rows.map Grid.ofRows
private theorem box21995_5_gram28_run0_eq : (box21995_5_gram27_left.bind (run row21995Orientation.signs 18 0xb1a4b460a1b8a8b7a187b7327132b7814051b690b310a8b77385715385b154b1b781b051)) = box21995_5_gram28_run0 := by decide +kernel

private theorem box21995_5_gram28_run : box21995_5_gram27_left.bind (run row21995Orientation.signs 18 0xb1a4b460a1b8a8b7a187b7327132b7814051b690b310a8b77385715385b154b1b781b051) = box21995_5_gram28_run0 :=
  box21995_5_gram28_run0_eq

def box21995_5_gram28 : Tree 12 := .close 18 0xb1a4b460a1b8a8b7a187b7327132b7814051b690b310a8b77385715385b154b1b781b051
private theorem box21995_5_gram28_checked : box21995_5_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram28_run (by decide +kernel)

private def box21995_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram27_right.bind (run row21995Orientation.signs 32 0x71a4a164713274b1b4a1b781a6b061b0b69074ba71baa1b8a187a0877385a094a16490837053b732753271327032a891a0914051a6b0b460946071baa0877385a16498b37053b7327532703254b14051a6b091b061b0b690b460b310a8b7a087738580537053a0b2b732753285b154b1b781b351b251b051))).map Grid.toRows)
private def box21995_5_gram29_run0 : Option (Grid 12) := box21995_5_gram29_run0Rows.map Grid.ofRows
private theorem box21995_5_gram29_run0_eq : (box21995_5_gram27_right.bind (run row21995Orientation.signs 32 0x71a4a164713274b1b4a1b781a6b061b0b69074ba71baa1b8a187a0877385a094a16490837053b732753271327032a891a0914051a6b0b460946071baa0877385a16498b37053b7327532703254b14051a6b091b061b0b690b460b310a8b7a087738580537053a0b2b732753285b154b1b781b351b251b051)) = box21995_5_gram29_run0 := by decide +kernel

private def box21995_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram29_run0.bind (run row21995Orientation.signs 28 0x71a4a164713274b1b4a1b781a6b061b0b69074ba71baa1b8a187a0877385a094a16490837053b732753271327032a891a0914051a6b0b460))).map Grid.toRows)
private def box21995_5_gram29_run32 : Option (Grid 12) := box21995_5_gram29_run32Rows.map Grid.ofRows
private theorem box21995_5_gram29_run32_eq : (box21995_5_gram29_run0.bind (run row21995Orientation.signs 28 0x71a4a164713274b1b4a1b781a6b061b0b69074ba71baa1b8a187a0877385a094a16490837053b732753271327032a891a0914051a6b0b460)) = box21995_5_gram29_run32 := by decide +kernel

private theorem box21995_5_gram29_run : box21995_5_gram27_right.bind (run row21995Orientation.signs 60 0x71a4a164713274b1b4a1b781a6b061b0b69074ba71baa1b8a187a0877385a094a16490837053b732753271327032a891a0914051a6b0b460946071baa0877385a16498b37053b7327532703254b14051a6b091b061b0b690b460b310a8b7a087738580537053a0b2b732753285b154b1b781b351b251b051) = box21995_5_gram29_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x71a4a164713274b1b4a1b781a6b061b0b69074ba71baa1b8a187a0877385a094a16490837053b732753271327032a891a0914051a6b0b460946071baa0877385a16498b37053b7327532703254b14051a6b091b061b0b690b460b310a8b7a087738580537053a0b2b732753285b154b1b781b351b251b051 box21995_5_gram29_run0_eq (box21995_5_gram29_run32_eq)

def box21995_5_gram29 : Tree 12 := .close 60 0x71a4a164713274b1b4a1b781a6b061b0b69074ba71baa1b8a187a0877385a094a16490837053b732753271327032a891a0914051a6b0b460946071baa0877385a16498b37053b7327532703254b14051a6b091b061b0b690b460b310a8b7a087738580537053a0b2b732753285b154b1b781b351b251b051
private theorem box21995_5_gram29_checked : box21995_5_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram29_run (by decide +kernel)

def box21995_5_gram27 : Tree 12 := .split 19 0xb460a8b7738571537532b781738571537532713232107385b7627532b251b051325021505310 1 11 (83272003855394) box21995_5_gram28 box21995_5_gram29
private theorem box21995_5_gram27_checked : box21995_5_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram27_run box21995_5_gram27_left_eq box21995_5_gram27_right_eq box21995_5_gram28_checked box21995_5_gram29_checked

def box21995_5_gram25 : Tree 12 := .split 17 0x738575327385753273857532738575327385753254b1b4607385b690b05121303210 0 5 (173705417565943) box21995_5_gram26 box21995_5_gram27
private theorem box21995_5_gram25_checked : box21995_5_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram25_run box21995_5_gram25_left_eq box21995_5_gram25_right_eq box21995_5_gram26_checked box21995_5_gram27_checked

def box21995_5_gram21 : Tree 12 := .split 9 0x215321303210213032102130321021505310 1 11 (77427599344693) box21995_5_gram22 box21995_5_gram25
private theorem box21995_5_gram21_checked : box21995_5_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram21_run box21995_5_gram21_left_eq box21995_5_gram21_right_eq box21995_5_gram22_checked box21995_5_gram25_checked

private theorem box21995_5_gram30_run : box21995_5_gram20_right.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram20_right :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram20_right

private def box21995_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram20_right 0 0 1 11 (77427599344693) false).map Grid.toRows)
private def box21995_5_gram30_left : Option (Grid 12) := box21995_5_gram30_leftRows.map Grid.ofRows
private theorem box21995_5_gram30_left_eq : splitChild? row21995Orientation.signs box21995_5_gram20_right 0 0 1 11 (77427599344693) false = box21995_5_gram30_left := by decide +kernel

private def box21995_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram20_right 0 0 1 11 (77427599344693) true).map Grid.toRows)
private def box21995_5_gram30_right : Option (Grid 12) := box21995_5_gram30_rightRows.map Grid.ofRows
private theorem box21995_5_gram30_right_eq : splitChild? row21995Orientation.signs box21995_5_gram20_right 0 0 1 11 (77427599344693) true = box21995_5_gram30_right := by decide +kernel

private theorem box21995_5_gram31_run : box21995_5_gram30_left.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram30_left :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram30_left

private def box21995_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram30_left 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box21995_5_gram31_left : Option (Grid 12) := box21995_5_gram31_leftRows.map Grid.ofRows
private theorem box21995_5_gram31_left_eq : splitChild? row21995Orientation.signs box21995_5_gram30_left 0 0 0 5 (195238138242054) false = box21995_5_gram31_left := by decide +kernel

private def box21995_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram30_left 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box21995_5_gram31_right : Option (Grid 12) := box21995_5_gram31_rightRows.map Grid.ofRows
private theorem box21995_5_gram31_right_eq : splitChild? row21995Orientation.signs box21995_5_gram30_left 0 0 0 5 (195238138242054) true = box21995_5_gram31_right := by decide +kernel

private def box21995_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram31_left.bind (run row21995Orientation.signs 7 0xb72032107385b251b05121505310))).map Grid.toRows)
private def box21995_5_gram32_run0 : Option (Grid 12) := box21995_5_gram32_run0Rows.map Grid.ofRows
private theorem box21995_5_gram32_run0_eq : (box21995_5_gram31_left.bind (run row21995Orientation.signs 7 0xb72032107385b251b05121505310)) = box21995_5_gram32_run0 := by decide +kernel

private theorem box21995_5_gram32_run : box21995_5_gram31_left.bind (run row21995Orientation.signs 7 0xb72032107385b251b05121505310) = box21995_5_gram32_run0 :=
  box21995_5_gram32_run0_eq

private def box21995_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram32_run0 0 0 1 11 (71583194833992) false).map Grid.toRows)
private def box21995_5_gram32_left : Option (Grid 12) := box21995_5_gram32_leftRows.map Grid.ofRows
private theorem box21995_5_gram32_left_eq : splitChild? row21995Orientation.signs box21995_5_gram32_run0 0 0 1 11 (71583194833992) false = box21995_5_gram32_left := by decide +kernel

private def box21995_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram32_run0 0 0 1 11 (71583194833992) true).map Grid.toRows)
private def box21995_5_gram32_right : Option (Grid 12) := box21995_5_gram32_rightRows.map Grid.ofRows
private theorem box21995_5_gram32_right_eq : splitChild? row21995Orientation.signs box21995_5_gram32_run0 0 0 1 11 (71583194833992) true = box21995_5_gram32_right := by decide +kernel

private def box21995_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram32_left.bind (run row21995Orientation.signs 15 0xb1a4b460a1b8a8b7a132a2b1b781b690a3b87153a8b2a3b2b251b051b310))).map Grid.toRows)
private def box21995_5_gram33_run0 : Option (Grid 12) := box21995_5_gram33_run0Rows.map Grid.ofRows
private theorem box21995_5_gram33_run0_eq : (box21995_5_gram32_left.bind (run row21995Orientation.signs 15 0xb1a4b460a1b8a8b7a132a2b1b781b690a3b87153a8b2a3b2b251b051b310)) = box21995_5_gram33_run0 := by decide +kernel

private theorem box21995_5_gram33_run : box21995_5_gram32_left.bind (run row21995Orientation.signs 15 0xb1a4b460a1b8a8b7a132a2b1b781b690a3b87153a8b2a3b2b251b051b310) = box21995_5_gram33_run0 :=
  box21995_5_gram33_run0_eq

def box21995_5_gram33 : Tree 12 := .close 15 0xb1a4b460a1b8a8b7a132a2b1b781b690a3b87153a8b2a3b2b251b051b310
private theorem box21995_5_gram33_checked : box21995_5_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram33_run (by decide +kernel)

private def box21995_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram32_right.bind (run row21995Orientation.signs 32 0xa164a690a1b8a094a891a0919460a1644051a690a091a164a13254b1a2b1a6b0b460a0b3a132a2b1a3b8a8b7a164a132a2b1b781a6b091b061b0b690a0b390837153a3b8738598b3a8b2a3b27532b310738582538053a0b2753285b1b251b051))).map Grid.toRows)
private def box21995_5_gram34_run0 : Option (Grid 12) := box21995_5_gram34_run0Rows.map Grid.ofRows
private theorem box21995_5_gram34_run0_eq : (box21995_5_gram32_right.bind (run row21995Orientation.signs 32 0xa164a690a1b8a094a891a0919460a1644051a690a091a164a13254b1a2b1a6b0b460a0b3a132a2b1a3b8a8b7a164a132a2b1b781a6b091b061b0b690a0b390837153a3b8738598b3a8b2a3b27532b310738582538053a0b2753285b1b251b051)) = box21995_5_gram34_run0 := by decide +kernel

private def box21995_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram34_run0.bind (run row21995Orientation.signs 16 0xa164a690a1b8a094a891a0919460a1644051a690a091a164a13254b1a2b1a6b0))).map Grid.toRows)
private def box21995_5_gram34_run32 : Option (Grid 12) := box21995_5_gram34_run32Rows.map Grid.ofRows
private theorem box21995_5_gram34_run32_eq : (box21995_5_gram34_run0.bind (run row21995Orientation.signs 16 0xa164a690a1b8a094a891a0919460a1644051a690a091a164a13254b1a2b1a6b0)) = box21995_5_gram34_run32 := by decide +kernel

private theorem box21995_5_gram34_run : box21995_5_gram32_right.bind (run row21995Orientation.signs 48 0xa164a690a1b8a094a891a0919460a1644051a690a091a164a13254b1a2b1a6b0b460a0b3a132a2b1a3b8a8b7a164a132a2b1b781a6b091b061b0b690a0b390837153a3b8738598b3a8b2a3b27532b310738582538053a0b2753285b1b251b051) = box21995_5_gram34_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa164a690a1b8a094a891a0919460a1644051a690a091a164a13254b1a2b1a6b0b460a0b3a132a2b1a3b8a8b7a164a132a2b1b781a6b091b061b0b690a0b390837153a3b8738598b3a8b2a3b27532b310738582538053a0b2753285b1b251b051 box21995_5_gram34_run0_eq (box21995_5_gram34_run32_eq)

def box21995_5_gram34 : Tree 12 := .close 48 0xa164a690a1b8a094a891a0919460a1644051a690a091a164a13254b1a2b1a6b0b460a0b3a132a2b1a3b8a8b7a164a132a2b1b781a6b091b061b0b690a0b390837153a3b8738598b3a8b2a3b27532b310738582538053a0b2753285b1b251b051
private theorem box21995_5_gram34_checked : box21995_5_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram34_run (by decide +kernel)

def box21995_5_gram32 : Tree 12 := .split 7 0xb72032107385b251b05121505310 1 11 (71583194833992) box21995_5_gram33 box21995_5_gram34
private theorem box21995_5_gram32_checked : box21995_5_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram32_run box21995_5_gram32_left_eq box21995_5_gram32_right_eq box21995_5_gram33_checked box21995_5_gram34_checked

private def box21995_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram31_right.bind (run row21995Orientation.signs 14 0xb4603210a3b82153a8b2a3b2b69032108053b351b251b05121505310))).map Grid.toRows)
private def box21995_5_gram35_run0 : Option (Grid 12) := box21995_5_gram35_run0Rows.map Grid.ofRows
private theorem box21995_5_gram35_run0_eq : (box21995_5_gram31_right.bind (run row21995Orientation.signs 14 0xb4603210a3b82153a8b2a3b2b69032108053b351b251b05121505310)) = box21995_5_gram35_run0 := by decide +kernel

private theorem box21995_5_gram35_run : box21995_5_gram31_right.bind (run row21995Orientation.signs 14 0xb4603210a3b82153a8b2a3b2b69032108053b351b251b05121505310) = box21995_5_gram35_run0 :=
  box21995_5_gram35_run0_eq

private def box21995_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram35_run0 0 0 1 11 (71583194833992) false).map Grid.toRows)
private def box21995_5_gram35_left : Option (Grid 12) := box21995_5_gram35_leftRows.map Grid.ofRows
private theorem box21995_5_gram35_left_eq : splitChild? row21995Orientation.signs box21995_5_gram35_run0 0 0 1 11 (71583194833992) false = box21995_5_gram35_left := by decide +kernel

private def box21995_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram35_run0 0 0 1 11 (71583194833992) true).map Grid.toRows)
private def box21995_5_gram35_right : Option (Grid 12) := box21995_5_gram35_rightRows.map Grid.ofRows
private theorem box21995_5_gram35_right_eq : splitChild? row21995Orientation.signs box21995_5_gram35_run0 0 0 1 11 (71583194833992) true = box21995_5_gram35_right := by decide +kernel

private def box21995_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram35_left.bind (run row21995Orientation.signs 13 0xa16461b0a690a094a0b1a1b8a1b4a8b2a0b2a132a2b1b251b051))).map Grid.toRows)
private def box21995_5_gram36_run0 : Option (Grid 12) := box21995_5_gram36_run0Rows.map Grid.ofRows
private theorem box21995_5_gram36_run0_eq : (box21995_5_gram35_left.bind (run row21995Orientation.signs 13 0xa16461b0a690a094a0b1a1b8a1b4a8b2a0b2a132a2b1b251b051)) = box21995_5_gram36_run0 := by decide +kernel

private theorem box21995_5_gram36_run : box21995_5_gram35_left.bind (run row21995Orientation.signs 13 0xa16461b0a690a094a0b1a1b8a1b4a8b2a0b2a132a2b1b251b051) = box21995_5_gram36_run0 :=
  box21995_5_gram36_run0_eq

def box21995_5_gram36 : Tree 12 := .close 13 0xa16461b0a690a094a0b1a1b8a1b4a8b2a0b2a132a2b1b251b051
private theorem box21995_5_gram36_checked : box21995_5_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram36_run (by decide +kernel)

private def box21995_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram35_right.bind (run row21995Orientation.signs 20 0xb1a4b460a1b8a132a2b1b690a3b8a1b49083a8b2a132a3b898b38253a3b285b1a2b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram37_run0 : Option (Grid 12) := box21995_5_gram37_run0Rows.map Grid.ofRows
private theorem box21995_5_gram37_run0_eq : (box21995_5_gram35_right.bind (run row21995Orientation.signs 20 0xb1a4b460a1b8a132a2b1b690a3b8a1b49083a8b2a132a3b898b38253a3b285b1a2b1b351b251b051)) = box21995_5_gram37_run0 := by decide +kernel

private theorem box21995_5_gram37_run : box21995_5_gram35_right.bind (run row21995Orientation.signs 20 0xb1a4b460a1b8a132a2b1b690a3b8a1b49083a8b2a132a3b898b38253a3b285b1a2b1b351b251b051) = box21995_5_gram37_run0 :=
  box21995_5_gram37_run0_eq

def box21995_5_gram37 : Tree 12 := .close 20 0xb1a4b460a1b8a132a2b1b690a3b8a1b49083a8b2a132a3b898b38253a3b285b1a2b1b351b251b051
private theorem box21995_5_gram37_checked : box21995_5_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram37_run (by decide +kernel)

def box21995_5_gram35 : Tree 12 := .split 14 0xb4603210a3b82153a8b2a3b2b69032108053b351b251b05121505310 1 11 (71583194833992) box21995_5_gram36 box21995_5_gram37
private theorem box21995_5_gram35_checked : box21995_5_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram35_run box21995_5_gram35_left_eq box21995_5_gram35_right_eq box21995_5_gram36_checked box21995_5_gram37_checked

def box21995_5_gram31 : Tree 12 := .split 0 0x0 0 5 (195238138242054) box21995_5_gram32 box21995_5_gram35
private theorem box21995_5_gram31_checked : box21995_5_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram31_run box21995_5_gram31_left_eq box21995_5_gram31_right_eq box21995_5_gram32_checked box21995_5_gram35_checked

private theorem box21995_5_gram38_run : box21995_5_gram30_right.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram30_right :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram30_right

private def box21995_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram30_right 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box21995_5_gram38_left : Option (Grid 12) := box21995_5_gram38_leftRows.map Grid.ofRows
private theorem box21995_5_gram38_left_eq : splitChild? row21995Orientation.signs box21995_5_gram30_right 0 0 0 5 (195238138242054) false = box21995_5_gram38_left := by decide +kernel

private def box21995_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram30_right 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box21995_5_gram38_right : Option (Grid 12) := box21995_5_gram38_rightRows.map Grid.ofRows
private theorem box21995_5_gram38_right_eq : splitChild? row21995Orientation.signs box21995_5_gram30_right 0 0 0 5 (195238138242054) true = box21995_5_gram38_right := by decide +kernel

private def box21995_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram38_left.bind (run row21995Orientation.signs 3 0x325021505310))).map Grid.toRows)
private def box21995_5_gram39_run0 : Option (Grid 12) := box21995_5_gram39_run0Rows.map Grid.ofRows
private theorem box21995_5_gram39_run0_eq : (box21995_5_gram38_left.bind (run row21995Orientation.signs 3 0x325021505310)) = box21995_5_gram39_run0 := by decide +kernel

private theorem box21995_5_gram39_run : box21995_5_gram38_left.bind (run row21995Orientation.signs 3 0x325021505310) = box21995_5_gram39_run0 :=
  box21995_5_gram39_run0_eq

private def box21995_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram39_run0 0 0 1 11 (83272003855394) false).map Grid.toRows)
private def box21995_5_gram39_left : Option (Grid 12) := box21995_5_gram39_leftRows.map Grid.ofRows
private theorem box21995_5_gram39_left_eq : splitChild? row21995Orientation.signs box21995_5_gram39_run0 0 0 1 11 (83272003855394) false = box21995_5_gram39_left := by decide +kernel

private def box21995_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram39_run0 0 0 1 11 (83272003855394) true).map Grid.toRows)
private def box21995_5_gram39_right : Option (Grid 12) := box21995_5_gram39_rightRows.map Grid.ofRows
private theorem box21995_5_gram39_right_eq : splitChild? row21995Orientation.signs box21995_5_gram39_run0 0 0 1 11 (83272003855394) true = box21995_5_gram39_right := by decide +kernel

private def box21995_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram39_left.bind (run row21995Orientation.signs 19 0x73854051b6909083753254b1b460a3b8738598b3a8b27532b690b310738585b180b1b251b051))).map Grid.toRows)
private def box21995_5_gram40_run0 : Option (Grid 12) := box21995_5_gram40_run0Rows.map Grid.ofRows
private theorem box21995_5_gram40_run0_eq : (box21995_5_gram39_left.bind (run row21995Orientation.signs 19 0x73854051b6909083753254b1b460a3b8738598b3a8b27532b690b310738585b180b1b251b051)) = box21995_5_gram40_run0 := by decide +kernel

private theorem box21995_5_gram40_run : box21995_5_gram39_left.bind (run row21995Orientation.signs 19 0x73854051b6909083753254b1b460a3b8738598b3a8b27532b690b310738585b180b1b251b051) = box21995_5_gram40_run0 :=
  box21995_5_gram40_run0_eq

private def box21995_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram40_run0 0 0 0 5 (189854958073026) false).map Grid.toRows)
private def box21995_5_gram40_left : Option (Grid 12) := box21995_5_gram40_leftRows.map Grid.ofRows
private theorem box21995_5_gram40_left_eq : splitChild? row21995Orientation.signs box21995_5_gram40_run0 0 0 0 5 (189854958073026) false = box21995_5_gram40_left := by decide +kernel

private def box21995_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram40_run0 0 0 0 5 (189854958073026) true).map Grid.toRows)
private def box21995_5_gram40_right : Option (Grid 12) := box21995_5_gram40_rightRows.map Grid.ofRows
private theorem box21995_5_gram40_right_eq : splitChild? row21995Orientation.signs box21995_5_gram40_run0 0 0 0 5 (189854958073026) true = box21995_5_gram40_right := by decide +kernel

private def box21995_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram40_left.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a194a1648153a8b2b73285b1b781a6b091b061b0b690b4609460b3103210a08773858253815380537053a0b275327132b251b0514051325021505310))).map Grid.toRows)
private def box21995_5_gram41_run0 : Option (Grid 12) := box21995_5_gram41_run0Rows.map Grid.ofRows
private theorem box21995_5_gram41_run0_eq : (box21995_5_gram40_left.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a194a1648153a8b2b73285b1b781a6b091b061b0b690b4609460b3103210a08773858253815380537053a0b275327132b251b0514051325021505310)) = box21995_5_gram41_run0 := by decide +kernel

private def box21995_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram41_run0.bind (run row21995Orientation.signs 2 0x41baa1b8))).map Grid.toRows)
private def box21995_5_gram41_run32 : Option (Grid 12) := box21995_5_gram41_run32Rows.map Grid.ofRows
private theorem box21995_5_gram41_run32_eq : (box21995_5_gram41_run0.bind (run row21995Orientation.signs 2 0x41baa1b8)) = box21995_5_gram41_run32 := by decide +kernel

private theorem box21995_5_gram41_run : box21995_5_gram40_left.bind (run row21995Orientation.signs 34 0x41baa1b8a8b7a187a194a1648153a8b2b73285b1b781a6b091b061b0b690b4609460b3103210a08773858253815380537053a0b275327132b251b0514051325021505310) = box21995_5_gram41_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x41baa1b8a8b7a187a194a1648153a8b2b73285b1b781a6b091b061b0b690b4609460b3103210a08773858253815380537053a0b275327132b251b0514051325021505310 box21995_5_gram41_run0_eq (box21995_5_gram41_run32_eq)

def box21995_5_gram41 : Tree 12 := .close 34 0x41baa1b8a8b7a187a194a1648153a8b2b73285b1b781a6b091b061b0b690b4609460b3103210a08773858253815380537053a0b275327132b251b0514051325021505310
private theorem box21995_5_gram41_checked : box21995_5_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram41_run (by decide +kernel)

private def box21995_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram40_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a194a164a8b2a132713274b1b781745191b061b0a690b4609460321074baa3b87385a0b3908382538053a8b2a3b2a0b2b73275327132a2b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_5_gram42_run0 : Option (Grid 12) := box21995_5_gram42_run0Rows.map Grid.ofRows
private theorem box21995_5_gram42_run0_eq : (box21995_5_gram40_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a194a164a8b2a132713274b1b781745191b061b0a690b4609460321074baa3b87385a0b3908382538053a8b2a3b2a0b2b73275327132a2b1b351b251b051b460325021505310)) = box21995_5_gram42_run0 := by decide +kernel

private def box21995_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram42_run0.bind (run row21995Orientation.signs 7 0x41baa1b881a771a4a194a164a8b2))).map Grid.toRows)
private def box21995_5_gram42_run32 : Option (Grid 12) := box21995_5_gram42_run32Rows.map Grid.ofRows
private theorem box21995_5_gram42_run32_eq : (box21995_5_gram42_run0.bind (run row21995Orientation.signs 7 0x41baa1b881a771a4a194a164a8b2)) = box21995_5_gram42_run32 := by decide +kernel

private theorem box21995_5_gram42_run : box21995_5_gram40_right.bind (run row21995Orientation.signs 39 0x41baa1b881a771a4a194a164a8b2a132713274b1b781745191b061b0a690b4609460321074baa3b87385a0b3908382538053a8b2a3b2a0b2b73275327132a2b1b351b251b051b460325021505310) = box21995_5_gram42_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x41baa1b881a771a4a194a164a8b2a132713274b1b781745191b061b0a690b4609460321074baa3b87385a0b3908382538053a8b2a3b2a0b2b73275327132a2b1b351b251b051b460325021505310 box21995_5_gram42_run0_eq (box21995_5_gram42_run32_eq)

def box21995_5_gram42 : Tree 12 := .close 39 0x41baa1b881a771a4a194a164a8b2a132713274b1b781745191b061b0a690b4609460321074baa3b87385a0b3908382538053a8b2a3b2a0b2b73275327132a2b1b351b251b051b460325021505310
private theorem box21995_5_gram42_checked : box21995_5_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram42_run (by decide +kernel)

def box21995_5_gram40 : Tree 12 := .split 19 0x73854051b6909083753254b1b460a3b8738598b3a8b27532b690b310738585b180b1b251b051 0 5 (189854958073026) box21995_5_gram41 box21995_5_gram42
private theorem box21995_5_gram40_checked : box21995_5_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram40_run box21995_5_gram40_left_eq box21995_5_gram40_right_eq box21995_5_gram41_checked box21995_5_gram42_checked

private def box21995_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram39_right.bind (run row21995Orientation.signs 29 0x54b1b4607385a1b4753240517385753254b1b46073857532405154b1b460b6909083a3b8738598b3a8b27532b31073858253805385b1b251b051))).map Grid.toRows)
private def box21995_5_gram43_run0 : Option (Grid 12) := box21995_5_gram43_run0Rows.map Grid.ofRows
private theorem box21995_5_gram43_run0_eq : (box21995_5_gram39_right.bind (run row21995Orientation.signs 29 0x54b1b4607385a1b4753240517385753254b1b46073857532405154b1b460b6909083a3b8738598b3a8b27532b31073858253805385b1b251b051)) = box21995_5_gram43_run0 := by decide +kernel

private theorem box21995_5_gram43_run : box21995_5_gram39_right.bind (run row21995Orientation.signs 29 0x54b1b4607385a1b4753240517385753254b1b46073857532405154b1b460b6909083a3b8738598b3a8b27532b31073858253805385b1b251b051) = box21995_5_gram43_run0 :=
  box21995_5_gram43_run0_eq

private def box21995_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram43_run0 0 0 0 5 (189854958073026) false).map Grid.toRows)
private def box21995_5_gram43_left : Option (Grid 12) := box21995_5_gram43_leftRows.map Grid.ofRows
private theorem box21995_5_gram43_left_eq : splitChild? row21995Orientation.signs box21995_5_gram43_run0 0 0 0 5 (189854958073026) false = box21995_5_gram43_left := by decide +kernel

private def box21995_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram43_run0 0 0 0 5 (189854958073026) true).map Grid.toRows)
private def box21995_5_gram43_right : Option (Grid 12) := box21995_5_gram43_rightRows.map Grid.ofRows
private theorem box21995_5_gram43_right_eq : splitChild? row21995Orientation.signs box21995_5_gram43_run0 0 0 0 5 (189854958073026) true = box21995_5_gram43_right := by decide +kernel

private def box21995_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram43_left.bind (run row21995Orientation.signs 32 0xb1a771a4a194a164b732a132713274b1a2b1b7817451a6b091b09460321074baa3b8a187a08773857053a8b2a3b261b2a0b2b7327532a1327132a3b1a2b182b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_5_gram44_run0 : Option (Grid 12) := box21995_5_gram44_run0Rows.map Grid.ofRows
private theorem box21995_5_gram44_run0_eq : (box21995_5_gram43_left.bind (run row21995Orientation.signs 32 0xb1a771a4a194a164b732a132713274b1a2b1b7817451a6b091b09460321074baa3b8a187a08773857053a8b2a3b261b2a0b2b7327532a1327132a3b1a2b182b1b351b251b0514051325021505310)) = box21995_5_gram44_run0 := by decide +kernel

private def box21995_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram44_run0.bind (run row21995Orientation.signs 7 0xb1a771a4a194a164b732a1327132))).map Grid.toRows)
private def box21995_5_gram44_run32 : Option (Grid 12) := box21995_5_gram44_run32Rows.map Grid.ofRows
private theorem box21995_5_gram44_run32_eq : (box21995_5_gram44_run0.bind (run row21995Orientation.signs 7 0xb1a771a4a194a164b732a1327132)) = box21995_5_gram44_run32 := by decide +kernel

private theorem box21995_5_gram44_run : box21995_5_gram43_left.bind (run row21995Orientation.signs 39 0xb1a771a4a194a164b732a132713274b1a2b1b7817451a6b091b09460321074baa3b8a187a08773857053a8b2a3b261b2a0b2b7327532a1327132a3b1a2b182b1b351b251b0514051325021505310) = box21995_5_gram44_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xb1a771a4a194a164b732a132713274b1a2b1b7817451a6b091b09460321074baa3b8a187a08773857053a8b2a3b261b2a0b2b7327532a1327132a3b1a2b182b1b351b251b0514051325021505310 box21995_5_gram44_run0_eq (box21995_5_gram44_run32_eq)

def box21995_5_gram44 : Tree 12 := .close 39 0xb1a771a4a194a164b732a132713274b1a2b1b7817451a6b091b09460321074baa3b8a187a08773857053a8b2a3b261b2a0b2b7327532a1327132a3b1a2b182b1b351b251b0514051325021505310
private theorem box21995_5_gram44_checked : box21995_5_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram44_run (by decide +kernel)

private def box21995_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram43_right.bind (run row21995Orientation.signs 32 0x41baa1b881a7a18771a4a194a164a8b2a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b39083825380537053a8b2a3b2a0b2b73275327132b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_5_gram45_run0 : Option (Grid 12) := box21995_5_gram45_run0Rows.map Grid.ofRows
private theorem box21995_5_gram45_run0_eq : (box21995_5_gram43_right.bind (run row21995Orientation.signs 32 0x41baa1b881a7a18771a4a194a164a8b2a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b39083825380537053a8b2a3b2a0b2b73275327132b351b251b0514051325021505310)) = box21995_5_gram45_run0 := by decide +kernel

private def box21995_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram45_run0.bind (run row21995Orientation.signs 9 0x41baa1b881a7a18771a4a194a164a8b2a132))).map Grid.toRows)
private def box21995_5_gram45_run32 : Option (Grid 12) := box21995_5_gram45_run32Rows.map Grid.ofRows
private theorem box21995_5_gram45_run32_eq : (box21995_5_gram45_run0.bind (run row21995Orientation.signs 9 0x41baa1b881a7a18771a4a194a164a8b2a132)) = box21995_5_gram45_run32 := by decide +kernel

private theorem box21995_5_gram45_run : box21995_5_gram43_right.bind (run row21995Orientation.signs 41 0x41baa1b881a7a18771a4a194a164a8b2a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b39083825380537053a8b2a3b2a0b2b73275327132b351b251b0514051325021505310) = box21995_5_gram45_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x41baa1b881a7a18771a4a194a164a8b2a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b39083825380537053a8b2a3b2a0b2b73275327132b351b251b0514051325021505310 box21995_5_gram45_run0_eq (box21995_5_gram45_run32_eq)

def box21995_5_gram45 : Tree 12 := .close 41 0x41baa1b881a7a18771a4a194a164a8b2a132713274b1b7817451a6b091b061b0b4609460321074baa3b8a0877385a2b39083825380537053a8b2a3b2a0b2b73275327132b351b251b0514051325021505310
private theorem box21995_5_gram45_checked : box21995_5_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram45_run (by decide +kernel)

def box21995_5_gram43 : Tree 12 := .split 29 0x54b1b4607385a1b4753240517385753254b1b46073857532405154b1b460b6909083a3b8738598b3a8b27532b31073858253805385b1b251b051 0 5 (189854958073026) box21995_5_gram44 box21995_5_gram45
private theorem box21995_5_gram43_checked : box21995_5_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram43_run box21995_5_gram43_left_eq box21995_5_gram43_right_eq box21995_5_gram44_checked box21995_5_gram45_checked

def box21995_5_gram39 : Tree 12 := .split 3 0x325021505310 1 11 (83272003855394) box21995_5_gram40 box21995_5_gram43
private theorem box21995_5_gram39_checked : box21995_5_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram39_run box21995_5_gram39_left_eq box21995_5_gram39_right_eq box21995_5_gram40_checked box21995_5_gram43_checked

private def box21995_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram38_right.bind (run row21995Orientation.signs 8 0x215332102153b6903210b05121505310))).map Grid.toRows)
private def box21995_5_gram46_run0 : Option (Grid 12) := box21995_5_gram46_run0Rows.map Grid.ofRows
private theorem box21995_5_gram46_run0_eq : (box21995_5_gram38_right.bind (run row21995Orientation.signs 8 0x215332102153b6903210b05121505310)) = box21995_5_gram46_run0 := by decide +kernel

private theorem box21995_5_gram46_run : box21995_5_gram38_right.bind (run row21995Orientation.signs 8 0x215332102153b6903210b05121505310) = box21995_5_gram46_run0 :=
  box21995_5_gram46_run0_eq

private def box21995_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram46_run0 0 0 1 11 (83272003855394) false).map Grid.toRows)
private def box21995_5_gram46_left : Option (Grid 12) := box21995_5_gram46_leftRows.map Grid.ofRows
private theorem box21995_5_gram46_left_eq : splitChild? row21995Orientation.signs box21995_5_gram46_run0 0 0 1 11 (83272003855394) false = box21995_5_gram46_left := by decide +kernel

private def box21995_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram46_run0 0 0 1 11 (83272003855394) true).map Grid.toRows)
private def box21995_5_gram46_right : Option (Grid 12) := box21995_5_gram46_rightRows.map Grid.ofRows
private theorem box21995_5_gram46_right_eq : splitChild? row21995Orientation.signs box21995_5_gram46_run0 0 0 1 11 (83272003855394) true = box21995_5_gram46_right := by decide +kernel

private def box21995_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram46_left.bind (run row21995Orientation.signs 28 0xa164a690a1b8a132a2b1a0b1a091a051a3b8a3b5a5b1a891a16491b061b0b690a690a5b3a0b39083a3b898b38053a8b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_5_gram47_run0 : Option (Grid 12) := box21995_5_gram47_run0Rows.map Grid.ofRows
private theorem box21995_5_gram47_run0_eq : (box21995_5_gram46_left.bind (run row21995Orientation.signs 28 0xa164a690a1b8a132a2b1a0b1a091a051a3b8a3b5a5b1a891a16491b061b0b690a690a5b3a0b39083a3b898b38053a8b2a0b2b351b251b051)) = box21995_5_gram47_run0 := by decide +kernel

private theorem box21995_5_gram47_run : box21995_5_gram46_left.bind (run row21995Orientation.signs 28 0xa164a690a1b8a132a2b1a0b1a091a051a3b8a3b5a5b1a891a16491b061b0b690a690a5b3a0b39083a3b898b38053a8b2a0b2b351b251b051) = box21995_5_gram47_run0 :=
  box21995_5_gram47_run0_eq

def box21995_5_gram47 : Tree 12 := .close 28 0xa164a690a1b8a132a2b1a0b1a091a051a3b8a3b5a5b1a891a16491b061b0b690a690a5b3a0b39083a3b898b38053a8b2a0b2b351b251b051
private theorem box21995_5_gram47_checked : box21995_5_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram47_run (by decide +kernel)

private def box21995_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram46_right.bind (run row21995Orientation.signs 32 0xa153a54343a2a372a5b154b14351a231a3b0b4a0a194a094a164a091a051a6b0a1b57385a5b3a0b3a0519460a3b8a132a5b154b1a3b1a2b142b140b1a891b460a164a5b391b061b0b690a690a3b8a0b39083a8b243b0b460a3b898b382538053a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram48_run0 : Option (Grid 12) := box21995_5_gram48_run0Rows.map Grid.ofRows
private theorem box21995_5_gram48_run0_eq : (box21995_5_gram46_right.bind (run row21995Orientation.signs 32 0xa153a54343a2a372a5b154b14351a231a3b0b4a0a194a094a164a091a051a6b0a1b57385a5b3a0b3a0519460a3b8a132a5b154b1a3b1a2b142b140b1a891b460a164a5b391b061b0b690a690a3b8a0b39083a8b243b0b460a3b898b382538053a8b2a0b285b1b351b251b051)) = box21995_5_gram48_run0 := by decide +kernel

private def box21995_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram48_run0.bind (run row21995Orientation.signs 22 0xa153a54343a2a372a5b154b14351a231a3b0b4a0a194a094a164a091a051a6b0a1b57385a5b3a0b3a0519460))).map Grid.toRows)
private def box21995_5_gram48_run32 : Option (Grid 12) := box21995_5_gram48_run32Rows.map Grid.ofRows
private theorem box21995_5_gram48_run32_eq : (box21995_5_gram48_run0.bind (run row21995Orientation.signs 22 0xa153a54343a2a372a5b154b14351a231a3b0b4a0a194a094a164a091a051a6b0a1b57385a5b3a0b3a0519460)) = box21995_5_gram48_run32 := by decide +kernel

private theorem box21995_5_gram48_run : box21995_5_gram46_right.bind (run row21995Orientation.signs 54 0xa153a54343a2a372a5b154b14351a231a3b0b4a0a194a094a164a091a051a6b0a1b57385a5b3a0b3a0519460a3b8a132a5b154b1a3b1a2b142b140b1a891b460a164a5b391b061b0b690a690a3b8a0b39083a8b243b0b460a3b898b382538053a8b2a0b285b1b351b251b051) = box21995_5_gram48_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0xa153a54343a2a372a5b154b14351a231a3b0b4a0a194a094a164a091a051a6b0a1b57385a5b3a0b3a0519460a3b8a132a5b154b1a3b1a2b142b140b1a891b460a164a5b391b061b0b690a690a3b8a0b39083a8b243b0b460a3b898b382538053a8b2a0b285b1b351b251b051 box21995_5_gram48_run0_eq (box21995_5_gram48_run32_eq)

def box21995_5_gram48 : Tree 12 := .close 54 0xa153a54343a2a372a5b154b14351a231a3b0b4a0a194a094a164a091a051a6b0a1b57385a5b3a0b3a0519460a3b8a132a5b154b1a3b1a2b142b140b1a891b460a164a5b391b061b0b690a690a3b8a0b39083a8b243b0b460a3b898b382538053a8b2a0b285b1b351b251b051
private theorem box21995_5_gram48_checked : box21995_5_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram48_run (by decide +kernel)

def box21995_5_gram46 : Tree 12 := .split 8 0x215332102153b6903210b05121505310 1 11 (83272003855394) box21995_5_gram47 box21995_5_gram48
private theorem box21995_5_gram46_checked : box21995_5_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram46_run box21995_5_gram46_left_eq box21995_5_gram46_right_eq box21995_5_gram47_checked box21995_5_gram48_checked

def box21995_5_gram38 : Tree 12 := .split 0 0x0 0 5 (195238138242054) box21995_5_gram39 box21995_5_gram46
private theorem box21995_5_gram38_checked : box21995_5_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram38_run box21995_5_gram38_left_eq box21995_5_gram38_right_eq box21995_5_gram39_checked box21995_5_gram46_checked

def box21995_5_gram30 : Tree 12 := .split 0 0x0 1 11 (77427599344693) box21995_5_gram31 box21995_5_gram38
private theorem box21995_5_gram30_checked : box21995_5_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram30_run box21995_5_gram30_left_eq box21995_5_gram30_right_eq box21995_5_gram31_checked box21995_5_gram38_checked

def box21995_5_gram20 : Tree 12 := .split 0 0x0 0 5 (184471777903999) box21995_5_gram21 box21995_5_gram30
theorem box21995_5_gram20_checked : box21995_5_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram20_run box21995_5_gram20_left_eq box21995_5_gram20_right_eq box21995_5_gram21_checked box21995_5_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
