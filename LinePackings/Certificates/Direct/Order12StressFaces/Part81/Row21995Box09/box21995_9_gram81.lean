module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_9_gram81_run : box21995_9_gram80_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram80_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram80_left

private def box21995_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram80_left 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box21995_9_gram81_left : Option (Grid 12) := box21995_9_gram81_leftRows.map Grid.ofRows
private theorem box21995_9_gram81_left_eq : splitChild? row21995Orientation.signs box21995_9_gram80_left 0 0 0 5 (175242808594945) false = box21995_9_gram81_left := by decide +kernel

private def box21995_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram80_left 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box21995_9_gram81_right : Option (Grid 12) := box21995_9_gram81_rightRows.map Grid.ofRows
private theorem box21995_9_gram81_right_eq : splitChild? row21995Orientation.signs box21995_9_gram80_left 0 0 0 5 (175242808594945) true = box21995_9_gram81_right := by decide +kernel

private def box21995_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram81_left.bind (run row21995Orientation.signs 29 0x7132b781213032107385753271322130712032107385753221303210738575322130b7203210738570537532b251213032107385b05121505310))).map Grid.toRows)
private def box21995_9_gram82_run0 : Option (Grid 12) := box21995_9_gram82_run0Rows.map Grid.ofRows
private theorem box21995_9_gram82_run0_eq : (box21995_9_gram81_left.bind (run row21995Orientation.signs 29 0x7132b781213032107385753271322130712032107385753221303210738575322130b7203210738570537532b251213032107385b05121505310)) = box21995_9_gram82_run0 := by decide +kernel

private theorem box21995_9_gram82_run : box21995_9_gram81_left.bind (run row21995Orientation.signs 29 0x7132b781213032107385753271322130712032107385753221303210738575322130b7203210738570537532b251213032107385b05121505310) = box21995_9_gram82_run0 :=
  box21995_9_gram82_run0_eq

private def box21995_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram82_run0 0 0 1 11 (97705804151320) false).map Grid.toRows)
private def box21995_9_gram82_left : Option (Grid 12) := box21995_9_gram82_leftRows.map Grid.ofRows
private theorem box21995_9_gram82_left_eq : splitChild? row21995Orientation.signs box21995_9_gram82_run0 0 0 1 11 (97705804151320) false = box21995_9_gram82_left := by decide +kernel

private def box21995_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram82_run0 0 0 1 11 (97705804151320) true).map Grid.toRows)
private def box21995_9_gram82_right : Option (Grid 12) := box21995_9_gram82_rightRows.map Grid.ofRows
private theorem box21995_9_gram82_right_eq : splitChild? row21995Orientation.signs box21995_9_gram82_run0 0 0 1 11 (97705804151320) true = box21995_9_gram82_right := by decide +kernel

private def box21995_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram82_left.bind (run row21995Orientation.signs 32 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071baa8b7a0877385a164815380537053b73275327132703285b1a091a6b0a8b7a0877385a164815380537053b7327532703285b1a091a6b0a8b7a0877385a164815380537053b732753285b1a6b0a8b7a087738581538053705361b2b732753285b1b32191b0b690b310a8b773858153a0b2b732753285b1b781b351b251b051b321))).map Grid.toRows)
private def box21995_9_gram83_run0 : Option (Grid 12) := box21995_9_gram83_run0Rows.map Grid.ofRows
private theorem box21995_9_gram83_run0_eq : (box21995_9_gram82_left.bind (run row21995Orientation.signs 32 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071baa8b7a0877385a164815380537053b73275327132703285b1a091a6b0a8b7a0877385a164815380537053b7327532703285b1a091a6b0a8b7a0877385a164815380537053b732753285b1a6b0a8b7a087738581538053705361b2b732753285b1b32191b0b690b310a8b773858153a0b2b732753285b1b781b351b251b051b321)) = box21995_9_gram83_run0 := by decide +kernel

private def box21995_9_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram83_run0.bind (run row21995Orientation.signs 32 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071baa8b7a0877385a164815380537053b73275327132703285b1a091a6b0a8b7a0877385a164815380537053b7327532703285b1a091a6b0a8b7a0877385a1648153))).map Grid.toRows)
private def box21995_9_gram83_run32 : Option (Grid 12) := box21995_9_gram83_run32Rows.map Grid.ofRows
private theorem box21995_9_gram83_run32_eq : (box21995_9_gram83_run0.bind (run row21995Orientation.signs 32 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071baa8b7a0877385a164815380537053b73275327132703285b1a091a6b0a8b7a0877385a164815380537053b7327532703285b1a091a6b0a8b7a0877385a1648153)) = box21995_9_gram83_run32 := by decide +kernel

private def box21995_9_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram83_run32.bind (run row21995Orientation.signs 32 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071ba))).map Grid.toRows)
private def box21995_9_gram83_run64 : Option (Grid 12) := box21995_9_gram83_run64Rows.map Grid.ofRows
private theorem box21995_9_gram83_run64_eq : (box21995_9_gram83_run32.bind (run row21995Orientation.signs 32 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071ba)) = box21995_9_gram83_run64 := by decide +kernel

private def box21995_9_gram83_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram83_run64.bind (run row21995Orientation.signs 13 0x20717031732171ba7385a164753271327032b751a6b071baa1b8))).map Grid.toRows)
private def box21995_9_gram83_run96 : Option (Grid 12) := box21995_9_gram83_run96Rows.map Grid.ofRows
private theorem box21995_9_gram83_run96_eq : (box21995_9_gram83_run64.bind (run row21995Orientation.signs 13 0x20717031732171ba7385a164753271327032b751a6b071baa1b8)) = box21995_9_gram83_run96 := by decide +kernel

private theorem box21995_9_gram83_run : box21995_9_gram82_left.bind (run row21995Orientation.signs 109 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071baa8b7a0877385a164815380537053b73275327132703285b1a091a6b0a8b7a0877385a164815380537053b7327532703285b1a091a6b0a8b7a0877385a164815380537053b732753285b1a6b0a8b7a087738581538053705361b2b732753285b1b32191b0b690b310a8b773858153a0b2b732753285b1b781b351b251b051b321) = box21995_9_gram83_run96 :=
  run_from_eq row21995Orientation.signs 32 77 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071baa8b7a0877385a164815380537053b73275327132703285b1a091a6b0a8b7a0877385a164815380537053b7327532703285b1a091a6b0a8b7a0877385a164815380537053b732753285b1a6b0a8b7a087738581538053705361b2b732753285b1b32191b0b690b310a8b773858153a0b2b732753285b1b781b351b251b051b321 box21995_9_gram83_run0_eq (run_from_eq row21995Orientation.signs 32 45 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071baa8b7a0877385a164815380537053b73275327132703285b1a091a6b0a8b7a0877385a164815380537053b7327532703285b1a091a6b0a8b7a0877385a1648153 box21995_9_gram83_run32_eq (run_from_eq row21995Orientation.signs 32 13 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071ba box21995_9_gram83_run64_eq (box21995_9_gram83_run96_eq)))

def box21995_9_gram83 : Tree 12 := .close 109 0x20717031732171ba7385a164753271327032b751a6b071baa1b8a8b7a0877385a164b73275327132703285b1a0b1b7817051a6b071baa1b8a8b7a187a0877385a16481538053b73275327132703285b1a091b7817051a6b071baa8b7a0877385a164815380537053b73275327132703285b1a091a6b0a8b7a0877385a164815380537053b7327532703285b1a091a6b0a8b7a0877385a164815380537053b732753285b1a6b0a8b7a087738581538053705361b2b732753285b1b32191b0b690b310a8b773858153a0b2b732753285b1b781b351b251b051b321
private theorem box21995_9_gram83_checked : box21995_9_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram83_run (by decide +kernel)

private def box21995_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram82_right.bind (run row21995Orientation.signs 32 0x7385a1647532a6b0a091a0877385a164815380537053753285b1a6b0a8b7a0877385815380537053b732753285b1a091a8b77385a1648153b732753285b1a6b0a0877385815380537053753285b1a8b773858153b732753285b17385815361b2753285b1b32191b0b690b31073858153a0b2753285b1b251b051))).map Grid.toRows)
private def box21995_9_gram84_run0 : Option (Grid 12) := box21995_9_gram84_run0Rows.map Grid.ofRows
private theorem box21995_9_gram84_run0_eq : (box21995_9_gram82_right.bind (run row21995Orientation.signs 32 0x7385a1647532a6b0a091a0877385a164815380537053753285b1a6b0a8b7a0877385815380537053b732753285b1a091a8b77385a1648153b732753285b1a6b0a0877385815380537053753285b1a8b773858153b732753285b17385815361b2753285b1b32191b0b690b31073858153a0b2753285b1b251b051)) = box21995_9_gram84_run0 := by decide +kernel

private def box21995_9_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram84_run0.bind (run row21995Orientation.signs 29 0x7385a1647532a6b0a091a0877385a164815380537053753285b1a6b0a8b7a0877385815380537053b732753285b1a091a8b77385a1648153b732))).map Grid.toRows)
private def box21995_9_gram84_run32 : Option (Grid 12) := box21995_9_gram84_run32Rows.map Grid.ofRows
private theorem box21995_9_gram84_run32_eq : (box21995_9_gram84_run0.bind (run row21995Orientation.signs 29 0x7385a1647532a6b0a091a0877385a164815380537053753285b1a6b0a8b7a0877385815380537053b732753285b1a091a8b77385a1648153b732)) = box21995_9_gram84_run32 := by decide +kernel

private theorem box21995_9_gram84_run : box21995_9_gram82_right.bind (run row21995Orientation.signs 61 0x7385a1647532a6b0a091a0877385a164815380537053753285b1a6b0a8b7a0877385815380537053b732753285b1a091a8b77385a1648153b732753285b1a6b0a0877385815380537053753285b1a8b773858153b732753285b17385815361b2753285b1b32191b0b690b31073858153a0b2753285b1b251b051) = box21995_9_gram84_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x7385a1647532a6b0a091a0877385a164815380537053753285b1a6b0a8b7a0877385815380537053b732753285b1a091a8b77385a1648153b732753285b1a6b0a0877385815380537053753285b1a8b773858153b732753285b17385815361b2753285b1b32191b0b690b31073858153a0b2753285b1b251b051 box21995_9_gram84_run0_eq (box21995_9_gram84_run32_eq)

private def box21995_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram84_run32 0 0 0 5 (169869569659462) false).map Grid.toRows)
private def box21995_9_gram84_left : Option (Grid 12) := box21995_9_gram84_leftRows.map Grid.ofRows
private theorem box21995_9_gram84_left_eq : splitChild? row21995Orientation.signs box21995_9_gram84_run32 0 0 0 5 (169869569659462) false = box21995_9_gram84_left := by decide +kernel

private def box21995_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram84_run32 0 0 0 5 (169869569659462) true).map Grid.toRows)
private def box21995_9_gram84_right : Option (Grid 12) := box21995_9_gram84_rightRows.map Grid.ofRows
private theorem box21995_9_gram84_right_eq : splitChild? row21995Orientation.signs box21995_9_gram84_run32 0 0 0 5 (169869569659462) true = box21995_9_gram84_right := by decide +kernel

private def box21995_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram84_left.bind (run row21995Orientation.signs 25 0xb1a7a187a16461b2b732a6b0b69021307120321071baa0877385a1648053705361b260b2b732a091b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram85_run0 : Option (Grid 12) := box21995_9_gram85_run0Rows.map Grid.ofRows
private theorem box21995_9_gram85_run0_eq : (box21995_9_gram84_left.bind (run row21995Orientation.signs 25 0xb1a7a187a16461b2b732a6b0b69021307120321071baa0877385a1648053705361b260b2b732a091b351b251b05121505310)) = box21995_9_gram85_run0 := by decide +kernel

private theorem box21995_9_gram85_run : box21995_9_gram84_left.bind (run row21995Orientation.signs 25 0xb1a7a187a16461b2b732a6b0b69021307120321071baa0877385a1648053705361b260b2b732a091b351b251b05121505310) = box21995_9_gram85_run0 :=
  box21995_9_gram85_run0_eq

def box21995_9_gram85 : Tree 12 := .close 25 0xb1a7a187a16461b2b732a6b0b69021307120321071baa0877385a1648053705361b260b2b732a091b351b251b05121505310
private theorem box21995_9_gram85_checked : box21995_9_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram85_run (by decide +kernel)

private def box21995_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram84_right.bind (run row21995Orientation.signs 32 0xb781b75171baa164815361b2b7327532713285b1b251b321a6b0b69021303210a0877385815380537053a8b260b2753285b182b1a091b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram86_run0 : Option (Grid 12) := box21995_9_gram86_run0Rows.map Grid.ofRows
private theorem box21995_9_gram86_run0_eq : (box21995_9_gram84_right.bind (run row21995Orientation.signs 32 0xb781b75171baa164815361b2b7327532713285b1b251b321a6b0b69021303210a0877385815380537053a8b260b2753285b182b1a091b351b251b05121505310)) = box21995_9_gram86_run0 := by decide +kernel

private theorem box21995_9_gram86_run : box21995_9_gram84_right.bind (run row21995Orientation.signs 32 0xb781b75171baa164815361b2b7327532713285b1b251b321a6b0b69021303210a0877385815380537053a8b260b2753285b182b1a091b351b251b05121505310) = box21995_9_gram86_run0 :=
  box21995_9_gram86_run0_eq

def box21995_9_gram86 : Tree 12 := .close 32 0xb781b75171baa164815361b2b7327532713285b1b251b321a6b0b69021303210a0877385815380537053a8b260b2753285b182b1a091b351b251b05121505310
private theorem box21995_9_gram86_checked : box21995_9_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram86_run (by decide +kernel)

def box21995_9_gram84 : Tree 12 := .split 61 0x7385a1647532a6b0a091a0877385a164815380537053753285b1a6b0a8b7a0877385815380537053b732753285b1a091a8b77385a1648153b732753285b1a6b0a0877385815380537053753285b1a8b773858153b732753285b17385815361b2753285b1b32191b0b690b31073858153a0b2753285b1b251b051 0 5 (169869569659462) box21995_9_gram85 box21995_9_gram86
private theorem box21995_9_gram84_checked : box21995_9_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram84_run box21995_9_gram84_left_eq box21995_9_gram84_right_eq box21995_9_gram85_checked box21995_9_gram86_checked

def box21995_9_gram82 : Tree 12 := .split 29 0x7132b781213032107385753271322130712032107385753221303210738575322130b7203210738570537532b251213032107385b05121505310 1 11 (97705804151320) box21995_9_gram83 box21995_9_gram84
private theorem box21995_9_gram82_checked : box21995_9_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram82_run box21995_9_gram82_left_eq box21995_9_gram82_right_eq box21995_9_gram83_checked box21995_9_gram84_checked

private def box21995_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram81_right.bind (run row21995Orientation.signs 2 0x32505310))).map Grid.toRows)
private def box21995_9_gram87_run0 : Option (Grid 12) := box21995_9_gram87_run0Rows.map Grid.ofRows
private theorem box21995_9_gram87_run0_eq : (box21995_9_gram81_right.bind (run row21995Orientation.signs 2 0x32505310)) = box21995_9_gram87_run0 := by decide +kernel

private theorem box21995_9_gram87_run : box21995_9_gram81_right.bind (run row21995Orientation.signs 2 0x32505310) = box21995_9_gram87_run0 :=
  box21995_9_gram87_run0_eq

private def box21995_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram87_run0 0 0 1 11 (97705804151320) false).map Grid.toRows)
private def box21995_9_gram87_left : Option (Grid 12) := box21995_9_gram87_leftRows.map Grid.ofRows
private theorem box21995_9_gram87_left_eq : splitChild? row21995Orientation.signs box21995_9_gram87_run0 0 0 1 11 (97705804151320) false = box21995_9_gram87_left := by decide +kernel

private def box21995_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram87_run0 0 0 1 11 (97705804151320) true).map Grid.toRows)
private def box21995_9_gram87_right : Option (Grid 12) := box21995_9_gram87_rightRows.map Grid.ofRows
private theorem box21995_9_gram87_right_eq : splitChild? row21995Orientation.signs box21995_9_gram87_run0 0 0 1 11 (97705804151320) true = box21995_9_gram87_right := by decide +kernel

private def box21995_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram87_left.bind (run row21995Orientation.signs 2 0x738585b1))).map Grid.toRows)
private def box21995_9_gram88_run0 : Option (Grid 12) := box21995_9_gram88_run0Rows.map Grid.ofRows
private theorem box21995_9_gram88_run0_eq : (box21995_9_gram87_left.bind (run row21995Orientation.signs 2 0x738585b1)) = box21995_9_gram88_run0 := by decide +kernel

private theorem box21995_9_gram88_run : box21995_9_gram87_left.bind (run row21995Orientation.signs 2 0x738585b1) = box21995_9_gram88_run0 :=
  box21995_9_gram88_run0_eq

private def box21995_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram88_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram88_left : Option (Grid 12) := box21995_9_gram88_leftRows.map Grid.ofRows
private theorem box21995_9_gram88_left_eq : splitChild? row21995Orientation.signs box21995_9_gram88_run0 0 0 0 5 (180616047530427) false = box21995_9_gram88_left := by decide +kernel

private def box21995_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram88_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram88_right : Option (Grid 12) := box21995_9_gram88_rightRows.map Grid.ofRows
private theorem box21995_9_gram88_right_eq : splitChild? row21995Orientation.signs box21995_9_gram88_run0 0 0 0 5 (180616047530427) true = box21995_9_gram88_right := by decide +kernel

private def box21995_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram88_left.bind (run row21995Orientation.signs 32 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7a0877385a164b7327532713285b1a0b1a891a091b7817051a6b0b46071baa187a0877385a16481538053705361b2b7327532713285b1a091a6b091b0b690a8b7a0877385a16490838153705361b2b732753285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b2b7327532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram89_run0 : Option (Grid 12) := box21995_9_gram89_run0Rows.map Grid.ofRows
private theorem box21995_9_gram89_run0_eq : (box21995_9_gram88_left.bind (run row21995Orientation.signs 32 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7a0877385a164b7327532713285b1a0b1a891a091b7817051a6b0b46071baa187a0877385a16481538053705361b2b7327532713285b1a091a6b091b0b690a8b7a0877385a16490838153705361b2b732753285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b2b7327532713282b1b351b251b051325021505310)) = box21995_9_gram89_run0 := by decide +kernel

private def box21995_9_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram89_run0.bind (run row21995Orientation.signs 32 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7a0877385a164b7327532713285b1a0b1a891a091b7817051a6b0b46071baa187a0877385a16481538053705361b2b7327532713285b1a091a6b091b0b690a8b7))).map Grid.toRows)
private def box21995_9_gram89_run32 : Option (Grid 12) := box21995_9_gram89_run32Rows.map Grid.ofRows
private theorem box21995_9_gram89_run32_eq : (box21995_9_gram89_run0.bind (run row21995Orientation.signs 32 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7a0877385a164b7327532713285b1a0b1a891a091b7817051a6b0b46071baa187a0877385a16481538053705361b2b7327532713285b1a091a6b091b0b690a8b7)) = box21995_9_gram89_run32 := by decide +kernel

private def box21995_9_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram89_run32.bind (run row21995Orientation.signs 15 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7))).map Grid.toRows)
private def box21995_9_gram89_run64 : Option (Grid 12) := box21995_9_gram89_run64Rows.map Grid.ofRows
private theorem box21995_9_gram89_run64_eq : (box21995_9_gram89_run32.bind (run row21995Orientation.signs 15 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7)) = box21995_9_gram89_run64 := by decide +kernel

private theorem box21995_9_gram89_run : box21995_9_gram88_left.bind (run row21995Orientation.signs 79 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7a0877385a164b7327532713285b1a0b1a891a091b7817051a6b0b46071baa187a0877385a16481538053705361b2b7327532713285b1a091a6b091b0b690a8b7a0877385a16490838153705361b2b732753285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b2b7327532713282b1b351b251b051325021505310) = box21995_9_gram89_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7a0877385a164b7327532713285b1a0b1a891a091b7817051a6b0b46071baa187a0877385a16481538053705361b2b7327532713285b1a091a6b091b0b690a8b7a0877385a16490838153705361b2b732753285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b2b7327532713282b1b351b251b051325021505310 box21995_9_gram89_run0_eq (run_from_eq row21995Orientation.signs 32 15 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7a0877385a164b7327532713285b1a0b1a891a091b7817051a6b0b46071baa187a0877385a16481538053705361b2b7327532713285b1a091a6b091b0b690a8b7 box21995_9_gram89_run32_eq (box21995_9_gram89_run64_eq))

def box21995_9_gram89 : Tree 12 := .close 79 0xb17571a4a174a1647532713274b1b4a1b7817321a6b074ba71baa1b8a8b7a0877385a164b7327532713285b1a0b1a891a091b7817051a6b0b46071baa187a0877385a16481538053705361b2b7327532713285b1a091a6b091b0b690a8b7a0877385a16490838153705361b2b732753285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b2b7327532713282b1b351b251b051325021505310
private theorem box21995_9_gram89_checked : box21995_9_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram89_run (by decide +kernel)

private def box21995_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram88_right.bind (run row21995Orientation.signs 32 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8a0877385a1647053b7327532a0b1a891a6b0a187a0877385a164705361b2753285b1a891a091a6b091b0b690a187a0877385a164908381537053a8b261b27532713285b1a6b0b690a087738598b380b3908382538153a8b27052753285b17120b3103210738598b38253815380537053a0b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram90_run0 : Option (Grid 12) := box21995_9_gram90_run0Rows.map Grid.ofRows
private theorem box21995_9_gram90_run0_eq : (box21995_9_gram88_right.bind (run row21995Orientation.signs 32 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8a0877385a1647053b7327532a0b1a891a6b0a187a0877385a164705361b2753285b1a891a091a6b091b0b690a187a0877385a164908381537053a8b261b27532713285b1a6b0b690a087738598b380b3908382538153a8b27052753285b17120b3103210738598b38253815380537053a0b27532b351b251b051325021505310)) = box21995_9_gram90_run0 := by decide +kernel

private def box21995_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram90_run0.bind (run row21995Orientation.signs 32 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8a0877385a1647053b7327532a0b1a891a6b0a187a0877385a164705361b2753285b1a891a091a6b091b0b690a187a0877385a164908381537053a8b261b27532))).map Grid.toRows)
private def box21995_9_gram90_run32 : Option (Grid 12) := box21995_9_gram90_run32Rows.map Grid.ofRows
private theorem box21995_9_gram90_run32_eq : (box21995_9_gram90_run0.bind (run row21995Orientation.signs 32 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8a0877385a1647053b7327532a0b1a891a6b0a187a0877385a164705361b2753285b1a891a091a6b091b0b690a187a0877385a164908381537053a8b261b27532)) = box21995_9_gram90_run32 := by decide +kernel

private def box21995_9_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram90_run32.bind (run row21995Orientation.signs 32 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8))).map Grid.toRows)
private def box21995_9_gram90_run64 : Option (Grid 12) := box21995_9_gram90_run64Rows.map Grid.ofRows
private theorem box21995_9_gram90_run64_eq : (box21995_9_gram90_run32.bind (run row21995Orientation.signs 32 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8)) = box21995_9_gram90_run64 := by decide +kernel

private def box21995_9_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram90_run64.bind (run row21995Orientation.signs 2 0xa18771b5))).map Grid.toRows)
private def box21995_9_gram90_run96 : Option (Grid 12) := box21995_9_gram90_run96Rows.map Grid.ofRows
private theorem box21995_9_gram90_run96_eq : (box21995_9_gram90_run64.bind (run row21995Orientation.signs 2 0xa18771b5)) = box21995_9_gram90_run96 := by decide +kernel

private theorem box21995_9_gram90_run : box21995_9_gram88_right.bind (run row21995Orientation.signs 98 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8a0877385a1647053b7327532a0b1a891a6b0a187a0877385a164705361b2753285b1a891a091a6b091b0b690a187a0877385a164908381537053a8b261b27532713285b1a6b0b690a087738598b380b3908382538153a8b27052753285b17120b3103210738598b38253815380537053a0b27532b351b251b051325021505310) = box21995_9_gram90_run96 :=
  run_from_eq row21995Orientation.signs 32 66 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8a0877385a1647053b7327532a0b1a891a6b0a187a0877385a164705361b2753285b1a891a091a6b091b0b690a187a0877385a164908381537053a8b261b27532713285b1a6b0b690a087738598b380b3908382538153a8b27052753285b17120b3103210738598b38253815380537053a0b27532b351b251b051325021505310 box21995_9_gram90_run0_eq (run_from_eq row21995Orientation.signs 32 34 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8a0877385a1647053b7327532a0b1a891a6b0a187a0877385a164705361b2753285b1a891a091a6b091b0b690a187a0877385a164908381537053a8b261b27532 box21995_9_gram90_run32_eq (run_from_eq row21995Orientation.signs 32 2 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8 box21995_9_gram90_run64_eq (box21995_9_gram90_run96_eq)))

def box21995_9_gram90 : Tree 12 := .close 98 0xa18771b5a875a164a532853275328132a8b1a5b175b1a2b1b781a2718271a321a6b071baa3b8a1b8a8b7a187a087a164a273a2b1a0b1a891b7817051a6b0a3b071baa3b8a0877385a1647053b7327532a0b1a891a6b0a187a0877385a164705361b2753285b1a891a091a6b091b0b690a187a0877385a164908381537053a8b261b27532713285b1a6b0b690a087738598b380b3908382538153a8b27052753285b17120b3103210738598b38253815380537053a0b27532b351b251b051325021505310
private theorem box21995_9_gram90_checked : box21995_9_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram90_run (by decide +kernel)

def box21995_9_gram88 : Tree 12 := .split 2 0x738585b1 0 5 (180616047530427) box21995_9_gram89 box21995_9_gram90
private theorem box21995_9_gram88_checked : box21995_9_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram87_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram88_run box21995_9_gram88_left_eq box21995_9_gram88_right_eq box21995_9_gram89_checked box21995_9_gram90_checked

private def box21995_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram87_right.bind (run row21995Orientation.signs 8 0x7385753273857532b690738585b1b051))).map Grid.toRows)
private def box21995_9_gram91_run0 : Option (Grid 12) := box21995_9_gram91_run0Rows.map Grid.ofRows
private theorem box21995_9_gram91_run0_eq : (box21995_9_gram87_right.bind (run row21995Orientation.signs 8 0x7385753273857532b690738585b1b051)) = box21995_9_gram91_run0 := by decide +kernel

private theorem box21995_9_gram91_run : box21995_9_gram87_right.bind (run row21995Orientation.signs 8 0x7385753273857532b690738585b1b051) = box21995_9_gram91_run0 :=
  box21995_9_gram91_run0_eq

private def box21995_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram91_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram91_left : Option (Grid 12) := box21995_9_gram91_leftRows.map Grid.ofRows
private theorem box21995_9_gram91_left_eq : splitChild? row21995Orientation.signs box21995_9_gram91_run0 0 0 0 5 (180616047530427) false = box21995_9_gram91_left := by decide +kernel

private def box21995_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram91_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram91_right : Option (Grid 12) := box21995_9_gram91_rightRows.map Grid.ofRows
private theorem box21995_9_gram91_right_eq : splitChild? row21995Orientation.signs box21995_9_gram91_run0 0 0 0 5 (180616047530427) true = box21995_9_gram91_right := by decide +kernel

private def box21995_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram91_left.bind (run row21995Orientation.signs 32 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a0877385a164815380537053b7327532713285b154b1a091a6b0b460a8b7a0877385a164815380537053a8b261b2b732753285b1a091b781a6b0b690a0877385a164825381537053a8b261b260b27532713285b1a6b091b0b6903210a087738598b380b3825381537053a8b2a0b260b2b732753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram92_run0 : Option (Grid 12) := box21995_9_gram92_run0Rows.map Grid.ofRows
private theorem box21995_9_gram92_run0_eq : (box21995_9_gram91_left.bind (run row21995Orientation.signs 32 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a0877385a164815380537053b7327532713285b154b1a091a6b0b460a8b7a0877385a164815380537053a8b261b2b732753285b1a091b781a6b0b690a0877385a164825381537053a8b261b260b27532713285b1a6b091b0b6903210a087738598b380b3825381537053a8b2a0b260b2b732753282b1b351b251b051325021505310)) = box21995_9_gram92_run0 := by decide +kernel

private def box21995_9_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram92_run0.bind (run row21995Orientation.signs 32 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a0877385a164815380537053b7327532713285b154b1a091a6b0b460a8b7a0877385a164815380537053a8b261b2b732753285b1a091b781a6b0b690a0877385a164))).map Grid.toRows)
private def box21995_9_gram92_run32 : Option (Grid 12) := box21995_9_gram92_run32Rows.map Grid.ofRows
private theorem box21995_9_gram92_run32_eq : (box21995_9_gram92_run0.bind (run row21995Orientation.signs 32 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a0877385a164815380537053b7327532713285b154b1a091a6b0b460a8b7a0877385a164815380537053a8b261b2b732753285b1a091b781a6b0b690a0877385a164)) = box21995_9_gram92_run32 := by decide +kernel

private def box21995_9_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram92_run32.bind (run row21995Orientation.signs 32 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a087))).map Grid.toRows)
private def box21995_9_gram92_run64 : Option (Grid 12) := box21995_9_gram92_run64Rows.map Grid.ofRows
private theorem box21995_9_gram92_run64_eq : (box21995_9_gram92_run32.bind (run row21995Orientation.signs 32 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a087)) = box21995_9_gram92_run64 := by decide +kernel

private def box21995_9_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram92_run64.bind (run row21995Orientation.signs 10 0x746276b142b1b781b471b690b46074ba71ba61b4))).map Grid.toRows)
private def box21995_9_gram92_run96 : Option (Grid 12) := box21995_9_gram92_run96Rows.map Grid.ofRows
private theorem box21995_9_gram92_run96_eq : (box21995_9_gram92_run64.bind (run row21995Orientation.signs 10 0x746276b142b1b781b471b690b46074ba71ba61b4)) = box21995_9_gram92_run96 := by decide +kernel

private theorem box21995_9_gram92_run : box21995_9_gram91_left.bind (run row21995Orientation.signs 106 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a0877385a164815380537053b7327532713285b154b1a091a6b0b460a8b7a0877385a164815380537053a8b261b2b732753285b1a091b781a6b0b690a0877385a164825381537053a8b261b260b27532713285b1a6b091b0b6903210a087738598b380b3825381537053a8b2a0b260b2b732753282b1b351b251b051325021505310) = box21995_9_gram92_run96 :=
  run_from_eq row21995Orientation.signs 32 74 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a0877385a164815380537053b7327532713285b154b1a091a6b0b460a8b7a0877385a164815380537053a8b261b2b732753285b1a091b781a6b0b690a0877385a164825381537053a8b261b260b27532713285b1a6b091b0b6903210a087738598b380b3825381537053a8b2a0b260b2b732753282b1b351b251b051325021505310 box21995_9_gram92_run0_eq (run_from_eq row21995Orientation.signs 32 42 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a0877385a164815380537053b7327532713285b154b1a091a6b0b460a8b7a0877385a164815380537053a8b261b2b732753285b1a091b781a6b0b690a0877385a164 box21995_9_gram92_run32_eq (run_from_eq row21995Orientation.signs 32 10 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a087 box21995_9_gram92_run64_eq (box21995_9_gram92_run96_eq)))

def box21995_9_gram92 : Tree 12 := .close 106 0x746276b142b1b781b471b690b46074ba71ba61b4a1646072b462764242b1b781b471b751b45174517051a6b076b074ba71baa087a1648053b7327532713285b1a891a091b78154717051a6b074ba71baa187a0877385a164815380537053b7327532713285b154b1a091a6b0b460a8b7a0877385a164815380537053a8b261b2b732753285b1a091b781a6b0b690a0877385a164825381537053a8b261b260b27532713285b1a6b091b0b6903210a087738598b380b3825381537053a8b2a0b260b2b732753282b1b351b251b051325021505310
private theorem box21995_9_gram92_checked : box21995_9_gram92.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram92_run (by decide +kernel)

private def box21995_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram91_right.bind (run row21995Orientation.signs 11 0x7385908375323210738598b380537532b35121505310))).map Grid.toRows)
private def box21995_9_gram93_run0 : Option (Grid 12) := box21995_9_gram93_run0Rows.map Grid.ofRows
private theorem box21995_9_gram93_run0_eq : (box21995_9_gram91_right.bind (run row21995Orientation.signs 11 0x7385908375323210738598b380537532b35121505310)) = box21995_9_gram93_run0 := by decide +kernel

private theorem box21995_9_gram93_run : box21995_9_gram91_right.bind (run row21995Orientation.signs 11 0x7385908375323210738598b380537532b35121505310) = box21995_9_gram93_run0 :=
  box21995_9_gram93_run0_eq

private def box21995_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram93_run0 0 0 1 11 (100566896354759) false).map Grid.toRows)
private def box21995_9_gram93_left : Option (Grid 12) := box21995_9_gram93_leftRows.map Grid.ofRows
private theorem box21995_9_gram93_left_eq : splitChild? row21995Orientation.signs box21995_9_gram93_run0 0 0 1 11 (100566896354759) false = box21995_9_gram93_left := by decide +kernel

private def box21995_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram93_run0 0 0 1 11 (100566896354759) true).map Grid.toRows)
private def box21995_9_gram93_right : Option (Grid 12) := box21995_9_gram93_rightRows.map Grid.ofRows
private theorem box21995_9_gram93_right_eq : splitChild? row21995Orientation.signs box21995_9_gram93_run0 0 0 1 11 (100566896354759) true = box21995_9_gram93_right := by decide +kernel

private def box21995_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram93_left.bind (run row21995Orientation.signs 32 0xb06460727052764276b175b142b140b1b781b471b75174ba71bab4a7a16461b2b732713274b1b781a6b0b690b46074ba71ba7385a164908361b2b7327532713285b1a6b061b0b690b460a087738598b380b381537053a8b2a0b260b2753285b182b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram94_run0 : Option (Grid 12) := box21995_9_gram94_run0Rows.map Grid.ofRows
private theorem box21995_9_gram94_run0_eq : (box21995_9_gram93_left.bind (run row21995Orientation.signs 32 0xb06460727052764276b175b142b140b1b781b471b75174ba71bab4a7a16461b2b732713274b1b781a6b0b690b46074ba71ba7385a164908361b2b7327532713285b1a6b061b0b690b460a087738598b380b381537053a8b2a0b260b2753285b182b1b351b251b051)) = box21995_9_gram94_run0 := by decide +kernel

private def box21995_9_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram94_run0.bind (run row21995Orientation.signs 20 0xb06460727052764276b175b142b140b1b781b471b75174ba71bab4a7a16461b2b732713274b1b781))).map Grid.toRows)
private def box21995_9_gram94_run32 : Option (Grid 12) := box21995_9_gram94_run32Rows.map Grid.ofRows
private theorem box21995_9_gram94_run32_eq : (box21995_9_gram94_run0.bind (run row21995Orientation.signs 20 0xb06460727052764276b175b142b140b1b781b471b75174ba71bab4a7a16461b2b732713274b1b781)) = box21995_9_gram94_run32 := by decide +kernel

private theorem box21995_9_gram94_run : box21995_9_gram93_left.bind (run row21995Orientation.signs 52 0xb06460727052764276b175b142b140b1b781b471b75174ba71bab4a7a16461b2b732713274b1b781a6b0b690b46074ba71ba7385a164908361b2b7327532713285b1a6b061b0b690b460a087738598b380b381537053a8b2a0b260b2753285b182b1b351b251b051) = box21995_9_gram94_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb06460727052764276b175b142b140b1b781b471b75174ba71bab4a7a16461b2b732713274b1b781a6b0b690b46074ba71ba7385a164908361b2b7327532713285b1a6b061b0b690b460a087738598b380b381537053a8b2a0b260b2753285b182b1b351b251b051 box21995_9_gram94_run0_eq (box21995_9_gram94_run32_eq)

def box21995_9_gram94 : Tree 12 := .close 52 0xb06460727052764276b175b142b140b1b781b471b75174ba71bab4a7a16461b2b732713274b1b781a6b0b690b46074ba71ba7385a164908361b2b7327532713285b1a6b061b0b690b460a087738598b380b381537053a8b2a0b260b2753285b182b1b351b251b051
private theorem box21995_9_gram94_checked : box21995_9_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram93_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram94_run (by decide +kernel)

private def box21995_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram93_right.bind (run row21995Orientation.signs 32 0x74b1b781b471b46074ba71baa16461b2b732713274b140b1b7817321a6b0b690b46071baa187a0877385a16485b380b390837053a8b261b2b73275327132a6b0b690b310a087738598b382b380b37053a8b2a0b260b2753285b182b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram95_run0 : Option (Grid 12) := box21995_9_gram95_run0Rows.map Grid.ofRows
private theorem box21995_9_gram95_run0_eq : (box21995_9_gram93_right.bind (run row21995Orientation.signs 32 0x74b1b781b471b46074ba71baa16461b2b732713274b140b1b7817321a6b0b690b46071baa187a0877385a16485b380b390837053a8b261b2b73275327132a6b0b690b310a087738598b382b380b37053a8b2a0b260b2753285b182b1b351b251b051)) = box21995_9_gram95_run0 := by decide +kernel

private def box21995_9_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram95_run0.bind (run row21995Orientation.signs 17 0x74b1b781b471b46074ba71baa16461b2b732713274b140b1b7817321a6b0b690b460))).map Grid.toRows)
private def box21995_9_gram95_run32 : Option (Grid 12) := box21995_9_gram95_run32Rows.map Grid.ofRows
private theorem box21995_9_gram95_run32_eq : (box21995_9_gram95_run0.bind (run row21995Orientation.signs 17 0x74b1b781b471b46074ba71baa16461b2b732713274b140b1b7817321a6b0b690b460)) = box21995_9_gram95_run32 := by decide +kernel

private theorem box21995_9_gram95_run : box21995_9_gram93_right.bind (run row21995Orientation.signs 49 0x74b1b781b471b46074ba71baa16461b2b732713274b140b1b7817321a6b0b690b46071baa187a0877385a16485b380b390837053a8b261b2b73275327132a6b0b690b310a087738598b382b380b37053a8b2a0b260b2753285b182b1b351b251b051) = box21995_9_gram95_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x74b1b781b471b46074ba71baa16461b2b732713274b140b1b7817321a6b0b690b46071baa187a0877385a16485b380b390837053a8b261b2b73275327132a6b0b690b310a087738598b382b380b37053a8b2a0b260b2753285b182b1b351b251b051 box21995_9_gram95_run0_eq (box21995_9_gram95_run32_eq)

def box21995_9_gram95 : Tree 12 := .close 49 0x74b1b781b471b46074ba71baa16461b2b732713274b140b1b7817321a6b0b690b46071baa187a0877385a16485b380b390837053a8b261b2b73275327132a6b0b690b310a087738598b382b380b37053a8b2a0b260b2753285b182b1b351b251b051
private theorem box21995_9_gram95_checked : box21995_9_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram93_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram95_run (by decide +kernel)

def box21995_9_gram93 : Tree 12 := .split 11 0x7385908375323210738598b380537532b35121505310 1 11 (100566896354759) box21995_9_gram94 box21995_9_gram95
private theorem box21995_9_gram93_checked : box21995_9_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram93_run box21995_9_gram93_left_eq box21995_9_gram93_right_eq box21995_9_gram94_checked box21995_9_gram95_checked

def box21995_9_gram91 : Tree 12 := .split 8 0x7385753273857532b690738585b1b051 0 5 (180616047530427) box21995_9_gram92 box21995_9_gram93
private theorem box21995_9_gram91_checked : box21995_9_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram87_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram91_run box21995_9_gram91_left_eq box21995_9_gram91_right_eq box21995_9_gram92_checked box21995_9_gram93_checked

def box21995_9_gram87 : Tree 12 := .split 2 0x32505310 1 11 (97705804151320) box21995_9_gram88 box21995_9_gram91
private theorem box21995_9_gram87_checked : box21995_9_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram87_run box21995_9_gram87_left_eq box21995_9_gram87_right_eq box21995_9_gram88_checked box21995_9_gram91_checked

def box21995_9_gram81 : Tree 12 := .split 0 0x0 0 5 (175242808594945) box21995_9_gram82 box21995_9_gram87
theorem box21995_9_gram81_checked : box21995_9_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram80_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram81_run box21995_9_gram81_left_eq box21995_9_gram81_right_eq box21995_9_gram82_checked box21995_9_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
