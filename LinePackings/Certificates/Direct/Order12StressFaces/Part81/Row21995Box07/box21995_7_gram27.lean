module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram26_left.bind (run row21995Orientation.signs 7 0xb690213032107032b05121505310))).map Grid.toRows)
private def box21995_7_gram27_run0 : Option (Grid 12) := box21995_7_gram27_run0Rows.map Grid.ofRows
private theorem box21995_7_gram27_run0_eq : (box21995_7_gram26_left.bind (run row21995Orientation.signs 7 0xb690213032107032b05121505310)) = box21995_7_gram27_run0 := by decide +kernel

private theorem box21995_7_gram27_run : box21995_7_gram26_left.bind (run row21995Orientation.signs 7 0xb690213032107032b05121505310) = box21995_7_gram27_run0 :=
  box21995_7_gram27_run0_eq

private def box21995_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram27_run0 0 0 1 11 (79145591760653) false).map Grid.toRows)
private def box21995_7_gram27_left : Option (Grid 12) := box21995_7_gram27_leftRows.map Grid.ofRows
private theorem box21995_7_gram27_left_eq : splitChild? row21995Orientation.signs box21995_7_gram27_run0 0 0 1 11 (79145591760653) false = box21995_7_gram27_left := by decide +kernel

private def box21995_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram27_run0 0 0 1 11 (79145591760653) true).map Grid.toRows)
private def box21995_7_gram27_right : Option (Grid 12) := box21995_7_gram27_rightRows.map Grid.ofRows
private theorem box21995_7_gram27_right_eq : splitChild? row21995Orientation.signs box21995_7_gram27_run0 0 0 1 11 (79145591760653) true = box21995_7_gram27_right := by decide +kernel

private def box21995_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram27_left.bind (run row21995Orientation.signs 4 0xb690b762b251b051))).map Grid.toRows)
private def box21995_7_gram28_run0 : Option (Grid 12) := box21995_7_gram28_run0Rows.map Grid.ofRows
private theorem box21995_7_gram28_run0_eq : (box21995_7_gram27_left.bind (run row21995Orientation.signs 4 0xb690b762b251b051)) = box21995_7_gram28_run0 := by decide +kernel

private theorem box21995_7_gram28_run : box21995_7_gram27_left.bind (run row21995Orientation.signs 4 0xb690b762b251b051) = box21995_7_gram28_run0 :=
  box21995_7_gram28_run0_eq

private def box21995_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram28_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box21995_7_gram28_left : Option (Grid 12) := box21995_7_gram28_leftRows.map Grid.ofRows
private theorem box21995_7_gram28_left_eq : splitChild? row21995Orientation.signs box21995_7_gram28_run0 0 0 0 5 (174479138103757) false = box21995_7_gram28_left := by decide +kernel

private def box21995_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram28_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box21995_7_gram28_right : Option (Grid 12) := box21995_7_gram28_rightRows.map Grid.ofRows
private theorem box21995_7_gram28_right_eq : splitChild? row21995Orientation.signs box21995_7_gram28_run0 0 0 0 5 (174479138103757) true = box21995_7_gram28_right := by decide +kernel

private def box21995_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram28_left.bind (run row21995Orientation.signs 32 0xb62161a4a6b0a094a0b1a0519460a1b8a8b7a16461b2b7814051a541a6b021303210a1b8a8b7a187a0877053a8b2a0b27532713254b1b781b251b690b490b46021307120321073858253715380537053b05121505310))).map Grid.toRows)
private def box21995_7_gram29_run0 : Option (Grid 12) := box21995_7_gram29_run0Rows.map Grid.ofRows
private theorem box21995_7_gram29_run0_eq : (box21995_7_gram28_left.bind (run row21995Orientation.signs 32 0xb62161a4a6b0a094a0b1a0519460a1b8a8b7a16461b2b7814051a541a6b021303210a1b8a8b7a187a0877053a8b2a0b27532713254b1b781b251b690b490b46021307120321073858253715380537053b05121505310)) = box21995_7_gram29_run0 := by decide +kernel

private def box21995_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram29_run0.bind (run row21995Orientation.signs 11 0xb62161a4a6b0a094a0b1a0519460a1b8a8b7a16461b2))).map Grid.toRows)
private def box21995_7_gram29_run32 : Option (Grid 12) := box21995_7_gram29_run32Rows.map Grid.ofRows
private theorem box21995_7_gram29_run32_eq : (box21995_7_gram29_run0.bind (run row21995Orientation.signs 11 0xb62161a4a6b0a094a0b1a0519460a1b8a8b7a16461b2)) = box21995_7_gram29_run32 := by decide +kernel

private theorem box21995_7_gram29_run : box21995_7_gram28_left.bind (run row21995Orientation.signs 43 0xb62161a4a6b0a094a0b1a0519460a1b8a8b7a16461b2b7814051a541a6b021303210a1b8a8b7a187a0877053a8b2a0b27532713254b1b781b251b690b490b46021307120321073858253715380537053b05121505310) = box21995_7_gram29_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb62161a4a6b0a094a0b1a0519460a1b8a8b7a16461b2b7814051a541a6b021303210a1b8a8b7a187a0877053a8b2a0b27532713254b1b781b251b690b490b46021307120321073858253715380537053b05121505310 box21995_7_gram29_run0_eq (box21995_7_gram29_run32_eq)

def box21995_7_gram29 : Tree 12 := .close 43 0xb62161a4a6b0a094a0b1a0519460a1b8a8b7a16461b2b7814051a541a6b021303210a1b8a8b7a187a0877053a8b2a0b27532713254b1b781b251b690b490b46021307120321073858253715380537053b05121505310
private theorem box21995_7_gram29_checked : box21995_7_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram29_run (by decide +kernel)

private def box21995_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram28_right.bind (run row21995Orientation.signs 31 0xa1b8a8b7a164a6b0a0b1b781a1b8a8b77153b781a187738571537532a8b773857532b78173857153753261b07120321073857053a0b2b251b05121505310))).map Grid.toRows)
private def box21995_7_gram30_run0 : Option (Grid 12) := box21995_7_gram30_run0Rows.map Grid.ofRows
private theorem box21995_7_gram30_run0_eq : (box21995_7_gram28_right.bind (run row21995Orientation.signs 31 0xa1b8a8b7a164a6b0a0b1b781a1b8a8b77153b781a187738571537532a8b773857532b78173857153753261b07120321073857053a0b2b251b05121505310)) = box21995_7_gram30_run0 := by decide +kernel

private theorem box21995_7_gram30_run : box21995_7_gram28_right.bind (run row21995Orientation.signs 31 0xa1b8a8b7a164a6b0a0b1b781a1b8a8b77153b781a187738571537532a8b773857532b78173857153753261b07120321073857053a0b2b251b05121505310) = box21995_7_gram30_run0 :=
  box21995_7_gram30_run0_eq

private def box21995_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram30_run0 0 0 1 11 (73345692731866) false).map Grid.toRows)
private def box21995_7_gram30_left : Option (Grid 12) := box21995_7_gram30_leftRows.map Grid.ofRows
private theorem box21995_7_gram30_left_eq : splitChild? row21995Orientation.signs box21995_7_gram30_run0 0 0 1 11 (73345692731866) false = box21995_7_gram30_left := by decide +kernel

private def box21995_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram30_run0 0 0 1 11 (73345692731866) true).map Grid.toRows)
private def box21995_7_gram30_right : Option (Grid 12) := box21995_7_gram30_rightRows.map Grid.ofRows
private theorem box21995_7_gram30_right_eq : splitChild? row21995Orientation.signs box21995_7_gram30_run0 0 0 1 11 (73345692731866) true = box21995_7_gram30_right := by decide +kernel

private def box21995_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram30_left.bind (run row21995Orientation.signs 12 0xb261b621b61061a4a6b061b0b690a1b8a8b7a0b1b781b051))).map Grid.toRows)
private def box21995_7_gram31_run0 : Option (Grid 12) := box21995_7_gram31_run0Rows.map Grid.ofRows
private theorem box21995_7_gram31_run0_eq : (box21995_7_gram30_left.bind (run row21995Orientation.signs 12 0xb261b621b61061a4a6b061b0b690a1b8a8b7a0b1b781b051)) = box21995_7_gram31_run0 := by decide +kernel

private theorem box21995_7_gram31_run : box21995_7_gram30_left.bind (run row21995Orientation.signs 12 0xb261b621b61061a4a6b061b0b690a1b8a8b7a0b1b781b051) = box21995_7_gram31_run0 :=
  box21995_7_gram31_run0_eq

def box21995_7_gram31 : Tree 12 := .close 12 0xb261b621b61061a4a6b061b0b690a1b8a8b7a0b1b781b051
private theorem box21995_7_gram31_checked : box21995_7_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram31_run (by decide +kernel)

private def box21995_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram30_right.bind (run row21995Orientation.signs 22 0xb261b621b690b61061a49083a6b161a4a16498b3a6b061b0b690b310a1b8a8b78053a0b2a0b1b781b251b051))).map Grid.toRows)
private def box21995_7_gram32_run0 : Option (Grid 12) := box21995_7_gram32_run0Rows.map Grid.ofRows
private theorem box21995_7_gram32_run0_eq : (box21995_7_gram30_right.bind (run row21995Orientation.signs 22 0xb261b621b690b61061a49083a6b161a4a16498b3a6b061b0b690b310a1b8a8b78053a0b2a0b1b781b251b051)) = box21995_7_gram32_run0 := by decide +kernel

private theorem box21995_7_gram32_run : box21995_7_gram30_right.bind (run row21995Orientation.signs 22 0xb261b621b690b61061a49083a6b161a4a16498b3a6b061b0b690b310a1b8a8b78053a0b2a0b1b781b251b051) = box21995_7_gram32_run0 :=
  box21995_7_gram32_run0_eq

def box21995_7_gram32 : Tree 12 := .close 22 0xb261b621b690b61061a49083a6b161a4a16498b3a6b061b0b690b310a1b8a8b78053a0b2a0b1b781b251b051
private theorem box21995_7_gram32_checked : box21995_7_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram32_run (by decide +kernel)

def box21995_7_gram30 : Tree 12 := .split 31 0xa1b8a8b7a164a6b0a0b1b781a1b8a8b77153b781a187738571537532a8b773857532b78173857153753261b07120321073857053a0b2b251b05121505310 1 11 (73345692731866) box21995_7_gram31 box21995_7_gram32
private theorem box21995_7_gram30_checked : box21995_7_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram30_run box21995_7_gram30_left_eq box21995_7_gram30_right_eq box21995_7_gram31_checked box21995_7_gram32_checked

def box21995_7_gram28 : Tree 12 := .split 4 0xb690b762b251b051 0 5 (174479138103757) box21995_7_gram29 box21995_7_gram30
private theorem box21995_7_gram28_checked : box21995_7_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram28_run box21995_7_gram28_left_eq box21995_7_gram28_right_eq box21995_7_gram29_checked box21995_7_gram30_checked

private def box21995_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram27_right.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_7_gram33_run0 : Option (Grid 12) := box21995_7_gram33_run0Rows.map Grid.ofRows
private theorem box21995_7_gram33_run0_eq : (box21995_7_gram27_right.bind (run row21995Orientation.signs 1 0x7385)) = box21995_7_gram33_run0 := by decide +kernel

private theorem box21995_7_gram33_run : box21995_7_gram27_right.bind (run row21995Orientation.signs 1 0x7385) = box21995_7_gram33_run0 :=
  box21995_7_gram33_run0_eq

private def box21995_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram33_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box21995_7_gram33_left : Option (Grid 12) := box21995_7_gram33_leftRows.map Grid.ofRows
private theorem box21995_7_gram33_left_eq : splitChild? row21995Orientation.signs box21995_7_gram33_run0 0 0 0 5 (174479138103757) false = box21995_7_gram33_left := by decide +kernel

private def box21995_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram33_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box21995_7_gram33_right : Option (Grid 12) := box21995_7_gram33_rightRows.map Grid.ofRows
private theorem box21995_7_gram33_right_eq : splitChild? row21995Orientation.signs box21995_7_gram33_run0 0 0 0 5 (174479138103757) true = box21995_7_gram33_right := by decide +kernel

private def box21995_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram33_left.bind (run row21995Orientation.signs 32 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b73275327132a091b781b251b321a6b021303210a8b7a0877385a164705361b2a0b2b73275327132b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b321b46021303210a8b77385b73275327132b781b25191b0b6902130b72071203210738581537153805370537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram34_run0 : Option (Grid 12) := box21995_7_gram34_run0Rows.map Grid.ofRows
private theorem box21995_7_gram34_run0_eq : (box21995_7_gram33_left.bind (run row21995Orientation.signs 32 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b73275327132a091b781b251b321a6b021303210a8b7a0877385a164705361b2a0b2b73275327132b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b321b46021303210a8b77385b73275327132b781b25191b0b6902130b72071203210738581537153805370537532b351b251b051325021505310)) = box21995_7_gram34_run0 := by decide +kernel

private def box21995_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram34_run0.bind (run row21995Orientation.signs 32 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b73275327132a091b781b251b321a6b021303210a8b7a0877385a164705361b2a0b2b73275327132b781b251b321a6b021303210a8b7a08773857053a0b2b7327532))).map Grid.toRows)
private def box21995_7_gram34_run32 : Option (Grid 12) := box21995_7_gram34_run32Rows.map Grid.ofRows
private theorem box21995_7_gram34_run32_eq : (box21995_7_gram34_run0.bind (run row21995Orientation.signs 32 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b73275327132a091b781b251b321a6b021303210a8b7a0877385a164705361b2a0b2b73275327132b781b251b321a6b021303210a8b7a08773857053a0b2b7327532)) = box21995_7_gram34_run32 := by decide +kernel

private def box21995_7_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram34_run32.bind (run row21995Orientation.signs 32 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b732))).map Grid.toRows)
private def box21995_7_gram34_run64 : Option (Grid 12) := box21995_7_gram34_run64Rows.map Grid.ofRows
private theorem box21995_7_gram34_run64_eq : (box21995_7_gram34_run32.bind (run row21995Orientation.signs 32 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b732)) = box21995_7_gram34_run64 := by decide +kernel

private def box21995_7_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram34_run64.bind (run row21995Orientation.signs 9 0xb2818271b261b62181ba71baa1b861a4a164))).map Grid.toRows)
private def box21995_7_gram34_run96 : Option (Grid 12) := box21995_7_gram34_run96Rows.map Grid.ofRows
private theorem box21995_7_gram34_run96_eq : (box21995_7_gram34_run64.bind (run row21995Orientation.signs 9 0xb2818271b261b62181ba71baa1b861a4a164)) = box21995_7_gram34_run96 := by decide +kernel

private theorem box21995_7_gram34_run : box21995_7_gram33_left.bind (run row21995Orientation.signs 105 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b73275327132a091b781b251b321a6b021303210a8b7a0877385a164705361b2a0b2b73275327132b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b321b46021303210a8b77385b73275327132b781b25191b0b6902130b72071203210738581537153805370537532b351b251b051325021505310) = box21995_7_gram34_run96 :=
  run_from_eq row21995Orientation.signs 32 73 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b73275327132a091b781b251b321a6b021303210a8b7a0877385a164705361b2a0b2b73275327132b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b321b46021303210a8b77385b73275327132b781b25191b0b6902130b72071203210738581537153805370537532b351b251b051325021505310 box21995_7_gram34_run0_eq (run_from_eq row21995Orientation.signs 32 41 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b73275327132a091b781b251b321a6b021303210a8b7a0877385a164705361b2a0b2b73275327132b781b251b321a6b021303210a8b7a08773857053a0b2b7327532 box21995_7_gram34_run32_eq (run_from_eq row21995Orientation.signs 32 9 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b732 box21995_7_gram34_run64_eq (box21995_7_gram34_run96_eq)))

def box21995_7_gram34 : Tree 12 := .close 105 0xb2818271b261b62181ba71baa1b861a4a164b7627132a8b1a6b176b1b781a1b8a8b771a461a4a16461b2b781a6b0a087738571a4a16474b1a0b1b4a1a6b02130321074baa1b8a8b7a187a087a16461b2b73275327132a091b781b251b321a6b021303210a8b7a0877385a164705361b2a0b2b73275327132b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b321b46021303210a8b77385b73275327132b781b25191b0b6902130b72071203210738581537153805370537532b351b251b051325021505310
private theorem box21995_7_gram34_checked : box21995_7_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram34_run (by decide +kernel)

private def box21995_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram33_right.bind (run row21995Orientation.signs 9 0xb7207120321073857532b251b05121505310))).map Grid.toRows)
private def box21995_7_gram35_run0 : Option (Grid 12) := box21995_7_gram35_run0Rows.map Grid.ofRows
private theorem box21995_7_gram35_run0_eq : (box21995_7_gram33_right.bind (run row21995Orientation.signs 9 0xb7207120321073857532b251b05121505310)) = box21995_7_gram35_run0 := by decide +kernel

private theorem box21995_7_gram35_run : box21995_7_gram33_right.bind (run row21995Orientation.signs 9 0xb7207120321073857532b251b05121505310) = box21995_7_gram35_run0 :=
  box21995_7_gram35_run0_eq

private def box21995_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram35_run0 0 0 1 11 (84945490789440) false).map Grid.toRows)
private def box21995_7_gram35_left : Option (Grid 12) := box21995_7_gram35_leftRows.map Grid.ofRows
private theorem box21995_7_gram35_left_eq : splitChild? row21995Orientation.signs box21995_7_gram35_run0 0 0 1 11 (84945490789440) false = box21995_7_gram35_left := by decide +kernel

private def box21995_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram35_run0 0 0 1 11 (84945490789440) true).map Grid.toRows)
private def box21995_7_gram35_right : Option (Grid 12) := box21995_7_gram35_rightRows.map Grid.ofRows
private theorem box21995_7_gram35_right_eq : splitChild? row21995Orientation.signs box21995_7_gram35_run0 0 0 1 11 (84945490789440) true = box21995_7_gram35_right := by decide +kernel

private def box21995_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram35_left.bind (run row21995Orientation.signs 32 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a091b7814051a6b0a8b7a187a0877385a16471537053b7327532713254b1b781a6b091b061b0b690b460a8b7a0877385908371537053b7327532b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051))).map Grid.toRows)
private def box21995_7_gram36_run0 : Option (Grid 12) := box21995_7_gram36_run0Rows.map Grid.ofRows
private theorem box21995_7_gram36_run0_eq : (box21995_7_gram35_left.bind (run row21995Orientation.signs 32 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a091b7814051a6b0a8b7a187a0877385a16471537053b7327532713254b1b781a6b091b061b0b690b460a8b7a0877385908371537053b7327532b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051)) = box21995_7_gram36_run0 := by decide +kernel

private def box21995_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram36_run0.bind (run row21995Orientation.signs 32 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a091b7814051a6b0a8b7a187a0877385a16471537053b7327532713254b1b781a6b091b0))).map Grid.toRows)
private def box21995_7_gram36_run32 : Option (Grid 12) := box21995_7_gram36_run32Rows.map Grid.ofRows
private theorem box21995_7_gram36_run32_eq : (box21995_7_gram36_run0.bind (run row21995Orientation.signs 32 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a091b7814051a6b0a8b7a187a0877385a16471537053b7327532713254b1b781a6b091b0)) = box21995_7_gram36_run32 := by decide +kernel

private def box21995_7_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram36_run32.bind (run row21995Orientation.signs 32 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732))).map Grid.toRows)
private def box21995_7_gram36_run64 : Option (Grid 12) := box21995_7_gram36_run64Rows.map Grid.ofRows
private theorem box21995_7_gram36_run64_eq : (box21995_7_gram36_run32.bind (run row21995Orientation.signs 32 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732)) = box21995_7_gram36_run64 := by decide +kernel

private def box21995_7_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram36_run64.bind (run row21995Orientation.signs 27 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a087))).map Grid.toRows)
private def box21995_7_gram36_run96 : Option (Grid 12) := box21995_7_gram36_run96Rows.map Grid.ofRows
private theorem box21995_7_gram36_run96_eq : (box21995_7_gram36_run64.bind (run row21995Orientation.signs 27 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a087)) = box21995_7_gram36_run96 := by decide +kernel

private theorem box21995_7_gram36_run : box21995_7_gram35_left.bind (run row21995Orientation.signs 123 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a091b7814051a6b0a8b7a187a0877385a16471537053b7327532713254b1b781a6b091b061b0b690b460a8b7a0877385908371537053b7327532b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051) = box21995_7_gram36_run96 :=
  run_from_eq row21995Orientation.signs 32 91 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a091b7814051a6b0a8b7a187a0877385a16471537053b7327532713254b1b781a6b091b061b0b690b460a8b7a0877385908371537053b7327532b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051 box21995_7_gram36_run0_eq (run_from_eq row21995Orientation.signs 32 59 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a091b7814051a6b0a8b7a187a0877385a16471537053b7327532713254b1b781a6b091b0 box21995_7_gram36_run32_eq (run_from_eq row21995Orientation.signs 32 27 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732 box21995_7_gram36_run64_eq (box21995_7_gram36_run96_eq)))

private def box21995_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram36_run96 0 0 0 5 (179856510152127) false).map Grid.toRows)
private def box21995_7_gram36_left : Option (Grid 12) := box21995_7_gram36_leftRows.map Grid.ofRows
private theorem box21995_7_gram36_left_eq : splitChild? row21995Orientation.signs box21995_7_gram36_run96 0 0 0 5 (179856510152127) false = box21995_7_gram36_left := by decide +kernel

private def box21995_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram36_run96 0 0 0 5 (179856510152127) true).map Grid.toRows)
private def box21995_7_gram36_right : Option (Grid 12) := box21995_7_gram36_rightRows.map Grid.ofRows
private theorem box21995_7_gram36_right_eq : splitChild? row21995Orientation.signs box21995_7_gram36_run96 0 0 0 5 (179856510152127) true = box21995_7_gram36_right := by decide +kernel

private def box21995_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram36_left.bind (run row21995Orientation.signs 32 0xa18771a4a164a8b174b1b4a1a891a6b074baa1b8a187a087a094a164a06498b3815380537053a8b261b2b732713282b1a091b351b251b05140519460325021505310))).map Grid.toRows)
private def box21995_7_gram37_run0 : Option (Grid 12) := box21995_7_gram37_run0Rows.map Grid.ofRows
private theorem box21995_7_gram37_run0_eq : (box21995_7_gram36_left.bind (run row21995Orientation.signs 32 0xa18771a4a164a8b174b1b4a1a891a6b074baa1b8a187a087a094a164a06498b3815380537053a8b261b2b732713282b1a091b351b251b05140519460325021505310)) = box21995_7_gram37_run0 := by decide +kernel

private def box21995_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram37_run0.bind (run row21995Orientation.signs 1 0xa187))).map Grid.toRows)
private def box21995_7_gram37_run32 : Option (Grid 12) := box21995_7_gram37_run32Rows.map Grid.ofRows
private theorem box21995_7_gram37_run32_eq : (box21995_7_gram37_run0.bind (run row21995Orientation.signs 1 0xa187)) = box21995_7_gram37_run32 := by decide +kernel

private theorem box21995_7_gram37_run : box21995_7_gram36_left.bind (run row21995Orientation.signs 33 0xa18771a4a164a8b174b1b4a1a891a6b074baa1b8a187a087a094a164a06498b3815380537053a8b261b2b732713282b1a091b351b251b05140519460325021505310) = box21995_7_gram37_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa18771a4a164a8b174b1b4a1a891a6b074baa1b8a187a087a094a164a06498b3815380537053a8b261b2b732713282b1a091b351b251b05140519460325021505310 box21995_7_gram37_run0_eq (box21995_7_gram37_run32_eq)

def box21995_7_gram37 : Tree 12 := .close 33 0xa18771a4a164a8b174b1b4a1a891a6b074baa1b8a187a087a094a164a06498b3815380537053a8b261b2b732713282b1a091b351b251b05140519460325021505310
private theorem box21995_7_gram37_checked : box21995_7_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram37_run (by decide +kernel)

private def box21995_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram36_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a164a832a13271327451a6b0a3b061b0b460321074baa3b8a0877385a094a064825380537053a8b2b732a2b182b1a091b351b251b0514051a6b09460325021505310))).map Grid.toRows)
private def box21995_7_gram38_run0 : Option (Grid 12) := box21995_7_gram38_run0Rows.map Grid.ofRows
private theorem box21995_7_gram38_run0_eq : (box21995_7_gram36_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a164a832a13271327451a6b0a3b061b0b460321074baa3b8a0877385a094a064825380537053a8b2b732a2b182b1a091b351b251b0514051a6b09460325021505310)) = box21995_7_gram38_run0 := by decide +kernel

private def box21995_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram38_run0.bind (run row21995Orientation.signs 5 0x41baa1b881a771a4a164))).map Grid.toRows)
private def box21995_7_gram38_run32 : Option (Grid 12) := box21995_7_gram38_run32Rows.map Grid.ofRows
private theorem box21995_7_gram38_run32_eq : (box21995_7_gram38_run0.bind (run row21995Orientation.signs 5 0x41baa1b881a771a4a164)) = box21995_7_gram38_run32 := by decide +kernel

private theorem box21995_7_gram38_run : box21995_7_gram36_right.bind (run row21995Orientation.signs 37 0x41baa1b881a771a4a164a832a13271327451a6b0a3b061b0b460321074baa3b8a0877385a094a064825380537053a8b2b732a2b182b1a091b351b251b0514051a6b09460325021505310) = box21995_7_gram38_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x41baa1b881a771a4a164a832a13271327451a6b0a3b061b0b460321074baa3b8a0877385a094a064825380537053a8b2b732a2b182b1a091b351b251b0514051a6b09460325021505310 box21995_7_gram38_run0_eq (box21995_7_gram38_run32_eq)

def box21995_7_gram38 : Tree 12 := .close 37 0x41baa1b881a771a4a164a832a13271327451a6b0a3b061b0b460321074baa3b8a0877385a094a064825380537053a8b2b732a2b182b1a091b351b251b0514051a6b09460325021505310
private theorem box21995_7_gram38_checked : box21995_7_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram38_run (by decide +kernel)

def box21995_7_gram36 : Tree 12 := .split 123 0xa087a16454b1a091a6b0b460a8b7a087a164a091b7814051a6b0a8b7a087a16471537053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a0914051a6b0a8b77385a164b732753254b1a091b781a6b0b460a087a16471537053a0914051a6b0a8b7a0877385a1647053b732753254b1a091b781a6b0b460a8b7a0877385a16471537053b7327532a091b7814051a6b0a8b7a187a0877385a16471537053b7327532713254b1b781a6b091b061b0b690b460a8b7a0877385908371537053b7327532b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051 0 5 (179856510152127) box21995_7_gram37 box21995_7_gram38
private theorem box21995_7_gram36_checked : box21995_7_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram36_run box21995_7_gram36_left_eq box21995_7_gram36_right_eq box21995_7_gram37_checked box21995_7_gram38_checked

private def box21995_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram35_right.bind (run row21995Orientation.signs 23 0x7385753254b1b46073854051753254b1b460405154b1b4607385b6909083753298b3b31073858053753285b1b051))).map Grid.toRows)
private def box21995_7_gram39_run0 : Option (Grid 12) := box21995_7_gram39_run0Rows.map Grid.ofRows
private theorem box21995_7_gram39_run0_eq : (box21995_7_gram35_right.bind (run row21995Orientation.signs 23 0x7385753254b1b46073854051753254b1b460405154b1b4607385b6909083753298b3b31073858053753285b1b051)) = box21995_7_gram39_run0 := by decide +kernel

private theorem box21995_7_gram39_run : box21995_7_gram35_right.bind (run row21995Orientation.signs 23 0x7385753254b1b46073854051753254b1b460405154b1b4607385b6909083753298b3b31073858053753285b1b051) = box21995_7_gram39_run0 :=
  box21995_7_gram39_run0_eq

private def box21995_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram39_run0 0 0 0 5 (179856510152127) false).map Grid.toRows)
private def box21995_7_gram39_left : Option (Grid 12) := box21995_7_gram39_leftRows.map Grid.ofRows
private theorem box21995_7_gram39_left_eq : splitChild? row21995Orientation.signs box21995_7_gram39_run0 0 0 0 5 (179856510152127) false = box21995_7_gram39_left := by decide +kernel

private def box21995_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram39_run0 0 0 0 5 (179856510152127) true).map Grid.toRows)
private def box21995_7_gram39_right : Option (Grid 12) := box21995_7_gram39_rightRows.map Grid.ofRows
private theorem box21995_7_gram39_right_eq : splitChild? row21995Orientation.signs box21995_7_gram39_run0 0 0 0 5 (179856510152127) true = box21995_7_gram39_right := by decide +kernel

private def box21995_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram39_left.bind (run row21995Orientation.signs 32 0x4371745173514351754143b0b46074ba71ba7385a16461b2b7327532713285b154b1a6b0b690b460b3103210a0877385815380537053a8b2a0b2753282b1b251b0514051325021505310))).map Grid.toRows)
private def box21995_7_gram40_run0 : Option (Grid 12) := box21995_7_gram40_run0Rows.map Grid.ofRows
private theorem box21995_7_gram40_run0_eq : (box21995_7_gram39_left.bind (run row21995Orientation.signs 32 0x4371745173514351754143b0b46074ba71ba7385a16461b2b7327532713285b154b1a6b0b690b460b3103210a0877385815380537053a8b2a0b2753282b1b251b0514051325021505310)) = box21995_7_gram40_run0 := by decide +kernel

private def box21995_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram40_run0.bind (run row21995Orientation.signs 5 0x43717451735143517541))).map Grid.toRows)
private def box21995_7_gram40_run32 : Option (Grid 12) := box21995_7_gram40_run32Rows.map Grid.ofRows
private theorem box21995_7_gram40_run32_eq : (box21995_7_gram40_run0.bind (run row21995Orientation.signs 5 0x43717451735143517541)) = box21995_7_gram40_run32 := by decide +kernel

private theorem box21995_7_gram40_run : box21995_7_gram39_left.bind (run row21995Orientation.signs 37 0x4371745173514351754143b0b46074ba71ba7385a16461b2b7327532713285b154b1a6b0b690b460b3103210a0877385815380537053a8b2a0b2753282b1b251b0514051325021505310) = box21995_7_gram40_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x4371745173514351754143b0b46074ba71ba7385a16461b2b7327532713285b154b1a6b0b690b460b3103210a0877385815380537053a8b2a0b2753282b1b251b0514051325021505310 box21995_7_gram40_run0_eq (box21995_7_gram40_run32_eq)

def box21995_7_gram40 : Tree 12 := .close 37 0x4371745173514351754143b0b46074ba71ba7385a16461b2b7327532713285b154b1a6b0b690b460b3103210a0877385815380537053a8b2a0b2753282b1b251b0514051325021505310
private theorem box21995_7_gram40_checked : box21995_7_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram40_run (by decide +kernel)

private def box21995_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram39_right.bind (run row21995Orientation.signs 32 0x9174975497b3745343727532713295b1b7815471427174514351b741732191b0b490946074ba71ba97b87385a1649083b7327532713285b174b154b142b1b781a6b043b0b460b3103210a087738598b380b381537053a8b261b2a0b27532713282b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_7_gram41_run0 : Option (Grid 12) := box21995_7_gram41_run0Rows.map Grid.ofRows
private theorem box21995_7_gram41_run0_eq : (box21995_7_gram39_right.bind (run row21995Orientation.signs 32 0x9174975497b3745343727532713295b1b7815471427174514351b741732191b0b490946074ba71ba97b87385a1649083b7327532713285b174b154b142b1b781a6b043b0b460b3103210a087738598b380b381537053a8b261b2a0b27532713282b1b351b251b0514051325021505310)) = box21995_7_gram41_run0 := by decide +kernel

private def box21995_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram41_run0.bind (run row21995Orientation.signs 24 0x9174975497b3745343727532713295b1b7815471427174514351b741732191b0b490946074ba71ba97b87385a1649083))).map Grid.toRows)
private def box21995_7_gram41_run32 : Option (Grid 12) := box21995_7_gram41_run32Rows.map Grid.ofRows
private theorem box21995_7_gram41_run32_eq : (box21995_7_gram41_run0.bind (run row21995Orientation.signs 24 0x9174975497b3745343727532713295b1b7815471427174514351b741732191b0b490946074ba71ba97b87385a1649083)) = box21995_7_gram41_run32 := by decide +kernel

private theorem box21995_7_gram41_run : box21995_7_gram39_right.bind (run row21995Orientation.signs 56 0x9174975497b3745343727532713295b1b7815471427174514351b741732191b0b490946074ba71ba97b87385a1649083b7327532713285b174b154b142b1b781a6b043b0b460b3103210a087738598b380b381537053a8b261b2a0b27532713282b1b351b251b0514051325021505310) = box21995_7_gram41_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x9174975497b3745343727532713295b1b7815471427174514351b741732191b0b490946074ba71ba97b87385a1649083b7327532713285b174b154b142b1b781a6b043b0b460b3103210a087738598b380b381537053a8b261b2a0b27532713282b1b351b251b0514051325021505310 box21995_7_gram41_run0_eq (box21995_7_gram41_run32_eq)

def box21995_7_gram41 : Tree 12 := .close 56 0x9174975497b3745343727532713295b1b7815471427174514351b741732191b0b490946074ba71ba97b87385a1649083b7327532713285b174b154b142b1b781a6b043b0b460b3103210a087738598b380b381537053a8b261b2a0b27532713282b1b351b251b0514051325021505310
private theorem box21995_7_gram41_checked : box21995_7_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram41_run (by decide +kernel)

def box21995_7_gram39 : Tree 12 := .split 23 0x7385753254b1b46073854051753254b1b460405154b1b4607385b6909083753298b3b31073858053753285b1b051 0 5 (179856510152127) box21995_7_gram40 box21995_7_gram41
private theorem box21995_7_gram39_checked : box21995_7_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram39_run box21995_7_gram39_left_eq box21995_7_gram39_right_eq box21995_7_gram40_checked box21995_7_gram41_checked

def box21995_7_gram35 : Tree 12 := .split 9 0xb7207120321073857532b251b05121505310 1 11 (84945490789440) box21995_7_gram36 box21995_7_gram39
private theorem box21995_7_gram35_checked : box21995_7_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram35_run box21995_7_gram35_left_eq box21995_7_gram35_right_eq box21995_7_gram36_checked box21995_7_gram39_checked

def box21995_7_gram33 : Tree 12 := .split 1 0x7385 0 5 (174479138103757) box21995_7_gram34 box21995_7_gram35
private theorem box21995_7_gram33_checked : box21995_7_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram33_run box21995_7_gram33_left_eq box21995_7_gram33_right_eq box21995_7_gram34_checked box21995_7_gram35_checked

def box21995_7_gram27 : Tree 12 := .split 7 0xb690213032107032b05121505310 1 11 (79145591760653) box21995_7_gram28 box21995_7_gram33
theorem box21995_7_gram27_checked : box21995_7_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram27_run box21995_7_gram27_left_eq box21995_7_gram27_right_eq box21995_7_gram28_checked box21995_7_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
