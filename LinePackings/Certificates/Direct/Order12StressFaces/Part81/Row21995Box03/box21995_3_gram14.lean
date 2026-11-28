module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds

/-! # Gram checks for row 21995 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_3_gram14_run : box21995_3_gram13_left.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram13_left :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram13_left

private def box21995_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram13_left 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box21995_3_gram14_left : Option (Grid 12) := box21995_3_gram14_leftRows.map Grid.ofRows
private theorem box21995_3_gram14_left_eq : splitChild? row21995Orientation.signs box21995_3_gram13_left 0 0 0 5 (183703308021025) false = box21995_3_gram14_left := by decide +kernel

private def box21995_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram13_left 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box21995_3_gram14_right : Option (Grid 12) := box21995_3_gram14_rightRows.map Grid.ofRows
private theorem box21995_3_gram14_right_eq : splitChild? row21995Orientation.signs box21995_3_gram13_left 0 0 0 5 (183703308021025) true = box21995_3_gram14_right := by decide +kernel

private def box21995_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram14_left.bind (run row21995Orientation.signs 15 0x213086b97385718571537532b690b490b460321073857532b05121505310))).map Grid.toRows)
private def box21995_3_gram15_run0 : Option (Grid 12) := box21995_3_gram15_run0Rows.map Grid.ofRows
private theorem box21995_3_gram15_run0_eq : (box21995_3_gram14_left.bind (run row21995Orientation.signs 15 0x213086b97385718571537532b690b490b460321073857532b05121505310)) = box21995_3_gram15_run0 := by decide +kernel

private theorem box21995_3_gram15_run : box21995_3_gram14_left.bind (run row21995Orientation.signs 15 0x213086b97385718571537532b690b490b460321073857532b05121505310) = box21995_3_gram15_run0 :=
  box21995_3_gram15_run0_eq

private def box21995_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram15_run0 0 0 1 11 (75714940659642) false).map Grid.toRows)
private def box21995_3_gram15_left : Option (Grid 12) := box21995_3_gram15_leftRows.map Grid.ofRows
private theorem box21995_3_gram15_left_eq : splitChild? row21995Orientation.signs box21995_3_gram15_run0 0 0 1 11 (75714940659642) false = box21995_3_gram15_left := by decide +kernel

private def box21995_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram15_run0 0 0 1 11 (75714940659642) true).map Grid.toRows)
private def box21995_3_gram15_right : Option (Grid 12) := box21995_3_gram15_rightRows.map Grid.ofRows
private theorem box21995_3_gram15_right_eq : splitChild? row21995Orientation.signs box21995_3_gram15_run0 0 0 1 11 (75714940659642) true = box21995_3_gram15_right := by decide +kernel

private def box21995_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram15_left.bind (run row21995Orientation.signs 32 0x41baa1b8a1b4a854a5b154b15481b4518451b490946084baa587a1b454b15481b4514051b490946084ba548184514051b490946084baa8b784b654b1b781b46071537532713286b1405161b0b6907385753254b1b751b05121303210))).map Grid.toRows)
private def box21995_3_gram16_run0 : Option (Grid 12) := box21995_3_gram16_run0Rows.map Grid.ofRows
private theorem box21995_3_gram16_run0_eq : (box21995_3_gram15_left.bind (run row21995Orientation.signs 32 0x41baa1b8a1b4a854a5b154b15481b4518451b490946084baa587a1b454b15481b4514051b490946084ba548184514051b490946084baa8b784b654b1b781b46071537532713286b1405161b0b6907385753254b1b751b05121303210)) = box21995_3_gram16_run0 := by decide +kernel

private def box21995_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram16_run0.bind (run row21995Orientation.signs 14 0x41baa1b8a1b4a854a5b154b15481b4518451b490946084baa587a1b4))).map Grid.toRows)
private def box21995_3_gram16_run32 : Option (Grid 12) := box21995_3_gram16_run32Rows.map Grid.ofRows
private theorem box21995_3_gram16_run32_eq : (box21995_3_gram16_run0.bind (run row21995Orientation.signs 14 0x41baa1b8a1b4a854a5b154b15481b4518451b490946084baa587a1b4)) = box21995_3_gram16_run32 := by decide +kernel

private theorem box21995_3_gram16_run : box21995_3_gram15_left.bind (run row21995Orientation.signs 46 0x41baa1b8a1b4a854a5b154b15481b4518451b490946084baa587a1b454b15481b4514051b490946084ba548184514051b490946084baa8b784b654b1b781b46071537532713286b1405161b0b6907385753254b1b751b05121303210) = box21995_3_gram16_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x41baa1b8a1b4a854a5b154b15481b4518451b490946084baa587a1b454b15481b4514051b490946084ba548184514051b490946084baa8b784b654b1b781b46071537532713286b1405161b0b6907385753254b1b751b05121303210 box21995_3_gram16_run0_eq (box21995_3_gram16_run32_eq)

def box21995_3_gram16 : Tree 12 := .close 46 0x41baa1b8a1b4a854a5b154b15481b4518451b490946084baa587a1b454b15481b4514051b490946084ba548184514051b490946084baa8b784b654b1b781b46071537532713286b1405161b0b6907385753254b1b751b05121303210
private theorem box21995_3_gram16_checked : box21995_3_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram16_run (by decide +kernel)

private def box21995_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram15_right.bind (run row21995Orientation.signs 16 0x84b67385753254b1b460405186b154b161b0b690b490b460b310b05121303210))).map Grid.toRows)
private def box21995_3_gram17_run0 : Option (Grid 12) := box21995_3_gram17_run0Rows.map Grid.ofRows
private theorem box21995_3_gram17_run0_eq : (box21995_3_gram15_right.bind (run row21995Orientation.signs 16 0x84b67385753254b1b460405186b154b161b0b690b490b460b310b05121303210)) = box21995_3_gram17_run0 := by decide +kernel

private theorem box21995_3_gram17_run : box21995_3_gram15_right.bind (run row21995Orientation.signs 16 0x84b67385753254b1b460405186b154b161b0b690b490b460b310b05121303210) = box21995_3_gram17_run0 :=
  box21995_3_gram17_run0_eq

private def box21995_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram17_run0 0 0 0 5 (172922148648415) false).map Grid.toRows)
private def box21995_3_gram17_left : Option (Grid 12) := box21995_3_gram17_leftRows.map Grid.ofRows
private theorem box21995_3_gram17_left_eq : splitChild? row21995Orientation.signs box21995_3_gram17_run0 0 0 0 5 (172922148648415) false = box21995_3_gram17_left := by decide +kernel

private def box21995_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram17_run0 0 0 0 5 (172922148648415) true).map Grid.toRows)
private def box21995_3_gram17_right : Option (Grid 12) := box21995_3_gram17_rightRows.map Grid.ofRows
private theorem box21995_3_gram17_right_eq : splitChild? row21995Orientation.signs box21995_3_gram17_run0 0 0 0 5 (172922148648415) true = box21995_3_gram17_right := by decide +kernel

private def box21995_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram17_left.bind (run row21995Orientation.signs 32 0x73212130321071ba7385a194a16461b2b732753285b1b781b251a6b091b0946021303210a087738571858153715380537053a8b2a0b2753282b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_3_gram18_run0 : Option (Grid 12) := box21995_3_gram18_run0Rows.map Grid.ofRows
private theorem box21995_3_gram18_run0_eq : (box21995_3_gram17_left.bind (run row21995Orientation.signs 32 0x73212130321071ba7385a194a16461b2b732753285b1b781b251a6b091b0946021303210a087738571858153715380537053a8b2a0b2753282b1b351b251b0514051325021505310)) = box21995_3_gram18_run0 := by decide +kernel

private def box21995_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram18_run0.bind (run row21995Orientation.signs 4 0x73212130321071ba))).map Grid.toRows)
private def box21995_3_gram18_run32 : Option (Grid 12) := box21995_3_gram18_run32Rows.map Grid.ofRows
private theorem box21995_3_gram18_run32_eq : (box21995_3_gram18_run0.bind (run row21995Orientation.signs 4 0x73212130321071ba)) = box21995_3_gram18_run32 := by decide +kernel

private theorem box21995_3_gram18_run : box21995_3_gram17_left.bind (run row21995Orientation.signs 36 0x73212130321071ba7385a194a16461b2b732753285b1b781b251a6b091b0946021303210a087738571858153715380537053a8b2a0b2753282b1b351b251b0514051325021505310) = box21995_3_gram18_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x73212130321071ba7385a194a16461b2b732753285b1b781b251a6b091b0946021303210a087738571858153715380537053a8b2a0b2753282b1b351b251b0514051325021505310 box21995_3_gram18_run0_eq (box21995_3_gram18_run32_eq)

def box21995_3_gram18 : Tree 12 := .close 36 0x73212130321071ba7385a194a16461b2b732753285b1b781b251a6b091b0946021303210a087738571858153715380537053a8b2a0b2753282b1b351b251b0514051325021505310
private theorem box21995_3_gram18_checked : box21995_3_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram18_run (by decide +kernel)

private def box21995_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram17_right.bind (run row21995Orientation.signs 32 0xa04343a2a382a372a072a8b142b1a0b1a091a281a871a271827143514051a82143b0b46071baa194a164b7327132703254b154814051a6b0b460946084a7a287a087738574b1548184517451405184ba74baa8b7b7327532713254b1b78191b061b0b460321073858253715380537053a0b2b762b351b251b051405121505310))).map Grid.toRows)
private def box21995_3_gram19_run0 : Option (Grid 12) := box21995_3_gram19_run0Rows.map Grid.ofRows
private theorem box21995_3_gram19_run0_eq : (box21995_3_gram17_right.bind (run row21995Orientation.signs 32 0xa04343a2a382a372a072a8b142b1a0b1a091a281a871a271827143514051a82143b0b46071baa194a164b7327132703254b154814051a6b0b460946084a7a287a087738574b1548184517451405184ba74baa8b7b7327532713254b1b78191b061b0b460321073858253715380537053a0b2b762b351b251b051405121505310)) = box21995_3_gram19_run0 := by decide +kernel

private def box21995_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram19_run0.bind (run row21995Orientation.signs 32 0xa04343a2a382a372a072a8b142b1a0b1a091a281a871a271827143514051a82143b0b46071baa194a164b7327132703254b154814051a6b0b460946084a7a287))).map Grid.toRows)
private def box21995_3_gram19_run32 : Option (Grid 12) := box21995_3_gram19_run32Rows.map Grid.ofRows
private theorem box21995_3_gram19_run32_eq : (box21995_3_gram19_run0.bind (run row21995Orientation.signs 32 0xa04343a2a382a372a072a8b142b1a0b1a091a281a871a271827143514051a82143b0b46071baa194a164b7327132703254b154814051a6b0b460946084a7a287)) = box21995_3_gram19_run32 := by decide +kernel

private theorem box21995_3_gram19_run : box21995_3_gram17_right.bind (run row21995Orientation.signs 64 0xa04343a2a382a372a072a8b142b1a0b1a091a281a871a271827143514051a82143b0b46071baa194a164b7327132703254b154814051a6b0b460946084a7a287a087738574b1548184517451405184ba74baa8b7b7327532713254b1b78191b061b0b460321073858253715380537053a0b2b762b351b251b051405121505310) = box21995_3_gram19_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xa04343a2a382a372a072a8b142b1a0b1a091a281a871a271827143514051a82143b0b46071baa194a164b7327132703254b154814051a6b0b460946084a7a287a087738574b1548184517451405184ba74baa8b7b7327532713254b1b78191b061b0b460321073858253715380537053a0b2b762b351b251b051405121505310 box21995_3_gram19_run0_eq (box21995_3_gram19_run32_eq)

def box21995_3_gram19 : Tree 12 := .close 64 0xa04343a2a382a372a072a8b142b1a0b1a091a281a871a271827143514051a82143b0b46071baa194a164b7327132703254b154814051a6b0b460946084a7a287a087738574b1548184517451405184ba74baa8b7b7327532713254b1b78191b061b0b460321073858253715380537053a0b2b762b351b251b051405121505310
private theorem box21995_3_gram19_checked : box21995_3_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram19_run (by decide +kernel)

def box21995_3_gram17 : Tree 12 := .split 16 0x84b67385753254b1b460405186b154b161b0b690b490b460b310b05121303210 0 5 (172922148648415) box21995_3_gram18 box21995_3_gram19
private theorem box21995_3_gram17_checked : box21995_3_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram17_run box21995_3_gram17_left_eq box21995_3_gram17_right_eq box21995_3_gram18_checked box21995_3_gram19_checked

def box21995_3_gram15 : Tree 12 := .split 15 0x213086b97385718571537532b690b490b460321073857532b05121505310 1 11 (75714940659642) box21995_3_gram16 box21995_3_gram17
private theorem box21995_3_gram15_checked : box21995_3_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram15_run box21995_3_gram15_left_eq box21995_3_gram15_right_eq box21995_3_gram16_checked box21995_3_gram17_checked

private theorem box21995_3_gram20_run : box21995_3_gram14_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram14_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram14_right

private def box21995_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram14_right 0 0 1 11 (75714940659642) false).map Grid.toRows)
private def box21995_3_gram20_left : Option (Grid 12) := box21995_3_gram20_leftRows.map Grid.ofRows
private theorem box21995_3_gram20_left_eq : splitChild? row21995Orientation.signs box21995_3_gram14_right 0 0 1 11 (75714940659642) false = box21995_3_gram20_left := by decide +kernel

private def box21995_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram14_right 0 0 1 11 (75714940659642) true).map Grid.toRows)
private def box21995_3_gram20_right : Option (Grid 12) := box21995_3_gram20_rightRows.map Grid.ofRows
private theorem box21995_3_gram20_right_eq : splitChild? row21995Orientation.signs box21995_3_gram14_right 0 0 1 11 (75714940659642) true = box21995_3_gram20_right := by decide +kernel

private theorem box21995_3_gram21_run : box21995_3_gram20_left.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram20_left :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram20_left

private def box21995_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram20_left 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box21995_3_gram21_left : Option (Grid 12) := box21995_3_gram21_leftRows.map Grid.ofRows
private theorem box21995_3_gram21_left_eq : splitChild? row21995Orientation.signs box21995_3_gram20_left 0 0 0 5 (194484467393635) false = box21995_3_gram21_left := by decide +kernel

private def box21995_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram20_left 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box21995_3_gram21_right : Option (Grid 12) := box21995_3_gram21_rightRows.map Grid.ofRows
private theorem box21995_3_gram21_right_eq : splitChild? row21995Orientation.signs box21995_3_gram20_left 0 0 0 5 (194484467393635) true = box21995_3_gram21_right := by decide +kernel

private def box21995_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram21_left.bind (run row21995Orientation.signs 25 0x4051a8b7738571537532713254b1b781b46073857153753240517385753254b1b4607385b690b7203210b251b05121505310))).map Grid.toRows)
private def box21995_3_gram22_run0 : Option (Grid 12) := box21995_3_gram22_run0Rows.map Grid.ofRows
private theorem box21995_3_gram22_run0_eq : (box21995_3_gram21_left.bind (run row21995Orientation.signs 25 0x4051a8b7738571537532713254b1b781b46073857153753240517385753254b1b4607385b690b7203210b251b05121505310)) = box21995_3_gram22_run0 := by decide +kernel

private theorem box21995_3_gram22_run : box21995_3_gram21_left.bind (run row21995Orientation.signs 25 0x4051a8b7738571537532713254b1b781b46073857153753240517385753254b1b4607385b690b7203210b251b05121505310) = box21995_3_gram22_run0 :=
  box21995_3_gram22_run0_eq

private def box21995_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram22_run0 0 0 1 11 (69826273109342) false).map Grid.toRows)
private def box21995_3_gram22_left : Option (Grid 12) := box21995_3_gram22_leftRows.map Grid.ofRows
private theorem box21995_3_gram22_left_eq : splitChild? row21995Orientation.signs box21995_3_gram22_run0 0 0 1 11 (69826273109342) false = box21995_3_gram22_left := by decide +kernel

private def box21995_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram22_run0 0 0 1 11 (69826273109342) true).map Grid.toRows)
private def box21995_3_gram22_right : Option (Grid 12) := box21995_3_gram22_rightRows.map Grid.ofRows
private theorem box21995_3_gram22_right_eq : splitChild? row21995Orientation.signs box21995_3_gram22_run0 0 0 1 11 (69826273109342) true = box21995_3_gram22_right := by decide +kernel

private def box21995_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram22_left.bind (run row21995Orientation.signs 15 0xb0a4b06440b1b4a1a051a541b690b460a1b8a8b7a1b454b1b781b051b460))).map Grid.toRows)
private def box21995_3_gram23_run0 : Option (Grid 12) := box21995_3_gram23_run0Rows.map Grid.ofRows
private theorem box21995_3_gram23_run0_eq : (box21995_3_gram22_left.bind (run row21995Orientation.signs 15 0xb0a4b06440b1b4a1a051a541b690b460a1b8a8b7a1b454b1b781b051b460)) = box21995_3_gram23_run0 := by decide +kernel

private theorem box21995_3_gram23_run : box21995_3_gram22_left.bind (run row21995Orientation.signs 15 0xb0a4b06440b1b4a1a051a541b690b460a1b8a8b7a1b454b1b781b051b460) = box21995_3_gram23_run0 :=
  box21995_3_gram23_run0_eq

def box21995_3_gram23 : Tree 12 := .close 15 0xb0a4b06440b1b4a1a051a541b690b460a1b8a8b7a1b454b1b781b051b460
private theorem box21995_3_gram23_checked : box21995_3_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram23_run (by decide +kernel)

private def box21995_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram22_right.bind (run row21995Orientation.signs 27 0xb06440b1b4a1b460a1b8a8b7a164a132a2b1b781a6b061b0b690a3b8a8b7a087a1b4715380537053a3b2a0b285b1b781b351b251b051))).map Grid.toRows)
private def box21995_3_gram24_run0 : Option (Grid 12) := box21995_3_gram24_run0Rows.map Grid.ofRows
private theorem box21995_3_gram24_run0_eq : (box21995_3_gram22_right.bind (run row21995Orientation.signs 27 0xb06440b1b4a1b460a1b8a8b7a164a132a2b1b781a6b061b0b690a3b8a8b7a087a1b4715380537053a3b2a0b285b1b781b351b251b051)) = box21995_3_gram24_run0 := by decide +kernel

private theorem box21995_3_gram24_run : box21995_3_gram22_right.bind (run row21995Orientation.signs 27 0xb06440b1b4a1b460a1b8a8b7a164a132a2b1b781a6b061b0b690a3b8a8b7a087a1b4715380537053a3b2a0b285b1b781b351b251b051) = box21995_3_gram24_run0 :=
  box21995_3_gram24_run0_eq

def box21995_3_gram24 : Tree 12 := .close 27 0xb06440b1b4a1b460a1b8a8b7a164a132a2b1b781a6b061b0b690a3b8a8b7a087a1b4715380537053a3b2a0b285b1b781b351b251b051
private theorem box21995_3_gram24_checked : box21995_3_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram24_run (by decide +kernel)

def box21995_3_gram22 : Tree 12 := .split 25 0x4051a8b7738571537532713254b1b781b46073857153753240517385753254b1b4607385b690b7203210b251b05121505310 1 11 (69826273109342) box21995_3_gram23 box21995_3_gram24
private theorem box21995_3_gram22_checked : box21995_3_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram22_run box21995_3_gram22_left_eq box21995_3_gram22_right_eq box21995_3_gram23_checked box21995_3_gram24_checked

private def box21995_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram21_right.bind (run row21995Orientation.signs 7 0x82532153b690b051325021505310))).map Grid.toRows)
private def box21995_3_gram25_run0 : Option (Grid 12) := box21995_3_gram25_run0Rows.map Grid.ofRows
private theorem box21995_3_gram25_run0_eq : (box21995_3_gram21_right.bind (run row21995Orientation.signs 7 0x82532153b690b051325021505310)) = box21995_3_gram25_run0 := by decide +kernel

private theorem box21995_3_gram25_run : box21995_3_gram21_right.bind (run row21995Orientation.signs 7 0x82532153b690b051325021505310) = box21995_3_gram25_run0 :=
  box21995_3_gram25_run0_eq

private def box21995_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram25_run0 0 0 1 11 (69826273109342) false).map Grid.toRows)
private def box21995_3_gram25_left : Option (Grid 12) := box21995_3_gram25_leftRows.map Grid.ofRows
private theorem box21995_3_gram25_left_eq : splitChild? row21995Orientation.signs box21995_3_gram25_run0 0 0 1 11 (69826273109342) false = box21995_3_gram25_left := by decide +kernel

private def box21995_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram25_run0 0 0 1 11 (69826273109342) true).map Grid.toRows)
private def box21995_3_gram25_right : Option (Grid 12) := box21995_3_gram25_rightRows.map Grid.ofRows
private theorem box21995_3_gram25_right_eq : splitChild? row21995Orientation.signs box21995_3_gram25_run0 0 0 1 11 (69826273109342) true = box21995_3_gram25_right := by decide +kernel

private def box21995_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram25_left.bind (run row21995Orientation.signs 5 0xb1a4b460a1b8a8b2b251))).map Grid.toRows)
private def box21995_3_gram26_run0 : Option (Grid 12) := box21995_3_gram26_run0Rows.map Grid.ofRows
private theorem box21995_3_gram26_run0_eq : (box21995_3_gram25_left.bind (run row21995Orientation.signs 5 0xb1a4b460a1b8a8b2b251)) = box21995_3_gram26_run0 := by decide +kernel

private theorem box21995_3_gram26_run : box21995_3_gram25_left.bind (run row21995Orientation.signs 5 0xb1a4b460a1b8a8b2b251) = box21995_3_gram26_run0 :=
  box21995_3_gram26_run0_eq

def box21995_3_gram26 : Tree 12 := .close 5 0xb1a4b460a1b8a8b2b251
private theorem box21995_3_gram26_checked : box21995_3_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram26_run (by decide +kernel)

private def box21995_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram25_right.bind (run row21995Orientation.signs 10 0xb1a4a1b8a132a2b1b460a3b8a8b2a3b2b351b251))).map Grid.toRows)
private def box21995_3_gram27_run0 : Option (Grid 12) := box21995_3_gram27_run0Rows.map Grid.ofRows
private theorem box21995_3_gram27_run0_eq : (box21995_3_gram25_right.bind (run row21995Orientation.signs 10 0xb1a4a1b8a132a2b1b460a3b8a8b2a3b2b351b251)) = box21995_3_gram27_run0 := by decide +kernel

private theorem box21995_3_gram27_run : box21995_3_gram25_right.bind (run row21995Orientation.signs 10 0xb1a4a1b8a132a2b1b460a3b8a8b2a3b2b351b251) = box21995_3_gram27_run0 :=
  box21995_3_gram27_run0_eq

def box21995_3_gram27 : Tree 12 := .close 10 0xb1a4a1b8a132a2b1b460a3b8a8b2a3b2b351b251
private theorem box21995_3_gram27_checked : box21995_3_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram27_run (by decide +kernel)

def box21995_3_gram25 : Tree 12 := .split 7 0x82532153b690b051325021505310 1 11 (69826273109342) box21995_3_gram26 box21995_3_gram27
private theorem box21995_3_gram25_checked : box21995_3_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram25_run box21995_3_gram25_left_eq box21995_3_gram25_right_eq box21995_3_gram26_checked box21995_3_gram27_checked

def box21995_3_gram21 : Tree 12 := .split 0 0x0 0 5 (194484467393635) box21995_3_gram22 box21995_3_gram25
private theorem box21995_3_gram21_checked : box21995_3_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram21_run box21995_3_gram21_left_eq box21995_3_gram21_right_eq box21995_3_gram22_checked box21995_3_gram25_checked

private theorem box21995_3_gram28_run : box21995_3_gram20_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram20_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram20_right

private def box21995_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram20_right 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box21995_3_gram28_left : Option (Grid 12) := box21995_3_gram28_leftRows.map Grid.ofRows
private theorem box21995_3_gram28_left_eq : splitChild? row21995Orientation.signs box21995_3_gram20_right 0 0 0 5 (194484467393635) false = box21995_3_gram28_left := by decide +kernel

private def box21995_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram20_right 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box21995_3_gram28_right : Option (Grid 12) := box21995_3_gram28_rightRows.map Grid.ofRows
private theorem box21995_3_gram28_right_eq : splitChild? row21995Orientation.signs box21995_3_gram20_right 0 0 0 5 (194484467393635) true = box21995_3_gram28_right := by decide +kernel

private def box21995_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram28_left.bind (run row21995Orientation.signs 31 0x745174919783715397627652753271327385753254b1b46086b992b67385753265b191b061b0b690b7203210738598b37532b351b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram29_run0 : Option (Grid 12) := box21995_3_gram29_run0Rows.map Grid.ofRows
private theorem box21995_3_gram29_run0_eq : (box21995_3_gram28_left.bind (run row21995Orientation.signs 31 0x745174919783715397627652753271327385753254b1b46086b992b67385753265b191b061b0b690b7203210738598b37532b351b251b051325021505310)) = box21995_3_gram29_run0 := by decide +kernel

private theorem box21995_3_gram29_run : box21995_3_gram28_left.bind (run row21995Orientation.signs 31 0x745174919783715397627652753271327385753254b1b46086b992b67385753265b191b061b0b690b7203210738598b37532b351b251b051325021505310) = box21995_3_gram29_run0 :=
  box21995_3_gram29_run0_eq

private def box21995_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram29_run0 0 0 1 11 (81603608209942) false).map Grid.toRows)
private def box21995_3_gram29_left : Option (Grid 12) := box21995_3_gram29_leftRows.map Grid.ofRows
private theorem box21995_3_gram29_left_eq : splitChild? row21995Orientation.signs box21995_3_gram29_run0 0 0 1 11 (81603608209942) false = box21995_3_gram29_left := by decide +kernel

private def box21995_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram29_run0 0 0 1 11 (81603608209942) true).map Grid.toRows)
private def box21995_3_gram29_right : Option (Grid 12) := box21995_3_gram29_rightRows.map Grid.ofRows
private theorem box21995_3_gram29_right_eq : splitChild? row21995Orientation.signs box21995_3_gram29_run0 0 0 1 11 (81603608209942) true = box21995_3_gram29_right := by decide +kernel

private def box21995_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram29_left.bind (run row21995Orientation.signs 32 0x41baa1b8a18771a4a194a164a13274b1a3b1a2b1a891a6b091b0b690b460946074baa3b8a8b7a164a0b39083b7814051a6b0b460a3b898b3a0b37153713254b161b0b690b460b310a3b8a8b773858053a0b285b1b781b351b251b051))).map Grid.toRows)
private def box21995_3_gram30_run0 : Option (Grid 12) := box21995_3_gram30_run0Rows.map Grid.ofRows
private theorem box21995_3_gram30_run0_eq : (box21995_3_gram29_left.bind (run row21995Orientation.signs 32 0x41baa1b8a18771a4a194a164a13274b1a3b1a2b1a891a6b091b0b690b460946074baa3b8a8b7a164a0b39083b7814051a6b0b460a3b898b3a0b37153713254b161b0b690b460b310a3b8a8b773858053a0b285b1b781b351b251b051)) = box21995_3_gram30_run0 := by decide +kernel

private def box21995_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram30_run0.bind (run row21995Orientation.signs 14 0x41baa1b8a18771a4a194a164a13274b1a3b1a2b1a891a6b091b0b690))).map Grid.toRows)
private def box21995_3_gram30_run32 : Option (Grid 12) := box21995_3_gram30_run32Rows.map Grid.ofRows
private theorem box21995_3_gram30_run32_eq : (box21995_3_gram30_run0.bind (run row21995Orientation.signs 14 0x41baa1b8a18771a4a194a164a13274b1a3b1a2b1a891a6b091b0b690)) = box21995_3_gram30_run32 := by decide +kernel

private theorem box21995_3_gram30_run : box21995_3_gram29_left.bind (run row21995Orientation.signs 46 0x41baa1b8a18771a4a194a164a13274b1a3b1a2b1a891a6b091b0b690b460946074baa3b8a8b7a164a0b39083b7814051a6b0b460a3b898b3a0b37153713254b161b0b690b460b310a3b8a8b773858053a0b285b1b781b351b251b051) = box21995_3_gram30_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x41baa1b8a18771a4a194a164a13274b1a3b1a2b1a891a6b091b0b690b460946074baa3b8a8b7a164a0b39083b7814051a6b0b460a3b898b3a0b37153713254b161b0b690b460b310a3b8a8b773858053a0b285b1b781b351b251b051 box21995_3_gram30_run0_eq (box21995_3_gram30_run32_eq)

def box21995_3_gram30 : Tree 12 := .close 46 0x41baa1b8a18771a4a194a164a13274b1a3b1a2b1a891a6b091b0b690b460946074baa3b8a8b7a164a0b39083b7814051a6b0b460a3b898b3a0b37153713254b161b0b690b460b310a3b8a8b773858053a0b285b1b781b351b251b051
private theorem box21995_3_gram30_checked : box21995_3_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram30_run (by decide +kernel)

private def box21995_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram29_right.bind (run row21995Orientation.signs 32 0xa1b881a7a187a194a1647164a854a5b37453437275327132a5b154b1548142818451a6b0b460946074baa3b884a7a0877685738586b1a891b7814351405191b061b0b69074baa1b4908386727532713274b154b142b1b781b460738598b37153705375327132405143b0b690b31084b6738582538053a0b286b185b165b154b1b051))).map Grid.toRows)
private def box21995_3_gram31_run0 : Option (Grid 12) := box21995_3_gram31_run0Rows.map Grid.ofRows
private theorem box21995_3_gram31_run0_eq : (box21995_3_gram29_right.bind (run row21995Orientation.signs 32 0xa1b881a7a187a194a1647164a854a5b37453437275327132a5b154b1548142818451a6b0b460946074baa3b884a7a0877685738586b1a891b7814351405191b061b0b69074baa1b4908386727532713274b154b142b1b781b460738598b37153705375327132405143b0b690b31084b6738582538053a0b286b185b165b154b1b051)) = box21995_3_gram31_run0 := by decide +kernel

private def box21995_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram31_run0.bind (run row21995Orientation.signs 32 0xa1b881a7a187a194a1647164a854a5b37453437275327132a5b154b1548142818451a6b0b460946074baa3b884a7a0877685738586b1a891b7814351405191b061b0))).map Grid.toRows)
private def box21995_3_gram31_run32 : Option (Grid 12) := box21995_3_gram31_run32Rows.map Grid.ofRows
private theorem box21995_3_gram31_run32_eq : (box21995_3_gram31_run0.bind (run row21995Orientation.signs 32 0xa1b881a7a187a194a1647164a854a5b37453437275327132a5b154b1548142818451a6b0b460946074baa3b884a7a0877685738586b1a891b7814351405191b061b0)) = box21995_3_gram31_run32 := by decide +kernel

private def box21995_3_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram31_run32.bind (run row21995Orientation.signs 1 0xa1b8))).map Grid.toRows)
private def box21995_3_gram31_run64 : Option (Grid 12) := box21995_3_gram31_run64Rows.map Grid.ofRows
private theorem box21995_3_gram31_run64_eq : (box21995_3_gram31_run32.bind (run row21995Orientation.signs 1 0xa1b8)) = box21995_3_gram31_run64 := by decide +kernel

private theorem box21995_3_gram31_run : box21995_3_gram29_right.bind (run row21995Orientation.signs 65 0xa1b881a7a187a194a1647164a854a5b37453437275327132a5b154b1548142818451a6b0b460946074baa3b884a7a0877685738586b1a891b7814351405191b061b0b69074baa1b4908386727532713274b154b142b1b781b460738598b37153705375327132405143b0b690b31084b6738582538053a0b286b185b165b154b1b051) = box21995_3_gram31_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0xa1b881a7a187a194a1647164a854a5b37453437275327132a5b154b1548142818451a6b0b460946074baa3b884a7a0877685738586b1a891b7814351405191b061b0b69074baa1b4908386727532713274b154b142b1b781b460738598b37153705375327132405143b0b690b31084b6738582538053a0b286b185b165b154b1b051 box21995_3_gram31_run0_eq (run_from_eq row21995Orientation.signs 32 1 0xa1b881a7a187a194a1647164a854a5b37453437275327132a5b154b1548142818451a6b0b460946074baa3b884a7a0877685738586b1a891b7814351405191b061b0 box21995_3_gram31_run32_eq (box21995_3_gram31_run64_eq))

def box21995_3_gram31 : Tree 12 := .close 65 0xa1b881a7a187a194a1647164a854a5b37453437275327132a5b154b1548142818451a6b0b460946074baa3b884a7a0877685738586b1a891b7814351405191b061b0b69074baa1b4908386727532713274b154b142b1b781b460738598b37153705375327132405143b0b690b31084b6738582538053a0b286b185b165b154b1b051
private theorem box21995_3_gram31_checked : box21995_3_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram31_run (by decide +kernel)

def box21995_3_gram29 : Tree 12 := .split 31 0x745174919783715397627652753271327385753254b1b46086b992b67385753265b191b061b0b690b7203210738598b37532b351b251b051325021505310 1 11 (81603608209942) box21995_3_gram30 box21995_3_gram31
private theorem box21995_3_gram29_checked : box21995_3_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram29_run box21995_3_gram29_left_eq box21995_3_gram29_right_eq box21995_3_gram30_checked box21995_3_gram31_checked

private def box21995_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram28_right.bind (run row21995Orientation.signs 6 0xb720b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram32_run0 : Option (Grid 12) := box21995_3_gram32_run0Rows.map Grid.ofRows
private theorem box21995_3_gram32_run0_eq : (box21995_3_gram28_right.bind (run row21995Orientation.signs 6 0xb720b251b051325021505310)) = box21995_3_gram32_run0 := by decide +kernel

private theorem box21995_3_gram32_run : box21995_3_gram28_right.bind (run row21995Orientation.signs 6 0xb720b251b051325021505310) = box21995_3_gram32_run0 :=
  box21995_3_gram32_run0_eq

private def box21995_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram32_run0 0 0 1 11 (81603608209942) false).map Grid.toRows)
private def box21995_3_gram32_left : Option (Grid 12) := box21995_3_gram32_leftRows.map Grid.ofRows
private theorem box21995_3_gram32_left_eq : splitChild? row21995Orientation.signs box21995_3_gram32_run0 0 0 1 11 (81603608209942) false = box21995_3_gram32_left := by decide +kernel

private def box21995_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram32_run0 0 0 1 11 (81603608209942) true).map Grid.toRows)
private def box21995_3_gram32_right : Option (Grid 12) := box21995_3_gram32_rightRows.map Grid.ofRows
private theorem box21995_3_gram32_right_eq : splitChild? row21995Orientation.signs box21995_3_gram32_run0 0 0 1 11 (81603608209942) true = box21995_3_gram32_right := by decide +kernel

private def box21995_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram32_left.bind (run row21995Orientation.signs 29 0xa271a23171baa3b8a194a164a2b1b781a6b091b061b0b6909460a0b390837153a8b27132a3b8738598b382538053a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_3_gram33_run0 : Option (Grid 12) := box21995_3_gram33_run0Rows.map Grid.ofRows
private theorem box21995_3_gram33_run0_eq : (box21995_3_gram32_left.bind (run row21995Orientation.signs 29 0xa271a23171baa3b8a194a164a2b1b781a6b091b061b0b6909460a0b390837153a8b27132a3b8738598b382538053a8b2a0b285b1b351b251b051)) = box21995_3_gram33_run0 := by decide +kernel

private theorem box21995_3_gram33_run : box21995_3_gram32_left.bind (run row21995Orientation.signs 29 0xa271a23171baa3b8a194a164a2b1b781a6b091b061b0b6909460a0b390837153a8b27132a3b8738598b382538053a8b2a0b285b1b351b251b051) = box21995_3_gram33_run0 :=
  box21995_3_gram33_run0_eq

def box21995_3_gram33 : Tree 12 := .close 29 0xa271a23171baa3b8a194a164a2b1b781a6b091b061b0b6909460a0b390837153a8b27132a3b8738598b382538053a8b2a0b285b1b351b251b051
private theorem box21995_3_gram33_checked : box21995_3_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram33_run (by decide +kernel)

private def box21995_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram32_right.bind (run row21995Orientation.signs 30 0xa271a23171baa3b5a194a164a2b1b78191b061b0b690a6909460a3b8a0b390837153a8b27132a3b8738598b382538053a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_3_gram34_run0 : Option (Grid 12) := box21995_3_gram34_run0Rows.map Grid.ofRows
private theorem box21995_3_gram34_run0_eq : (box21995_3_gram32_right.bind (run row21995Orientation.signs 30 0xa271a23171baa3b5a194a164a2b1b78191b061b0b690a6909460a3b8a0b390837153a8b27132a3b8738598b382538053a8b2a0b285b1b351b251b051)) = box21995_3_gram34_run0 := by decide +kernel

private theorem box21995_3_gram34_run : box21995_3_gram32_right.bind (run row21995Orientation.signs 30 0xa271a23171baa3b5a194a164a2b1b78191b061b0b690a6909460a3b8a0b390837153a8b27132a3b8738598b382538053a8b2a0b285b1b351b251b051) = box21995_3_gram34_run0 :=
  box21995_3_gram34_run0_eq

def box21995_3_gram34 : Tree 12 := .close 30 0xa271a23171baa3b5a194a164a2b1b78191b061b0b690a6909460a3b8a0b390837153a8b27132a3b8738598b382538053a8b2a0b285b1b351b251b051
private theorem box21995_3_gram34_checked : box21995_3_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram34_run (by decide +kernel)

def box21995_3_gram32 : Tree 12 := .split 6 0xb720b251b051325021505310 1 11 (81603608209942) box21995_3_gram33 box21995_3_gram34
private theorem box21995_3_gram32_checked : box21995_3_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram32_run box21995_3_gram32_left_eq box21995_3_gram32_right_eq box21995_3_gram33_checked box21995_3_gram34_checked

def box21995_3_gram28 : Tree 12 := .split 0 0x0 0 5 (194484467393635) box21995_3_gram29 box21995_3_gram32
private theorem box21995_3_gram28_checked : box21995_3_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram28_run box21995_3_gram28_left_eq box21995_3_gram28_right_eq box21995_3_gram29_checked box21995_3_gram32_checked

def box21995_3_gram20 : Tree 12 := .split 0 0x0 1 11 (75714940659642) box21995_3_gram21 box21995_3_gram28
private theorem box21995_3_gram20_checked : box21995_3_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram20_run box21995_3_gram20_left_eq box21995_3_gram20_right_eq box21995_3_gram21_checked box21995_3_gram28_checked

def box21995_3_gram14 : Tree 12 := .split 0 0x0 0 5 (183703308021025) box21995_3_gram15 box21995_3_gram20
theorem box21995_3_gram14_checked : box21995_3_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram14_run box21995_3_gram14_left_eq box21995_3_gram14_right_eq box21995_3_gram15_checked box21995_3_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
