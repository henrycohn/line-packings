module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram20_left.bind (run row21995Orientation.signs 8 0xb6902130321070537032b05121505310))).map Grid.toRows)
private def box21995_6_gram21_run0 : Option (Grid 12) := box21995_6_gram21_run0Rows.map Grid.ofRows
private theorem box21995_6_gram21_run0_eq : (box21995_6_gram20_left.bind (run row21995Orientation.signs 8 0xb6902130321070537032b05121505310)) = box21995_6_gram21_run0 := by decide +kernel

private theorem box21995_6_gram21_run : box21995_6_gram20_left.bind (run row21995Orientation.signs 8 0xb6902130321070537032b05121505310) = box21995_6_gram21_run0 :=
  box21995_6_gram21_run0_eq

private def box21995_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram21_run0 0 0 1 11 (78285928836310) false).map Grid.toRows)
private def box21995_6_gram21_left : Option (Grid 12) := box21995_6_gram21_leftRows.map Grid.ofRows
private theorem box21995_6_gram21_left_eq : splitChild? row21995Orientation.signs box21995_6_gram21_run0 0 0 1 11 (78285928836310) false = box21995_6_gram21_left := by decide +kernel

private def box21995_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram21_run0 0 0 1 11 (78285928836310) true).map Grid.toRows)
private def box21995_6_gram21_right : Option (Grid 12) := box21995_6_gram21_rightRows.map Grid.ofRows
private theorem box21995_6_gram21_right_eq : splitChild? row21995Orientation.signs box21995_6_gram21_run0 0 0 1 11 (78285928836310) true = box21995_6_gram21_right := by decide +kernel

private def box21995_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram21_left.bind (run row21995Orientation.signs 16 0xa8b773857532b781715354b1b690b490b4607385b762b251b051213071203210))).map Grid.toRows)
private def box21995_6_gram22_run0 : Option (Grid 12) := box21995_6_gram22_run0Rows.map Grid.ofRows
private theorem box21995_6_gram22_run0_eq : (box21995_6_gram21_left.bind (run row21995Orientation.signs 16 0xa8b773857532b781715354b1b690b490b4607385b762b251b051213071203210)) = box21995_6_gram22_run0 := by decide +kernel

private theorem box21995_6_gram22_run : box21995_6_gram21_left.bind (run row21995Orientation.signs 16 0xa8b773857532b781715354b1b690b490b4607385b762b251b051213071203210) = box21995_6_gram22_run0 :=
  box21995_6_gram22_run0_eq

private def box21995_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram22_run0 0 0 0 5 (174093501401592) false).map Grid.toRows)
private def box21995_6_gram22_left : Option (Grid 12) := box21995_6_gram22_leftRows.map Grid.ofRows
private theorem box21995_6_gram22_left_eq : splitChild? row21995Orientation.signs box21995_6_gram22_run0 0 0 0 5 (174093501401592) false = box21995_6_gram22_left := by decide +kernel

private def box21995_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram22_run0 0 0 0 5 (174093501401592) true).map Grid.toRows)
private def box21995_6_gram22_right : Option (Grid 12) := box21995_6_gram22_rightRows.map Grid.ofRows
private theorem box21995_6_gram22_right_eq : splitChild? row21995Orientation.signs box21995_6_gram22_run0 0 0 0 5 (174093501401592) true = box21995_6_gram22_right := by decide +kernel

private def box21995_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram22_left.bind (run row21995Orientation.signs 32 0xb06440b1b481b051b490946084bab1a4a8b184b1b4a184514051b4608410a1b8a8b7a16454b1b7814051a6b061b0b690b490b4609460a0878153715380537053a0b2753254b1b251b0514051b460325021505310))).map Grid.toRows)
private def box21995_6_gram23_run0 : Option (Grid 12) := box21995_6_gram23_run0Rows.map Grid.ofRows
private theorem box21995_6_gram23_run0_eq : (box21995_6_gram22_left.bind (run row21995Orientation.signs 32 0xb06440b1b481b051b490946084bab1a4a8b184b1b4a184514051b4608410a1b8a8b7a16454b1b7814051a6b061b0b690b490b4609460a0878153715380537053a0b2753254b1b251b0514051b460325021505310)) = box21995_6_gram23_run0 := by decide +kernel

private def box21995_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram23_run0.bind (run row21995Orientation.signs 10 0xb06440b1b481b051b490946084bab1a4a8b184b1))).map Grid.toRows)
private def box21995_6_gram23_run32 : Option (Grid 12) := box21995_6_gram23_run32Rows.map Grid.ofRows
private theorem box21995_6_gram23_run32_eq : (box21995_6_gram23_run0.bind (run row21995Orientation.signs 10 0xb06440b1b481b051b490946084bab1a4a8b184b1)) = box21995_6_gram23_run32 := by decide +kernel

private theorem box21995_6_gram23_run : box21995_6_gram22_left.bind (run row21995Orientation.signs 42 0xb06440b1b481b051b490946084bab1a4a8b184b1b4a184514051b4608410a1b8a8b7a16454b1b7814051a6b061b0b690b490b4609460a0878153715380537053a0b2753254b1b251b0514051b460325021505310) = box21995_6_gram23_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xb06440b1b481b051b490946084bab1a4a8b184b1b4a184514051b4608410a1b8a8b7a16454b1b7814051a6b061b0b690b490b4609460a0878153715380537053a0b2753254b1b251b0514051b460325021505310 box21995_6_gram23_run0_eq (box21995_6_gram23_run32_eq)

def box21995_6_gram23 : Tree 12 := .close 42 0xb06440b1b481b051b490946084bab1a4a8b184b1b4a184514051b4608410a1b8a8b7a16454b1b7814051a6b061b0b690b490b4609460a0878153715380537053a0b2753254b1b251b0514051b460325021505310
private theorem box21995_6_gram23_checked : box21995_6_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram23_run (by decide +kernel)

private def box21995_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram22_right.bind (run row21995Orientation.signs 32 0xb06440b1b481845184ba81baa1b8a1b4a8b154b1b4a1b460a1644051a6b0a0b1a1b8a8b7a18754b1b781a8b77153b78161b0b460712073857153a0b2b251b05121505310))).map Grid.toRows)
private def box21995_6_gram24_run0 : Option (Grid 12) := box21995_6_gram24_run0Rows.map Grid.ofRows
private theorem box21995_6_gram24_run0_eq : (box21995_6_gram22_right.bind (run row21995Orientation.signs 32 0xb06440b1b481845184ba81baa1b8a1b4a8b154b1b4a1b460a1644051a6b0a0b1a1b8a8b7a18754b1b781a8b77153b78161b0b460712073857153a0b2b251b05121505310)) = box21995_6_gram24_run0 := by decide +kernel

private def box21995_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram24_run0.bind (run row21995Orientation.signs 2 0xb06440b1))).map Grid.toRows)
private def box21995_6_gram24_run32 : Option (Grid 12) := box21995_6_gram24_run32Rows.map Grid.ofRows
private theorem box21995_6_gram24_run32_eq : (box21995_6_gram24_run0.bind (run row21995Orientation.signs 2 0xb06440b1)) = box21995_6_gram24_run32 := by decide +kernel

private theorem box21995_6_gram24_run : box21995_6_gram22_right.bind (run row21995Orientation.signs 34 0xb06440b1b481845184ba81baa1b8a1b4a8b154b1b4a1b460a1644051a6b0a0b1a1b8a8b7a18754b1b781a8b77153b78161b0b460712073857153a0b2b251b05121505310) = box21995_6_gram24_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xb06440b1b481845184ba81baa1b8a1b4a8b154b1b4a1b460a1644051a6b0a0b1a1b8a8b7a18754b1b781a8b77153b78161b0b460712073857153a0b2b251b05121505310 box21995_6_gram24_run0_eq (box21995_6_gram24_run32_eq)

def box21995_6_gram24 : Tree 12 := .close 34 0xb06440b1b481845184ba81baa1b8a1b4a8b154b1b4a1b460a1644051a6b0a0b1a1b8a8b7a18754b1b781a8b77153b78161b0b460712073857153a0b2b251b05121505310
private theorem box21995_6_gram24_checked : box21995_6_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram24_run (by decide +kernel)

def box21995_6_gram22 : Tree 12 := .split 16 0xa8b773857532b781715354b1b690b490b4607385b762b251b051213071203210 0 5 (174093501401592) box21995_6_gram23 box21995_6_gram24
private theorem box21995_6_gram22_checked : box21995_6_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram22_run box21995_6_gram22_left_eq box21995_6_gram22_right_eq box21995_6_gram23_checked box21995_6_gram24_checked

private def box21995_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram21_right.bind (run row21995Orientation.signs 16 0x7385753273857532738575327385753273857532b6907385b0512130b3103210))).map Grid.toRows)
private def box21995_6_gram25_run0 : Option (Grid 12) := box21995_6_gram25_run0Rows.map Grid.ofRows
private theorem box21995_6_gram25_run0_eq : (box21995_6_gram21_right.bind (run row21995Orientation.signs 16 0x7385753273857532738575327385753273857532b6907385b0512130b3103210)) = box21995_6_gram25_run0 := by decide +kernel

private theorem box21995_6_gram25_run : box21995_6_gram21_right.bind (run row21995Orientation.signs 16 0x7385753273857532738575327385753273857532b6907385b0512130b3103210) = box21995_6_gram25_run0 :=
  box21995_6_gram25_run0_eq

private def box21995_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram25_run0 0 0 0 5 (174093501401592) false).map Grid.toRows)
private def box21995_6_gram25_left : Option (Grid 12) := box21995_6_gram25_leftRows.map Grid.ofRows
private theorem box21995_6_gram25_left_eq : splitChild? row21995Orientation.signs box21995_6_gram25_run0 0 0 0 5 (174093501401592) false = box21995_6_gram25_left := by decide +kernel

private def box21995_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram25_run0 0 0 0 5 (174093501401592) true).map Grid.toRows)
private def box21995_6_gram25_right : Option (Grid 12) := box21995_6_gram25_rightRows.map Grid.ofRows
private theorem box21995_6_gram25_right_eq : splitChild? row21995Orientation.signs box21995_6_gram25_run0 0 0 0 5 (174093501401592) true = box21995_6_gram25_right := by decide +kernel

private def box21995_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram25_left.bind (run row21995Orientation.signs 32 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1b781b251a0514051a6b02130321074baa1b8a8b7a187a0877385a16481538053705361b2a0b2b732a53275327132703285b154b1b781b251b321a6b0b46021303210a8b7a08773858153715380537053a8b2a3b2a0b2b732753285b1b781b251b6902130712032107385825381537153b7627532b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram26_run0 : Option (Grid 12) := box21995_6_gram26_run0Rows.map Grid.ofRows
private theorem box21995_6_gram26_run0_eq : (box21995_6_gram25_left.bind (run row21995Orientation.signs 32 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1b781b251a0514051a6b02130321074baa1b8a8b7a187a0877385a16481538053705361b2a0b2b732a53275327132703285b154b1b781b251b321a6b0b46021303210a8b7a08773858153715380537053a8b2a3b2a0b2b732753285b1b781b251b6902130712032107385825381537153b7627532b351b251b051325021505310)) = box21995_6_gram26_run0 := by decide +kernel

private def box21995_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram26_run0.bind (run row21995Orientation.signs 32 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1b781b251a0514051a6b02130321074baa1b8a8b7a187a0877385a16481538053705361b2a0b2b732a53275327132703285b154b1b781b251b321a6b0b4602130))).map Grid.toRows)
private def box21995_6_gram26_run32 : Option (Grid 12) := box21995_6_gram26_run32Rows.map Grid.ofRows
private theorem box21995_6_gram26_run32_eq : (box21995_6_gram26_run0.bind (run row21995Orientation.signs 32 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1b781b251a0514051a6b02130321074baa1b8a8b7a187a0877385a16481538053705361b2a0b2b732a53275327132703285b154b1b781b251b321a6b0b4602130)) = box21995_6_gram26_run32 := by decide +kernel

private def box21995_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram26_run32.bind (run row21995Orientation.signs 32 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1))).map Grid.toRows)
private def box21995_6_gram26_run64 : Option (Grid 12) := box21995_6_gram26_run64Rows.map Grid.ofRows
private theorem box21995_6_gram26_run64_eq : (box21995_6_gram26_run32.bind (run row21995Orientation.signs 32 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1)) = box21995_6_gram26_run64 := by decide +kernel

private def box21995_6_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram26_run64.bind (run row21995Orientation.signs 7 0x76212130321071baa18771b576a4))).map Grid.toRows)
private def box21995_6_gram26_run96 : Option (Grid 12) := box21995_6_gram26_run96Rows.map Grid.ofRows
private theorem box21995_6_gram26_run96_eq : (box21995_6_gram26_run64.bind (run row21995Orientation.signs 7 0x76212130321071baa18771b576a4)) = box21995_6_gram26_run96 := by decide +kernel

private theorem box21995_6_gram26_run : box21995_6_gram25_left.bind (run row21995Orientation.signs 103 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1b781b251a0514051a6b02130321074baa1b8a8b7a187a0877385a16481538053705361b2a0b2b732a53275327132703285b154b1b781b251b321a6b0b46021303210a8b7a08773858153715380537053a8b2a3b2a0b2b732753285b1b781b251b6902130712032107385825381537153b7627532b351b251b051325021505310) = box21995_6_gram26_run96 :=
  run_from_eq row21995Orientation.signs 32 71 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1b781b251a0514051a6b02130321074baa1b8a8b7a187a0877385a16481538053705361b2a0b2b732a53275327132703285b154b1b781b251b321a6b0b46021303210a8b7a08773858153715380537053a8b2a3b2a0b2b732753285b1b781b251b6902130712032107385825381537153b7627532b351b251b051325021505310 box21995_6_gram26_run0_eq (run_from_eq row21995Orientation.signs 32 39 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1b781b251a0514051a6b02130321074baa1b8a8b7a187a0877385a16481538053705361b2a0b2b732a53275327132703285b154b1b781b251b321a6b0b4602130 box21995_6_gram26_run32_eq (run_from_eq row21995Orientation.signs 32 7 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1 box21995_6_gram26_run64_eq (box21995_6_gram26_run96_eq)))

def box21995_6_gram26 : Tree 12 := .close 103 0x76212130321071baa18771b576a471a461a4a16461b274b1b4a1b781b751b251a6b0b4602130321074baa1b8a8b7a08771a4a094a16481538053705361b2b73275327132703285b174b1a0b1b4a1b781b251a0514051a6b02130321074baa1b8a8b7a187a0877385a16481538053705361b2a0b2b732a53275327132703285b154b1b781b251b321a6b0b46021303210a8b7a08773858153715380537053a8b2a3b2a0b2b732753285b1b781b251b6902130712032107385825381537153b7627532b351b251b051325021505310
private theorem box21995_6_gram26_checked : box21995_6_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram26_run (by decide +kernel)

private def box21995_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram25_right.bind (run row21995Orientation.signs 12 0x73857153753273857532b4603210b762b251b05121505310))).map Grid.toRows)
private def box21995_6_gram27_run0 : Option (Grid 12) := box21995_6_gram27_run0Rows.map Grid.ofRows
private theorem box21995_6_gram27_run0_eq : (box21995_6_gram25_right.bind (run row21995Orientation.signs 12 0x73857153753273857532b4603210b762b251b05121505310)) = box21995_6_gram27_run0 := by decide +kernel

private theorem box21995_6_gram27_run : box21995_6_gram25_right.bind (run row21995Orientation.signs 12 0x73857153753273857532b4603210b762b251b05121505310) = box21995_6_gram27_run0 :=
  box21995_6_gram27_run0_eq

private def box21995_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram27_run0 0 0 1 11 (84108110911343) false).map Grid.toRows)
private def box21995_6_gram27_left : Option (Grid 12) := box21995_6_gram27_leftRows.map Grid.ofRows
private theorem box21995_6_gram27_left_eq : splitChild? row21995Orientation.signs box21995_6_gram27_run0 0 0 1 11 (84108110911343) false = box21995_6_gram27_left := by decide +kernel

private def box21995_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram27_run0 0 0 1 11 (84108110911343) true).map Grid.toRows)
private def box21995_6_gram27_right : Option (Grid 12) := box21995_6_gram27_rightRows.map Grid.ofRows
private theorem box21995_6_gram27_right_eq : splitChild? row21995Orientation.signs box21995_6_gram27_run0 0 0 1 11 (84108110911343) true = box21995_6_gram27_right := by decide +kernel

private def box21995_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram27_left.bind (run row21995Orientation.signs 32 0xba81a871a85181ba71baa1b8a164a8537132a5b1a6b0a3b0a187a0877385a094a164a064a5b3715370537532a0914051a6b091b061b0b6909460a3b8a8b77385a1649083b732753254b1b7814051a6b0b460a087738598b371537053753254b1405161b0b690b460b310a8b773858053a0b2753285b154b1b781b251b051))).map Grid.toRows)
private def box21995_6_gram28_run0 : Option (Grid 12) := box21995_6_gram28_run0Rows.map Grid.ofRows
private theorem box21995_6_gram28_run0_eq : (box21995_6_gram27_left.bind (run row21995Orientation.signs 32 0xba81a871a85181ba71baa1b8a164a8537132a5b1a6b0a3b0a187a0877385a094a164a064a5b3715370537532a0914051a6b091b061b0b6909460a3b8a8b77385a1649083b732753254b1b7814051a6b0b460a087738598b371537053753254b1405161b0b690b460b310a8b773858053a0b2753285b154b1b781b251b051)) = box21995_6_gram28_run0 := by decide +kernel

private def box21995_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram28_run0.bind (run row21995Orientation.signs 31 0xba81a871a85181ba71baa1b8a164a8537132a5b1a6b0a3b0a187a0877385a094a164a064a5b3715370537532a0914051a6b091b061b0b6909460a3b8a8b7))).map Grid.toRows)
private def box21995_6_gram28_run32 : Option (Grid 12) := box21995_6_gram28_run32Rows.map Grid.ofRows
private theorem box21995_6_gram28_run32_eq : (box21995_6_gram28_run0.bind (run row21995Orientation.signs 31 0xba81a871a85181ba71baa1b8a164a8537132a5b1a6b0a3b0a187a0877385a094a164a064a5b3715370537532a0914051a6b091b061b0b6909460a3b8a8b7)) = box21995_6_gram28_run32 := by decide +kernel

private theorem box21995_6_gram28_run : box21995_6_gram27_left.bind (run row21995Orientation.signs 63 0xba81a871a85181ba71baa1b8a164a8537132a5b1a6b0a3b0a187a0877385a094a164a064a5b3715370537532a0914051a6b091b061b0b6909460a3b8a8b77385a1649083b732753254b1b7814051a6b0b460a087738598b371537053753254b1405161b0b690b460b310a8b773858053a0b2753285b154b1b781b251b051) = box21995_6_gram28_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xba81a871a85181ba71baa1b8a164a8537132a5b1a6b0a3b0a187a0877385a094a164a064a5b3715370537532a0914051a6b091b061b0b6909460a3b8a8b77385a1649083b732753254b1b7814051a6b0b460a087738598b371537053753254b1405161b0b690b460b310a8b773858053a0b2753285b154b1b781b251b051 box21995_6_gram28_run0_eq (box21995_6_gram28_run32_eq)

def box21995_6_gram28 : Tree 12 := .close 63 0xba81a871a85181ba71baa1b8a164a8537132a5b1a6b0a3b0a187a0877385a094a164a064a5b3715370537532a0914051a6b091b061b0b6909460a3b8a8b77385a1649083b732753254b1b7814051a6b0b460a087738598b371537053753254b1405161b0b690b460b310a8b773858053a0b2753285b154b1b781b251b051
private theorem box21995_6_gram28_checked : box21995_6_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram28_run (by decide +kernel)

private def box21995_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram27_right.bind (run row21995Orientation.signs 32 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0b46074baa3b8a0877385a094a164a064a5b37053b7327532a8914051a6b0b4609460a3b8a0877385a1647053753254b1a891a0914051a6b0b460a0877385a164753254b1a6b091b061b0b690b460a8b7a08790837053b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051))).map Grid.toRows)
private def box21995_6_gram29_run0 : Option (Grid 12) := box21995_6_gram29_run0Rows.map Grid.ofRows
private theorem box21995_6_gram29_run0_eq : (box21995_6_gram27_right.bind (run row21995Orientation.signs 32 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0b46074baa3b8a0877385a094a164a064a5b37053b7327532a8914051a6b0b4609460a3b8a0877385a1647053753254b1a891a0914051a6b0b460a0877385a164753254b1a6b091b061b0b690b460a8b7a08790837053b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051)) = box21995_6_gram29_run0 := by decide +kernel

private def box21995_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram29_run0.bind (run row21995Orientation.signs 32 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0b46074baa3b8a0877385a094a164a064a5b37053b7327532a8914051a6b0b4609460a3b8a0877385a1647053753254b1a891a0914051a6b0b460a0877385a164))).map Grid.toRows)
private def box21995_6_gram29_run32 : Option (Grid 12) := box21995_6_gram29_run32Rows.map Grid.ofRows
private theorem box21995_6_gram29_run32_eq : (box21995_6_gram29_run0.bind (run row21995Orientation.signs 32 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0b46074baa3b8a0877385a094a164a064a5b37053b7327532a8914051a6b0b4609460a3b8a0877385a1647053753254b1a891a0914051a6b0b460a0877385a164)) = box21995_6_gram29_run32 := by decide +kernel

private def box21995_6_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram29_run32.bind (run row21995Orientation.signs 25 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0))).map Grid.toRows)
private def box21995_6_gram29_run64 : Option (Grid 12) := box21995_6_gram29_run64Rows.map Grid.ofRows
private theorem box21995_6_gram29_run64_eq : (box21995_6_gram29_run32.bind (run row21995Orientation.signs 25 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0)) = box21995_6_gram29_run64 := by decide +kernel

private theorem box21995_6_gram29_run : box21995_6_gram27_right.bind (run row21995Orientation.signs 89 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0b46074baa3b8a0877385a094a164a064a5b37053b7327532a8914051a6b0b4609460a3b8a0877385a1647053753254b1a891a0914051a6b0b460a0877385a164753254b1a6b091b061b0b690b460a8b7a08790837053b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051) = box21995_6_gram29_run64 :=
  run_from_eq row21995Orientation.signs 32 57 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0b46074baa3b8a0877385a094a164a064a5b37053b7327532a8914051a6b0b4609460a3b8a0877385a1647053753254b1a891a0914051a6b0b460a0877385a164753254b1a6b091b061b0b690b460a8b7a08790837053b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051 box21995_6_gram29_run0_eq (run_from_eq row21995Orientation.signs 32 25 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0b46074baa3b8a0877385a094a164a064a5b37053b7327532a8914051a6b0b4609460a3b8a0877385a1647053753254b1a891a0914051a6b0b460a0877385a164 box21995_6_gram29_run32_eq (box21995_6_gram29_run64_eq))

def box21995_6_gram29 : Tree 12 := .close 89 0xb0a4b064a0726072764276b1a2b142b140b1b7a1b4a1b2a1a27171baa1b8a1b5a164a573a273a8537132a5b1a6b0a3b0a1b0b46074baa3b8a0877385a094a164a064a5b37053b7327532a8914051a6b0b4609460a3b8a0877385a1647053753254b1a891a0914051a6b0b460a0877385a164753254b1a6b091b061b0b690b460a8b7a08790837053b7814051a8b7738598b37153b732753254b1b781b690b460b310738571538053a0b2753285b1b251b051
private theorem box21995_6_gram29_checked : box21995_6_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram29_run (by decide +kernel)

def box21995_6_gram27 : Tree 12 := .split 12 0x73857153753273857532b4603210b762b251b05121505310 1 11 (84108110911343) box21995_6_gram28 box21995_6_gram29
private theorem box21995_6_gram27_checked : box21995_6_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram27_run box21995_6_gram27_left_eq box21995_6_gram27_right_eq box21995_6_gram28_checked box21995_6_gram29_checked

def box21995_6_gram25 : Tree 12 := .split 16 0x7385753273857532738575327385753273857532b6907385b0512130b3103210 0 5 (174093501401592) box21995_6_gram26 box21995_6_gram27
private theorem box21995_6_gram25_checked : box21995_6_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram25_run box21995_6_gram25_left_eq box21995_6_gram25_right_eq box21995_6_gram26_checked box21995_6_gram27_checked

def box21995_6_gram21 : Tree 12 := .split 8 0xb6902130321070537032b05121505310 1 11 (78285928836310) box21995_6_gram22 box21995_6_gram25
theorem box21995_6_gram21_checked : box21995_6_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram21_run box21995_6_gram21_left_eq box21995_6_gram21_right_eq box21995_6_gram22_checked box21995_6_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
