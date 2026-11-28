module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram89_left.bind (run row21995Orientation.signs 17 0x21307120321070537132213032107385213032102130b7203210b251b05121505310))).map Grid.toRows)
private def box21995_10_gram90_run0 : Option (Grid 12) := box21995_10_gram90_run0Rows.map Grid.ofRows
private theorem box21995_10_gram90_run0_eq : (box21995_10_gram89_left.bind (run row21995Orientation.signs 17 0x21307120321070537132213032107385213032102130b7203210b251b05121505310)) = box21995_10_gram90_run0 := by decide +kernel

private theorem box21995_10_gram90_run : box21995_10_gram89_left.bind (run row21995Orientation.signs 17 0x21307120321070537132213032107385213032102130b7203210b251b05121505310) = box21995_10_gram90_run0 :=
  box21995_10_gram90_run0_eq

private def box21995_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram90_run0 0 0 1 11 (97985283427431) false).map Grid.toRows)
private def box21995_10_gram90_left : Option (Grid 12) := box21995_10_gram90_leftRows.map Grid.ofRows
private theorem box21995_10_gram90_left_eq : splitChild? row21995Orientation.signs box21995_10_gram90_run0 0 0 1 11 (97985283427431) false = box21995_10_gram90_left := by decide +kernel

private def box21995_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram90_run0 0 0 1 11 (97985283427431) true).map Grid.toRows)
private def box21995_10_gram90_right : Option (Grid 12) := box21995_10_gram90_rightRows.map Grid.ofRows
private theorem box21995_10_gram90_right_eq : splitChild? row21995Orientation.signs box21995_10_gram90_run0 0 0 1 11 (97985283427431) true = box21995_10_gram90_right := by decide +kernel

private def box21995_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram90_left.bind (run row21995Orientation.signs 12 0xa8b773858153b7327532b6907385753285b1b781b351b051))).map Grid.toRows)
private def box21995_10_gram91_run0 : Option (Grid 12) := box21995_10_gram91_run0Rows.map Grid.ofRows
private theorem box21995_10_gram91_run0_eq : (box21995_10_gram90_left.bind (run row21995Orientation.signs 12 0xa8b773858153b7327532b6907385753285b1b781b351b051)) = box21995_10_gram91_run0 := by decide +kernel

private theorem box21995_10_gram91_run : box21995_10_gram90_left.bind (run row21995Orientation.signs 12 0xa8b773858153b7327532b6907385753285b1b781b351b051) = box21995_10_gram91_run0 :=
  box21995_10_gram91_run0_eq

private def box21995_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram91_run0 0 0 0 5 (170248868958323) false).map Grid.toRows)
private def box21995_10_gram91_left : Option (Grid 12) := box21995_10_gram91_leftRows.map Grid.ofRows
private theorem box21995_10_gram91_left_eq : splitChild? row21995Orientation.signs box21995_10_gram91_run0 0 0 0 5 (170248868958323) false = box21995_10_gram91_left := by decide +kernel

private def box21995_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram91_run0 0 0 0 5 (170248868958323) true).map Grid.toRows)
private def box21995_10_gram91_right : Option (Grid 12) := box21995_10_gram91_rightRows.map Grid.ofRows
private theorem box21995_10_gram91_right_eq : splitChild? row21995Orientation.signs box21995_10_gram91_run0 0 0 0 5 (170248868958323) true = box21995_10_gram91_right := by decide +kernel

private def box21995_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram91_left.bind (run row21995Orientation.signs 32 0x73212130321071ba7385a16461b2b732753285b1b251b321a6b0b690213053203210a0877385815380537053a8b2a0b260b2753285b182b1b251b05121505310))).map Grid.toRows)
private def box21995_10_gram92_run0 : Option (Grid 12) := box21995_10_gram92_run0Rows.map Grid.ofRows
private theorem box21995_10_gram92_run0_eq : (box21995_10_gram91_left.bind (run row21995Orientation.signs 32 0x73212130321071ba7385a16461b2b732753285b1b251b321a6b0b690213053203210a0877385815380537053a8b2a0b260b2753285b182b1b251b05121505310)) = box21995_10_gram92_run0 := by decide +kernel

private theorem box21995_10_gram92_run : box21995_10_gram91_left.bind (run row21995Orientation.signs 32 0x73212130321071ba7385a16461b2b732753285b1b251b321a6b0b690213053203210a0877385815380537053a8b2a0b260b2753285b182b1b251b05121505310) = box21995_10_gram92_run0 :=
  box21995_10_gram92_run0_eq

def box21995_10_gram92 : Tree 12 := .close 32 0x73212130321071ba7385a16461b2b732753285b1b251b321a6b0b690213053203210a0877385815380537053a8b2a0b260b2753285b182b1b251b05121505310
private theorem box21995_10_gram92_checked : box21995_10_gram92.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram91_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram92_run (by decide +kernel)

private def box21995_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram91_right.bind (run row21995Orientation.signs 32 0xb1a7a1647132b781b751a6b0b69071baa0877385a16490838053705361b2b73275327132703285b1a0b1a091b251a6b091b0b69021303210a8b7a187a0877385a16498b3908381538053705361b2a0b2b7327532713285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b7327532713285b1b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram93_run0 : Option (Grid 12) := box21995_10_gram93_run0Rows.map Grid.ofRows
private theorem box21995_10_gram93_run0_eq : (box21995_10_gram91_right.bind (run row21995Orientation.signs 32 0xb1a7a1647132b781b751a6b0b69071baa0877385a16490838053705361b2b73275327132703285b1a0b1a091b251a6b091b0b69021303210a8b7a187a0877385a16498b3908381538053705361b2a0b2b7327532713285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b7327532713285b1b351b251b05121505310)) = box21995_10_gram93_run0 := by decide +kernel

private def box21995_10_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram93_run0.bind (run row21995Orientation.signs 32 0xb1a7a1647132b781b751a6b0b69071baa0877385a16490838053705361b2b73275327132703285b1a0b1a091b251a6b091b0b69021303210a8b7a187a0877385a16498b39083))).map Grid.toRows)
private def box21995_10_gram93_run32 : Option (Grid 12) := box21995_10_gram93_run32Rows.map Grid.ofRows
private theorem box21995_10_gram93_run32_eq : (box21995_10_gram93_run0.bind (run row21995Orientation.signs 32 0xb1a7a1647132b781b751a6b0b69071baa0877385a16490838053705361b2b73275327132703285b1a0b1a091b251a6b091b0b69021303210a8b7a187a0877385a16498b39083)) = box21995_10_gram93_run32 := by decide +kernel

private def box21995_10_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram93_run32.bind (run row21995Orientation.signs 3 0xb1a7a1647132))).map Grid.toRows)
private def box21995_10_gram93_run64 : Option (Grid 12) := box21995_10_gram93_run64Rows.map Grid.ofRows
private theorem box21995_10_gram93_run64_eq : (box21995_10_gram93_run32.bind (run row21995Orientation.signs 3 0xb1a7a1647132)) = box21995_10_gram93_run64 := by decide +kernel

private theorem box21995_10_gram93_run : box21995_10_gram91_right.bind (run row21995Orientation.signs 67 0xb1a7a1647132b781b751a6b0b69071baa0877385a16490838053705361b2b73275327132703285b1a0b1a091b251a6b091b0b69021303210a8b7a187a0877385a16498b3908381538053705361b2a0b2b7327532713285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b7327532713285b1b351b251b05121505310) = box21995_10_gram93_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xb1a7a1647132b781b751a6b0b69071baa0877385a16490838053705361b2b73275327132703285b1a0b1a091b251a6b091b0b69021303210a8b7a187a0877385a16498b3908381538053705361b2a0b2b7327532713285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b7327532713285b1b351b251b05121505310 box21995_10_gram93_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xb1a7a1647132b781b751a6b0b69071baa0877385a16490838053705361b2b73275327132703285b1a0b1a091b251a6b091b0b69021303210a8b7a187a0877385a16498b39083 box21995_10_gram93_run32_eq (box21995_10_gram93_run64_eq))

def box21995_10_gram93 : Tree 12 := .close 67 0xb1a7a1647132b781b751a6b0b69071baa0877385a16490838053705361b2b73275327132703285b1a0b1a091b251a6b091b0b69021303210a8b7a187a0877385a16498b3908381538053705361b2a0b2b7327532713285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b7327532713285b1b351b251b05121505310
private theorem box21995_10_gram93_checked : box21995_10_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram91_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram93_run (by decide +kernel)

def box21995_10_gram91 : Tree 12 := .split 12 0xa8b773858153b7327532b6907385753285b1b781b351b051 0 5 (170248868958323) box21995_10_gram92 box21995_10_gram93
private theorem box21995_10_gram91_checked : box21995_10_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram90_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram91_run box21995_10_gram91_left_eq box21995_10_gram91_right_eq box21995_10_gram92_checked box21995_10_gram93_checked

private def box21995_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram90_right.bind (run row21995Orientation.signs 19 0x7385753285b173858153753285b173858153753285b1738581537532b6907385753285b1b051))).map Grid.toRows)
private def box21995_10_gram94_run0 : Option (Grid 12) := box21995_10_gram94_run0Rows.map Grid.ofRows
private theorem box21995_10_gram94_run0_eq : (box21995_10_gram90_right.bind (run row21995Orientation.signs 19 0x7385753285b173858153753285b173858153753285b1738581537532b6907385753285b1b051)) = box21995_10_gram94_run0 := by decide +kernel

private theorem box21995_10_gram94_run : box21995_10_gram90_right.bind (run row21995Orientation.signs 19 0x7385753285b173858153753285b173858153753285b1738581537532b6907385753285b1b051) = box21995_10_gram94_run0 :=
  box21995_10_gram94_run0_eq

private def box21995_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram94_run0 0 0 0 5 (170248868958323) false).map Grid.toRows)
private def box21995_10_gram94_left : Option (Grid 12) := box21995_10_gram94_leftRows.map Grid.ofRows
private theorem box21995_10_gram94_left_eq : splitChild? row21995Orientation.signs box21995_10_gram94_run0 0 0 0 5 (170248868958323) false = box21995_10_gram94_left := by decide +kernel

private def box21995_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram94_run0 0 0 0 5 (170248868958323) true).map Grid.toRows)
private def box21995_10_gram94_right : Option (Grid 12) := box21995_10_gram94_rightRows.map Grid.ofRows
private theorem box21995_10_gram94_right_eq : splitChild? row21995Orientation.signs box21995_10_gram94_run0 0 0 0 5 (170248868958323) true = box21995_10_gram94_right := by decide +kernel

private def box21995_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram94_left.bind (run row21995Orientation.signs 26 0x71baa187a16461b2b732b781b251b321a6b0b690213071203210a087738580537053a8b2a0b260b2753282b1b251b05121505310))).map Grid.toRows)
private def box21995_10_gram95_run0 : Option (Grid 12) := box21995_10_gram95_run0Rows.map Grid.ofRows
private theorem box21995_10_gram95_run0_eq : (box21995_10_gram94_left.bind (run row21995Orientation.signs 26 0x71baa187a16461b2b732b781b251b321a6b0b690213071203210a087738580537053a8b2a0b260b2753282b1b251b05121505310)) = box21995_10_gram95_run0 := by decide +kernel

private theorem box21995_10_gram95_run : box21995_10_gram94_left.bind (run row21995Orientation.signs 26 0x71baa187a16461b2b732b781b251b321a6b0b690213071203210a087738580537053a8b2a0b260b2753282b1b251b05121505310) = box21995_10_gram95_run0 :=
  box21995_10_gram95_run0_eq

def box21995_10_gram95 : Tree 12 := .close 26 0x71baa187a16461b2b732b781b251b321a6b0b690213071203210a087738580537053a8b2a0b260b2753282b1b251b05121505310
private theorem box21995_10_gram95_checked : box21995_10_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram94_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram95_run (by decide +kernel)

private def box21995_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram94_right.bind (run row21995Orientation.signs 32 0xb1a7a16461b27132b781b751a6b0b69071baa0877385a16461b260b2b7327532713285b1a0b1a891a091b2517051a6b0b6902130321071baa187a0877385a16498b3815380537053a8b261b2a0b260b2b7327532713285b182b1b251a6b091b0b690213071203210a087738580b3815380537053a8b2a0b260b2753282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram96_run0 : Option (Grid 12) := box21995_10_gram96_run0Rows.map Grid.ofRows
private theorem box21995_10_gram96_run0_eq : (box21995_10_gram94_right.bind (run row21995Orientation.signs 32 0xb1a7a16461b27132b781b751a6b0b69071baa0877385a16461b260b2b7327532713285b1a0b1a891a091b2517051a6b0b6902130321071baa187a0877385a16498b3815380537053a8b261b2a0b260b2b7327532713285b182b1b251a6b091b0b690213071203210a087738580b3815380537053a8b2a0b260b2753282b1b351b251b05121505310)) = box21995_10_gram96_run0 := by decide +kernel

private def box21995_10_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram96_run0.bind (run row21995Orientation.signs 32 0xb1a7a16461b27132b781b751a6b0b69071baa0877385a16461b260b2b7327532713285b1a0b1a891a091b2517051a6b0b6902130321071baa187a0877385a16498b3815380537053))).map Grid.toRows)
private def box21995_10_gram96_run32 : Option (Grid 12) := box21995_10_gram96_run32Rows.map Grid.ofRows
private theorem box21995_10_gram96_run32_eq : (box21995_10_gram96_run0.bind (run row21995Orientation.signs 32 0xb1a7a16461b27132b781b751a6b0b69071baa0877385a16461b260b2b7327532713285b1a0b1a891a091b2517051a6b0b6902130321071baa187a0877385a16498b3815380537053)) = box21995_10_gram96_run32 := by decide +kernel

private def box21995_10_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram96_run32.bind (run row21995Orientation.signs 4 0xb1a7a16461b27132))).map Grid.toRows)
private def box21995_10_gram96_run64 : Option (Grid 12) := box21995_10_gram96_run64Rows.map Grid.ofRows
private theorem box21995_10_gram96_run64_eq : (box21995_10_gram96_run32.bind (run row21995Orientation.signs 4 0xb1a7a16461b27132)) = box21995_10_gram96_run64 := by decide +kernel

private theorem box21995_10_gram96_run : box21995_10_gram94_right.bind (run row21995Orientation.signs 68 0xb1a7a16461b27132b781b751a6b0b69071baa0877385a16461b260b2b7327532713285b1a0b1a891a091b2517051a6b0b6902130321071baa187a0877385a16498b3815380537053a8b261b2a0b260b2b7327532713285b182b1b251a6b091b0b690213071203210a087738580b3815380537053a8b2a0b260b2753282b1b351b251b05121505310) = box21995_10_gram96_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0xb1a7a16461b27132b781b751a6b0b69071baa0877385a16461b260b2b7327532713285b1a0b1a891a091b2517051a6b0b6902130321071baa187a0877385a16498b3815380537053a8b261b2a0b260b2b7327532713285b182b1b251a6b091b0b690213071203210a087738580b3815380537053a8b2a0b260b2753282b1b351b251b05121505310 box21995_10_gram96_run0_eq (run_from_eq row21995Orientation.signs 32 4 0xb1a7a16461b27132b781b751a6b0b69071baa0877385a16461b260b2b7327532713285b1a0b1a891a091b2517051a6b0b6902130321071baa187a0877385a16498b3815380537053 box21995_10_gram96_run32_eq (box21995_10_gram96_run64_eq))

def box21995_10_gram96 : Tree 12 := .close 68 0xb1a7a16461b27132b781b751a6b0b69071baa0877385a16461b260b2b7327532713285b1a0b1a891a091b2517051a6b0b6902130321071baa187a0877385a16498b3815380537053a8b261b2a0b260b2b7327532713285b182b1b251a6b091b0b690213071203210a087738580b3815380537053a8b2a0b260b2753282b1b351b251b05121505310
private theorem box21995_10_gram96_checked : box21995_10_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram94_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram96_run (by decide +kernel)

def box21995_10_gram94 : Tree 12 := .split 19 0x7385753285b173858153753285b173858153753285b1738581537532b6907385753285b1b051 0 5 (170248868958323) box21995_10_gram95 box21995_10_gram96
private theorem box21995_10_gram94_checked : box21995_10_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram90_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram94_run box21995_10_gram94_left_eq box21995_10_gram94_right_eq box21995_10_gram95_checked box21995_10_gram96_checked

def box21995_10_gram90 : Tree 12 := .split 17 0x21307120321070537132213032107385213032102130b7203210b251b05121505310 1 11 (97985283427431) box21995_10_gram91 box21995_10_gram94
theorem box21995_10_gram90_checked : box21995_10_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram89_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram90_run box21995_10_gram90_left_eq box21995_10_gram90_right_eq box21995_10_gram91_checked box21995_10_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
