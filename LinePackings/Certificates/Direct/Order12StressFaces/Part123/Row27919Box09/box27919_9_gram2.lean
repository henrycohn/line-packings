module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram1_left.bind (run row27919Orientation.signs 19 0x32102130321097b892b6b175b751502121303210b28771b521b5b175985385b2b78182713271))).map Grid.toRows)
private def box27919_9_gram2_run0 : Option (Grid 12) := box27919_9_gram2_run0Rows.map Grid.ofRows
private theorem box27919_9_gram2_run0_eq : (box27919_9_gram1_left.bind (run row27919Orientation.signs 19 0x32102130321097b892b6b175b751502121303210b28771b521b5b175985385b2b78182713271)) = box27919_9_gram2_run0 := by decide +kernel

private theorem box27919_9_gram2_run : box27919_9_gram1_left.bind (run row27919Orientation.signs 19 0x32102130321097b892b6b175b751502121303210b28771b521b5b175985385b2b78182713271) = box27919_9_gram2_run0 :=
  box27919_9_gram2_run0_eq

private def box27919_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram2_run0 0 0 3 7 (69358615698395) false).map Grid.toRows)
private def box27919_9_gram2_left : Option (Grid 12) := box27919_9_gram2_leftRows.map Grid.ofRows
private theorem box27919_9_gram2_left_eq : splitChild? row27919Orientation.signs box27919_9_gram2_run0 0 0 3 7 (69358615698395) false = box27919_9_gram2_left := by decide +kernel

private def box27919_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram2_run0 0 0 3 7 (69358615698395) true).map Grid.toRows)
private def box27919_9_gram2_right : Option (Grid 12) := box27919_9_gram2_rightRows.map Grid.ofRows
private theorem box27919_9_gram2_right_eq : splitChild? row27919Orientation.signs box27919_9_gram2_run0 0 0 3 7 (69358615698395) true = box27919_9_gram2_right := by decide +kernel

private theorem box27919_9_gram3_run : box27919_9_gram2_left.bind (run row27919Orientation.signs 0 0x0) = box27919_9_gram2_left :=
  run_from_zero row27919Orientation.signs 0 box27919_9_gram2_left

private def box27919_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram2_left 0 0 1 7 (-141708236249793) false).map Grid.toRows)
private def box27919_9_gram3_left : Option (Grid 12) := box27919_9_gram3_leftRows.map Grid.ofRows
private theorem box27919_9_gram3_left_eq : splitChild? row27919Orientation.signs box27919_9_gram2_left 0 0 1 7 (-141708236249793) false = box27919_9_gram3_left := by decide +kernel

private def box27919_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram2_left 0 0 1 7 (-141708236249793) true).map Grid.toRows)
private def box27919_9_gram3_right : Option (Grid 12) := box27919_9_gram3_rightRows.map Grid.ofRows
private theorem box27919_9_gram3_right_eq : splitChild? row27919Orientation.signs box27919_9_gram2_left 0 0 1 7 (-141708236249793) true = box27919_9_gram3_right := by decide +kernel

private def box27919_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram3_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_9_gram4_run0 : Option (Grid 12) := box27919_9_gram4_run0Rows.map Grid.ofRows
private theorem box27919_9_gram4_run0_eq : (box27919_9_gram3_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_9_gram4_run0 := by decide +kernel

private theorem box27919_9_gram4_run : box27919_9_gram3_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_9_gram4_run0 :=
  box27919_9_gram4_run0_eq

def box27919_9_gram4 : Tree 12 := .close 2 0x80628271
private theorem box27919_9_gram4_checked : box27919_9_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram4_run (by decide +kernel)

private def box27919_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram3_right.bind (run row27919Orientation.signs 2 0x43505471))).map Grid.toRows)
private def box27919_9_gram5_run0 : Option (Grid 12) := box27919_9_gram5_run0Rows.map Grid.ofRows
private theorem box27919_9_gram5_run0_eq : (box27919_9_gram3_right.bind (run row27919Orientation.signs 2 0x43505471)) = box27919_9_gram5_run0 := by decide +kernel

private theorem box27919_9_gram5_run : box27919_9_gram3_right.bind (run row27919Orientation.signs 2 0x43505471) = box27919_9_gram5_run0 :=
  box27919_9_gram5_run0_eq

private def box27919_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram5_run0 0 0 3 7 (46338011280154) false).map Grid.toRows)
private def box27919_9_gram5_left : Option (Grid 12) := box27919_9_gram5_leftRows.map Grid.ofRows
private theorem box27919_9_gram5_left_eq : splitChild? row27919Orientation.signs box27919_9_gram5_run0 0 0 3 7 (46338011280154) false = box27919_9_gram5_left := by decide +kernel

private def box27919_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram5_run0 0 0 3 7 (46338011280154) true).map Grid.toRows)
private def box27919_9_gram5_right : Option (Grid 12) := box27919_9_gram5_rightRows.map Grid.ofRows
private theorem box27919_9_gram5_right_eq : splitChild? row27919Orientation.signs box27919_9_gram5_run0 0 0 3 7 (46338011280154) true = box27919_9_gram5_right := by decide +kernel

private def box27919_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram5_left.bind (run row27919Orientation.signs 1 0x9450))).map Grid.toRows)
private def box27919_9_gram6_run0 : Option (Grid 12) := box27919_9_gram6_run0Rows.map Grid.ofRows
private theorem box27919_9_gram6_run0_eq : (box27919_9_gram5_left.bind (run row27919Orientation.signs 1 0x9450)) = box27919_9_gram6_run0 := by decide +kernel

private theorem box27919_9_gram6_run : box27919_9_gram5_left.bind (run row27919Orientation.signs 1 0x9450) = box27919_9_gram6_run0 :=
  box27919_9_gram6_run0_eq

private def box27919_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram6_run0 0 0 1 7 (-128290296810874) false).map Grid.toRows)
private def box27919_9_gram6_left : Option (Grid 12) := box27919_9_gram6_leftRows.map Grid.ofRows
private theorem box27919_9_gram6_left_eq : splitChild? row27919Orientation.signs box27919_9_gram6_run0 0 0 1 7 (-128290296810874) false = box27919_9_gram6_left := by decide +kernel

private def box27919_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram6_run0 0 0 1 7 (-128290296810874) true).map Grid.toRows)
private def box27919_9_gram6_right : Option (Grid 12) := box27919_9_gram6_rightRows.map Grid.ofRows
private theorem box27919_9_gram6_right_eq : splitChild? row27919Orientation.signs box27919_9_gram6_run0 0 0 1 7 (-128290296810874) true = box27919_9_gram6_right := by decide +kernel

private def box27919_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram6_left.bind (run row27919Orientation.signs 32 0xba81ba61a861a841ba2161a961b5a174a763a753a54376b265b2a56263529152534143103210a3b963b9a2b996b76387b287528792b69753925376b265b2b352ba4282b152b142b1b481b751b45142514051a541854153414031b321502121303210b28721b5b1758175a17485b2b7815471437182713271b751))).map Grid.toRows)
private def box27919_9_gram7_run0 : Option (Grid 12) := box27919_9_gram7_run0Rows.map Grid.ofRows
private theorem box27919_9_gram7_run0_eq : (box27919_9_gram6_left.bind (run row27919Orientation.signs 32 0xba81ba61a861a841ba2161a961b5a174a763a753a54376b265b2a56263529152534143103210a3b963b9a2b996b76387b287528792b69753925376b265b2b352ba4282b152b142b1b481b751b45142514051a541854153414031b321502121303210b28721b5b1758175a17485b2b7815471437182713271b751)) = box27919_9_gram7_run0 := by decide +kernel

private def box27919_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram7_run0.bind (run row27919Orientation.signs 29 0xba81ba61a861a841ba2161a961b5a174a763a753a54376b265b2a56263529152534143103210a3b963b9a2b996b76387b287528792b697539253))).map Grid.toRows)
private def box27919_9_gram7_run32 : Option (Grid 12) := box27919_9_gram7_run32Rows.map Grid.ofRows
private theorem box27919_9_gram7_run32_eq : (box27919_9_gram7_run0.bind (run row27919Orientation.signs 29 0xba81ba61a861a841ba2161a961b5a174a763a753a54376b265b2a56263529152534143103210a3b963b9a2b996b76387b287528792b697539253)) = box27919_9_gram7_run32 := by decide +kernel

private theorem box27919_9_gram7_run : box27919_9_gram6_left.bind (run row27919Orientation.signs 61 0xba81ba61a861a841ba2161a961b5a174a763a753a54376b265b2a56263529152534143103210a3b963b9a2b996b76387b287528792b69753925376b265b2b352ba4282b152b142b1b481b751b45142514051a541854153414031b321502121303210b28721b5b1758175a17485b2b7815471437182713271b751) = box27919_9_gram7_run32 :=
  run_from_eq row27919Orientation.signs 32 29 0xba81ba61a861a841ba2161a961b5a174a763a753a54376b265b2a56263529152534143103210a3b963b9a2b996b76387b287528792b69753925376b265b2b352ba4282b152b142b1b481b751b45142514051a541854153414031b321502121303210b28721b5b1758175a17485b2b7815471437182713271b751 box27919_9_gram7_run0_eq (box27919_9_gram7_run32_eq)

def box27919_9_gram7 : Tree 12 := .close 61 0xba81ba61a861a841ba2161a961b5a174a763a753a54376b265b2a56263529152534143103210a3b963b9a2b996b76387b287528792b69753925376b265b2b352ba4282b152b142b1b481b751b45142514051a541854153414031b321502121303210b28721b5b1758175a17485b2b7815471437182713271b751
private theorem box27919_9_gram7_checked : box27919_9_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram7_run (by decide +kernel)

private def box27919_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram6_right.bind (run row27919Orientation.signs 15 0x63b996b7638776b1b3526152b375437552739753b451534154714371b751))).map Grid.toRows)
private def box27919_9_gram8_run0 : Option (Grid 12) := box27919_9_gram8_run0Rows.map Grid.ofRows
private theorem box27919_9_gram8_run0_eq : (box27919_9_gram6_right.bind (run row27919Orientation.signs 15 0x63b996b7638776b1b3526152b375437552739753b451534154714371b751)) = box27919_9_gram8_run0 := by decide +kernel

private theorem box27919_9_gram8_run : box27919_9_gram6_right.bind (run row27919Orientation.signs 15 0x63b996b7638776b1b3526152b375437552739753b451534154714371b751) = box27919_9_gram8_run0 :=
  box27919_9_gram8_run0_eq

private def box27919_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram8_run0 0 0 3 7 (34827709071034) false).map Grid.toRows)
private def box27919_9_gram8_left : Option (Grid 12) := box27919_9_gram8_leftRows.map Grid.ofRows
private theorem box27919_9_gram8_left_eq : splitChild? row27919Orientation.signs box27919_9_gram8_run0 0 0 3 7 (34827709071034) false = box27919_9_gram8_left := by decide +kernel

private def box27919_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram8_run0 0 0 3 7 (34827709071034) true).map Grid.toRows)
private def box27919_9_gram8_right : Option (Grid 12) := box27919_9_gram8_rightRows.map Grid.ofRows
private theorem box27919_9_gram8_right_eq : splitChild? row27919Orientation.signs box27919_9_gram8_run0 0 0 3 7 (34827709071034) true = box27919_9_gram8_right := by decide +kernel

private def box27919_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram8_left.bind (run row27919Orientation.signs 32 0xa062a231a0312130a3b932b9b2a692a5b375a574a17452736073a763a25360b25341ba21213063b932b9638792a6a395a295b3754375a394b084a574a17476839653925365b2b352a79153414031327063b996b76387b375a19476835273917380739753945343717031))).map Grid.toRows)
private def box27919_9_gram9_run0 : Option (Grid 12) := box27919_9_gram9_run0Rows.map Grid.ofRows
private theorem box27919_9_gram9_run0_eq : (box27919_9_gram8_left.bind (run row27919Orientation.signs 32 0xa062a231a0312130a3b932b9b2a692a5b375a574a17452736073a763a25360b25341ba21213063b932b9638792a6a395a295b3754375a394b084a574a17476839653925365b2b352a79153414031327063b996b76387b375a19476835273917380739753945343717031)) = box27919_9_gram9_run0 := by decide +kernel

private def box27919_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram9_run0.bind (run row27919Orientation.signs 21 0xa062a231a0312130a3b932b9b2a692a5b375a574a17452736073a763a25360b25341ba21213063b932b9))).map Grid.toRows)
private def box27919_9_gram9_run32 : Option (Grid 12) := box27919_9_gram9_run32Rows.map Grid.ofRows
private theorem box27919_9_gram9_run32_eq : (box27919_9_gram9_run0.bind (run row27919Orientation.signs 21 0xa062a231a0312130a3b932b9b2a692a5b375a574a17452736073a763a25360b25341ba21213063b932b9)) = box27919_9_gram9_run32 := by decide +kernel

private theorem box27919_9_gram9_run : box27919_9_gram8_left.bind (run row27919Orientation.signs 53 0xa062a231a0312130a3b932b9b2a692a5b375a574a17452736073a763a25360b25341ba21213063b932b9638792a6a395a295b3754375a394b084a574a17476839653925365b2b352a79153414031327063b996b76387b375a19476835273917380739753945343717031) = box27919_9_gram9_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0xa062a231a0312130a3b932b9b2a692a5b375a574a17452736073a763a25360b25341ba21213063b932b9638792a6a395a295b3754375a394b084a574a17476839653925365b2b352a79153414031327063b996b76387b375a19476835273917380739753945343717031 box27919_9_gram9_run0_eq (box27919_9_gram9_run32_eq)

def box27919_9_gram9 : Tree 12 := .close 53 0xa062a231a0312130a3b932b9b2a692a5b375a574a17452736073a763a25360b25341ba21213063b932b9638792a6a395a295b3754375a394b084a574a17476839653925365b2b352a79153414031327063b996b76387b375a19476835273917380739753945343717031
private theorem box27919_9_gram9_checked : box27919_9_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram9_run (by decide +kernel)

private def box27919_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram8_right.bind (run row27919Orientation.signs 32 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352605276b1a790a5402130321063b9638761b5a09552739653a253a54365b2a062b3526152605276b150212130321063b961b5a395a295527396539253a54365b2a0312130321063b9a395a57452739653a54365b2b3526152a791a54140312130321063b94375a394a1945273917321739073507397539453b352437132717031))).map Grid.toRows)
private def box27919_9_gram10_run0 : Option (Grid 12) := box27919_9_gram10_run0Rows.map Grid.ofRows
private theorem box27919_9_gram10_run0_eq : (box27919_9_gram8_right.bind (run row27919Orientation.signs 32 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352605276b1a790a5402130321063b9638761b5a09552739653a253a54365b2a062b3526152605276b150212130321063b961b5a395a295527396539253a54365b2a0312130321063b9a395a57452739653a54365b2b3526152a791a54140312130321063b94375a394a1945273917321739073507397539453b352437132717031)) = box27919_9_gram10_run0 := by decide +kernel

private def box27919_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram10_run0.bind (run row27919Orientation.signs 32 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352605276b1a790a5402130321063b9638761b5a09552739653a253a54365b2a062b3526152605276b150212130321063b961b5a395a295527396539253a54365b2))).map Grid.toRows)
private def box27919_9_gram10_run32 : Option (Grid 12) := box27919_9_gram10_run32Rows.map Grid.ofRows
private theorem box27919_9_gram10_run32_eq : (box27919_9_gram10_run0.bind (run row27919Orientation.signs 32 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352605276b1a790a5402130321063b9638761b5a09552739653a253a54365b2a062b3526152605276b150212130321063b961b5a395a295527396539253a54365b2)) = box27919_9_gram10_run32 := by decide +kernel

private def box27919_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram10_run32.bind (run row27919Orientation.signs 32 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352))).map Grid.toRows)
private def box27919_9_gram10_run64 : Option (Grid 12) := box27919_9_gram10_run64Rows.map Grid.ofRows
private theorem box27919_9_gram10_run64_eq : (box27919_9_gram10_run32.bind (run row27919Orientation.signs 32 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352)) = box27919_9_gram10_run64 := by decide +kernel

private def box27919_9_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram10_run64.bind (run row27919Orientation.signs 10 0x32a5a3955273a56365b2a352a53232a1a5903210))).map Grid.toRows)
private def box27919_9_gram10_run96 : Option (Grid 12) := box27919_9_gram10_run96Rows.map Grid.ofRows
private theorem box27919_9_gram10_run96_eq : (box27919_9_gram10_run64.bind (run row27919Orientation.signs 10 0x32a5a3955273a56365b2a352a53232a1a5903210)) = box27919_9_gram10_run96 := by decide +kernel

private theorem box27919_9_gram10_run : box27919_9_gram8_right.bind (run row27919Orientation.signs 106 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352605276b1a790a5402130321063b9638761b5a09552739653a253a54365b2a062b3526152605276b150212130321063b961b5a395a295527396539253a54365b2a0312130321063b9a395a57452739653a54365b2b3526152a791a54140312130321063b94375a394a1945273917321739073507397539453b352437132717031) = box27919_9_gram10_run96 :=
  run_from_eq row27919Orientation.signs 32 74 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352605276b1a790a5402130321063b9638761b5a09552739653a253a54365b2a062b3526152605276b150212130321063b961b5a395a295527396539253a54365b2a0312130321063b9a395a57452739653a54365b2b3526152a791a54140312130321063b94375a394a1945273917321739073507397539453b352437132717031 box27919_9_gram10_run0_eq (run_from_eq row27919Orientation.signs 32 42 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352605276b1a790a5402130321063b9638761b5a09552739653a253a54365b2a062b3526152605276b150212130321063b961b5a395a295527396539253a54365b2 box27919_9_gram10_run32_eq (run_from_eq row27919Orientation.signs 32 10 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352 box27919_9_gram10_run64_eq (box27919_9_gram10_run96_eq)))

def box27919_9_gram10 : Tree 12 := .close 106 0x32a5a3955273a56365b2a352a53232a1a5903210a3b963b96387a2b6b2a6a574a1745273965365b2a062b35276327681ba215021a7902130321063b961a96387a295a095a574a17452739653925365b2a062b352605276b1a790a5402130321063b9638761b5a09552739653a253a54365b2a062b3526152605276b150212130321063b961b5a395a295527396539253a54365b2a0312130321063b9a395a57452739653a54365b2b3526152a791a54140312130321063b94375a394a1945273917321739073507397539453b352437132717031
private theorem box27919_9_gram10_checked : box27919_9_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram10_run (by decide +kernel)

def box27919_9_gram8 : Tree 12 := .split 15 0x63b996b7638776b1b3526152b375437552739753b451534154714371b751 3 7 (34827709071034) box27919_9_gram9 box27919_9_gram10
private theorem box27919_9_gram8_checked : box27919_9_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram8_run box27919_9_gram8_left_eq box27919_9_gram8_right_eq box27919_9_gram9_checked box27919_9_gram10_checked

def box27919_9_gram6 : Tree 12 := .split 1 0x9450 1 7 (-128290296810874) box27919_9_gram7 box27919_9_gram8
private theorem box27919_9_gram6_checked : box27919_9_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram6_run box27919_9_gram6_left_eq box27919_9_gram6_right_eq box27919_9_gram7_checked box27919_9_gram8_checked

private def box27919_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram5_right.bind (run row27919Orientation.signs 9 0x321050212130321082732130321021303271))).map Grid.toRows)
private def box27919_9_gram11_run0 : Option (Grid 12) := box27919_9_gram11_run0Rows.map Grid.ofRows
private theorem box27919_9_gram11_run0_eq : (box27919_9_gram5_right.bind (run row27919Orientation.signs 9 0x321050212130321082732130321021303271)) = box27919_9_gram11_run0 := by decide +kernel

private theorem box27919_9_gram11_run : box27919_9_gram5_right.bind (run row27919Orientation.signs 9 0x321050212130321082732130321021303271) = box27919_9_gram11_run0 :=
  box27919_9_gram11_run0_eq

private def box27919_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram11_run0 0 0 1 7 (-128290296810874) false).map Grid.toRows)
private def box27919_9_gram11_left : Option (Grid 12) := box27919_9_gram11_leftRows.map Grid.ofRows
private theorem box27919_9_gram11_left_eq : splitChild? row27919Orientation.signs box27919_9_gram11_run0 0 0 1 7 (-128290296810874) false = box27919_9_gram11_left := by decide +kernel

private def box27919_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram11_run0 0 0 1 7 (-128290296810874) true).map Grid.toRows)
private def box27919_9_gram11_right : Option (Grid 12) := box27919_9_gram11_rightRows.map Grid.ofRows
private theorem box27919_9_gram11_right_eq : splitChild? row27919Orientation.signs box27919_9_gram11_run0 0 0 1 7 (-128290296810874) true = box27919_9_gram11_right := by decide +kernel

private def box27919_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram11_left.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_9_gram12_run0 : Option (Grid 12) := box27919_9_gram12_run0Rows.map Grid.ofRows
private theorem box27919_9_gram12_run0_eq : (box27919_9_gram11_left.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_9_gram12_run0 := by decide +kernel

private theorem box27919_9_gram12_run : box27919_9_gram11_left.bind (run row27919Orientation.signs 2 0x31203271) = box27919_9_gram12_run0 :=
  box27919_9_gram12_run0_eq

def box27919_9_gram12 : Tree 12 := .close 2 0x31203271
private theorem box27919_9_gram12_checked : box27919_9_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram12_run (by decide +kernel)

private def box27919_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram11_right.bind (run row27919Orientation.signs 15 0x63205287857385406052b451854140315321435080735471437152717031))).map Grid.toRows)
private def box27919_9_gram13_run0 : Option (Grid 12) := box27919_9_gram13_run0Rows.map Grid.ofRows
private theorem box27919_9_gram13_run0_eq : (box27919_9_gram11_right.bind (run row27919Orientation.signs 15 0x63205287857385406052b451854140315321435080735471437152717031)) = box27919_9_gram13_run0 := by decide +kernel

private theorem box27919_9_gram13_run : box27919_9_gram11_right.bind (run row27919Orientation.signs 15 0x63205287857385406052b451854140315321435080735471437152717031) = box27919_9_gram13_run0 :=
  box27919_9_gram13_run0_eq

private def box27919_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram13_run0 0 0 3 7 (57848313489274) false).map Grid.toRows)
private def box27919_9_gram13_left : Option (Grid 12) := box27919_9_gram13_leftRows.map Grid.ofRows
private theorem box27919_9_gram13_left_eq : splitChild? row27919Orientation.signs box27919_9_gram13_run0 0 0 3 7 (57848313489274) false = box27919_9_gram13_left := by decide +kernel

private def box27919_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram13_run0 0 0 3 7 (57848313489274) true).map Grid.toRows)
private def box27919_9_gram13_right : Option (Grid 12) := box27919_9_gram13_rightRows.map Grid.ofRows
private theorem box27919_9_gram13_right_eq : splitChild? row27919Orientation.signs box27919_9_gram13_run0 0 0 3 7 (57848313489274) true = box27919_9_gram13_right := by decide +kernel

private def box27919_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram13_left.bind (run row27919Orientation.signs 32 0x64a996737632a541632063b9a1949673607365b2b352915276328541b32163b95287965392536352b28184718541b32163b996838173985365b27652b3526352b281b32194505287817585739173907350739753705365b2b28153418175857343717031))).map Grid.toRows)
private def box27919_9_gram14_run0 : Option (Grid 12) := box27919_9_gram14_run0Rows.map Grid.ofRows
private theorem box27919_9_gram14_run0_eq : (box27919_9_gram13_left.bind (run row27919Orientation.signs 32 0x64a996737632a541632063b9a1949673607365b2b352915276328541b32163b95287965392536352b28184718541b32163b996838173985365b27652b3526352b281b32194505287817585739173907350739753705365b2b28153418175857343717031)) = box27919_9_gram14_run0 := by decide +kernel

private def box27919_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram14_run0.bind (run row27919Orientation.signs 18 0x64a996737632a541632063b9a1949673607365b2b352915276328541b32163b952879653))).map Grid.toRows)
private def box27919_9_gram14_run32 : Option (Grid 12) := box27919_9_gram14_run32Rows.map Grid.ofRows
private theorem box27919_9_gram14_run32_eq : (box27919_9_gram14_run0.bind (run row27919Orientation.signs 18 0x64a996737632a541632063b9a1949673607365b2b352915276328541b32163b952879653)) = box27919_9_gram14_run32 := by decide +kernel

private theorem box27919_9_gram14_run : box27919_9_gram13_left.bind (run row27919Orientation.signs 50 0x64a996737632a541632063b9a1949673607365b2b352915276328541b32163b95287965392536352b28184718541b32163b996838173985365b27652b3526352b281b32194505287817585739173907350739753705365b2b28153418175857343717031) = box27919_9_gram14_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x64a996737632a541632063b9a1949673607365b2b352915276328541b32163b95287965392536352b28184718541b32163b996838173985365b27652b3526352b281b32194505287817585739173907350739753705365b2b28153418175857343717031 box27919_9_gram14_run0_eq (box27919_9_gram14_run32_eq)

private def box27919_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram14_run32 0 0 1 7 (-121581327091414) false).map Grid.toRows)
private def box27919_9_gram14_left : Option (Grid 12) := box27919_9_gram14_leftRows.map Grid.ofRows
private theorem box27919_9_gram14_left_eq : splitChild? row27919Orientation.signs box27919_9_gram14_run32 0 0 1 7 (-121581327091414) false = box27919_9_gram14_left := by decide +kernel

private def box27919_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram14_run32 0 0 1 7 (-121581327091414) true).map Grid.toRows)
private def box27919_9_gram14_right : Option (Grid 12) := box27919_9_gram14_rightRows.map Grid.ofRows
private theorem box27919_9_gram14_right_eq : splitChild? row27919Orientation.signs box27919_9_gram14_run32 0 0 1 7 (-121581327091414) true = box27919_9_gram14_right := by decide +kernel

private def box27919_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram14_left.bind (run row27919Orientation.signs 32 0xa054a593a053a54395b2a562a362a062635260526032a291b28140315321502121306320321063b9528792b6b17596a4a394a19482739173817321739453645365b2b352b781b2815471437182713271))).map Grid.toRows)
private def box27919_9_gram15_run0 : Option (Grid 12) := box27919_9_gram15_run0Rows.map Grid.ofRows
private theorem box27919_9_gram15_run0_eq : (box27919_9_gram14_left.bind (run row27919Orientation.signs 32 0xa054a593a053a54395b2a562a362a062635260526032a291b28140315321502121306320321063b9528792b6b17596a4a394a19482739173817321739453645365b2b352b781b2815471437182713271)) = box27919_9_gram15_run0 := by decide +kernel

private def box27919_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram15_run0.bind (run row27919Orientation.signs 8 0xa054a593a053a54395b2a562a362a062))).map Grid.toRows)
private def box27919_9_gram15_run32 : Option (Grid 12) := box27919_9_gram15_run32Rows.map Grid.ofRows
private theorem box27919_9_gram15_run32_eq : (box27919_9_gram15_run0.bind (run row27919Orientation.signs 8 0xa054a593a053a54395b2a562a362a062)) = box27919_9_gram15_run32 := by decide +kernel

private theorem box27919_9_gram15_run : box27919_9_gram14_left.bind (run row27919Orientation.signs 40 0xa054a593a053a54395b2a562a362a062635260526032a291b28140315321502121306320321063b9528792b6b17596a4a394a19482739173817321739453645365b2b352b781b2815471437182713271) = box27919_9_gram15_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0xa054a593a053a54395b2a562a362a062635260526032a291b28140315321502121306320321063b9528792b6b17596a4a394a19482739173817321739453645365b2b352b781b2815471437182713271 box27919_9_gram15_run0_eq (box27919_9_gram15_run32_eq)

def box27919_9_gram15 : Tree 12 := .close 40 0xa054a593a053a54395b2a562a362a062635260526032a291b28140315321502121306320321063b9528792b6b17596a4a394a19482739173817321739453645365b2b352b781b2815471437182713271
private theorem box27919_9_gram15_checked : box27919_9_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram15_run (by decide +kernel)

private def box27919_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram14_right.bind (run row27919Orientation.signs 32 0x40a994a696a596a490a465a396739073a563975394536453a54365b2a562a06263527632b2815341403163b964a95287a395a295a3949673857381736073975394539253a5435471537143717031))).map Grid.toRows)
private def box27919_9_gram16_run0 : Option (Grid 12) := box27919_9_gram16_run0Rows.map Grid.ofRows
private theorem box27919_9_gram16_run0_eq : (box27919_9_gram14_right.bind (run row27919Orientation.signs 32 0x40a994a696a596a490a465a396739073a563975394536453a54365b2a562a06263527632b2815341403163b964a95287a395a295a3949673857381736073975394539253a5435471537143717031)) = box27919_9_gram16_run0 := by decide +kernel

private def box27919_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram16_run0.bind (run row27919Orientation.signs 7 0x40a994a696a596a490a465a39673))).map Grid.toRows)
private def box27919_9_gram16_run32 : Option (Grid 12) := box27919_9_gram16_run32Rows.map Grid.ofRows
private theorem box27919_9_gram16_run32_eq : (box27919_9_gram16_run0.bind (run row27919Orientation.signs 7 0x40a994a696a596a490a465a39673)) = box27919_9_gram16_run32 := by decide +kernel

private theorem box27919_9_gram16_run : box27919_9_gram14_right.bind (run row27919Orientation.signs 39 0x40a994a696a596a490a465a396739073a563975394536453a54365b2a562a06263527632b2815341403163b964a95287a395a295a3949673857381736073975394539253a5435471537143717031) = box27919_9_gram16_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x40a994a696a596a490a465a396739073a563975394536453a54365b2a562a06263527632b2815341403163b964a95287a395a295a3949673857381736073975394539253a5435471537143717031 box27919_9_gram16_run0_eq (box27919_9_gram16_run32_eq)

def box27919_9_gram16 : Tree 12 := .close 39 0x40a994a696a596a490a465a396739073a563975394536453a54365b2a562a06263527632b2815341403163b964a95287a395a295a3949673857381736073975394539253a5435471537143717031
private theorem box27919_9_gram16_checked : box27919_9_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram16_run (by decide +kernel)

def box27919_9_gram14 : Tree 12 := .split 50 0x64a996737632a541632063b9a1949673607365b2b352915276328541b32163b95287965392536352b28184718541b32163b996838173985365b27652b3526352b281b32194505287817585739173907350739753705365b2b28153418175857343717031 1 7 (-121581327091414) box27919_9_gram15 box27919_9_gram16
private theorem box27919_9_gram14_checked : box27919_9_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram14_run box27919_9_gram14_left_eq box27919_9_gram14_right_eq box27919_9_gram15_checked box27919_9_gram16_checked

private def box27919_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram13_right.bind (run row27919Orientation.signs 32 0x53a6a395639596a4965394536453a54365b24372a562a36263526532a291b281532121303210a3b963b964a9b3875287b785a194857382739173975396539453925365b2437263529152ba428132b481b28142518541b3215321213063208120321052878573827321738073925360525032437132717031))).map Grid.toRows)
private def box27919_9_gram17_run0 : Option (Grid 12) := box27919_9_gram17_run0Rows.map Grid.ofRows
private theorem box27919_9_gram17_run0_eq : (box27919_9_gram13_right.bind (run row27919Orientation.signs 32 0x53a6a395639596a4965394536453a54365b24372a562a36263526532a291b281532121303210a3b963b964a9b3875287b785a194857382739173975396539453925365b2437263529152ba428132b481b28142518541b3215321213063208120321052878573827321738073925360525032437132717031)) = box27919_9_gram17_run0 := by decide +kernel

private def box27919_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram17_run0.bind (run row27919Orientation.signs 28 0x53a6a395639596a4965394536453a54365b24372a562a36263526532a291b281532121303210a3b963b964a9b3875287b785a19485738273))).map Grid.toRows)
private def box27919_9_gram17_run32 : Option (Grid 12) := box27919_9_gram17_run32Rows.map Grid.ofRows
private theorem box27919_9_gram17_run32_eq : (box27919_9_gram17_run0.bind (run row27919Orientation.signs 28 0x53a6a395639596a4965394536453a54365b24372a562a36263526532a291b281532121303210a3b963b964a9b3875287b785a19485738273)) = box27919_9_gram17_run32 := by decide +kernel

private theorem box27919_9_gram17_run : box27919_9_gram13_right.bind (run row27919Orientation.signs 60 0x53a6a395639596a4965394536453a54365b24372a562a36263526532a291b281532121303210a3b963b964a9b3875287b785a194857382739173975396539453925365b2437263529152ba428132b481b28142518541b3215321213063208120321052878573827321738073925360525032437132717031) = box27919_9_gram17_run32 :=
  run_from_eq row27919Orientation.signs 32 28 0x53a6a395639596a4965394536453a54365b24372a562a36263526532a291b281532121303210a3b963b964a9b3875287b785a194857382739173975396539453925365b2437263529152ba428132b481b28142518541b3215321213063208120321052878573827321738073925360525032437132717031 box27919_9_gram17_run0_eq (box27919_9_gram17_run32_eq)

def box27919_9_gram17 : Tree 12 := .close 60 0x53a6a395639596a4965394536453a54365b24372a562a36263526532a291b281532121303210a3b963b964a9b3875287b785a194857382739173975396539453925365b2437263529152ba428132b481b28142518541b3215321213063208120321052878573827321738073925360525032437132717031
private theorem box27919_9_gram17_checked : box27919_9_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram17_run (by decide +kernel)

def box27919_9_gram13 : Tree 12 := .split 15 0x63205287857385406052b451854140315321435080735471437152717031 3 7 (57848313489274) box27919_9_gram14 box27919_9_gram17
private theorem box27919_9_gram13_checked : box27919_9_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram13_run box27919_9_gram13_left_eq box27919_9_gram13_right_eq box27919_9_gram14_checked box27919_9_gram17_checked

def box27919_9_gram11 : Tree 12 := .split 9 0x321050212130321082732130321021303271 1 7 (-128290296810874) box27919_9_gram12 box27919_9_gram13
private theorem box27919_9_gram11_checked : box27919_9_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram11_run box27919_9_gram11_left_eq box27919_9_gram11_right_eq box27919_9_gram12_checked box27919_9_gram13_checked

def box27919_9_gram5 : Tree 12 := .split 2 0x43505471 3 7 (46338011280154) box27919_9_gram6 box27919_9_gram11
private theorem box27919_9_gram5_checked : box27919_9_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram5_run box27919_9_gram5_left_eq box27919_9_gram5_right_eq box27919_9_gram6_checked box27919_9_gram11_checked

def box27919_9_gram3 : Tree 12 := .split 0 0x0 1 7 (-141708236249793) box27919_9_gram4 box27919_9_gram5
private theorem box27919_9_gram3_checked : box27919_9_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram3_run box27919_9_gram3_left_eq box27919_9_gram3_right_eq box27919_9_gram4_checked box27919_9_gram5_checked

private def box27919_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_9_gram18_run0 : Option (Grid 12) := box27919_9_gram18_run0Rows.map Grid.ofRows
private theorem box27919_9_gram18_run0_eq : (box27919_9_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_9_gram18_run0 := by decide +kernel

private theorem box27919_9_gram18_run : box27919_9_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_9_gram18_run0 :=
  box27919_9_gram18_run0_eq

def box27919_9_gram18 : Tree 12 := .close 3 0x321021733271
private theorem box27919_9_gram18_checked : box27919_9_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram18_run (by decide +kernel)

def box27919_9_gram2 : Tree 12 := .split 19 0x32102130321097b892b6b175b751502121303210b28771b521b5b175985385b2b78182713271 3 7 (69358615698395) box27919_9_gram3 box27919_9_gram18
theorem box27919_9_gram2_checked : box27919_9_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram2_run box27919_9_gram2_left_eq box27919_9_gram2_right_eq box27919_9_gram3_checked box27919_9_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
