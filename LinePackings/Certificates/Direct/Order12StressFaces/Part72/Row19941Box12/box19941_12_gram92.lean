module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram18_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_12_gram92_run0 : Option (Grid 12) := box19941_12_gram92_run0Rows.map Grid.ofRows
private theorem box19941_12_gram92_run0_eq : (box19941_12_gram18_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_12_gram92_run0 := by decide +kernel

private theorem box19941_12_gram92_run : box19941_12_gram18_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_12_gram92_run0 :=
  box19941_12_gram92_run0_eq

private def box19941_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram92_run0 0 0 3 11 (-136392300865727) false).map Grid.toRows)
private def box19941_12_gram92_left : Option (Grid 12) := box19941_12_gram92_leftRows.map Grid.ofRows
private theorem box19941_12_gram92_left_eq : splitChild? row19941Orientation.signs box19941_12_gram92_run0 0 0 3 11 (-136392300865727) false = box19941_12_gram92_left := by decide +kernel

private def box19941_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram92_run0 0 0 3 11 (-136392300865727) true).map Grid.toRows)
private def box19941_12_gram92_right : Option (Grid 12) := box19941_12_gram92_rightRows.map Grid.ofRows
private theorem box19941_12_gram92_right_eq : splitChild? row19941Orientation.signs box19941_12_gram92_run0 0 0 3 11 (-136392300865727) true = box19941_12_gram92_right := by decide +kernel

private def box19941_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram92_left.bind (run row19941Orientation.signs 14 0xb1a4b174a17474b1b47174bab7a474b1b74174bab74174ba74b1b731))).map Grid.toRows)
private def box19941_12_gram93_run0 : Option (Grid 12) := box19941_12_gram93_run0Rows.map Grid.ofRows
private theorem box19941_12_gram93_run0_eq : (box19941_12_gram92_left.bind (run row19941Orientation.signs 14 0xb1a4b174a17474b1b47174bab7a474b1b74174bab74174ba74b1b731)) = box19941_12_gram93_run0 := by decide +kernel

private theorem box19941_12_gram93_run : box19941_12_gram92_left.bind (run row19941Orientation.signs 14 0xb1a4b174a17474b1b47174bab7a474b1b74174bab74174ba74b1b731) = box19941_12_gram93_run0 :=
  box19941_12_gram93_run0_eq

def box19941_12_gram93 : Tree 12 := .close 14 0xb1a4b174a17474b1b47174bab7a474b1b74174bab74174ba74b1b731
private theorem box19941_12_gram93_checked : box19941_12_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram93_run (by decide +kernel)

private theorem box19941_12_gram94_run : box19941_12_gram92_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram92_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram92_right

private def box19941_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram92_right 0 0 4 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram94_left : Option (Grid 12) := box19941_12_gram94_leftRows.map Grid.ofRows
private theorem box19941_12_gram94_left_eq : splitChild? row19941Orientation.signs box19941_12_gram92_right 0 0 4 11 (89861023753827) false = box19941_12_gram94_left := by decide +kernel

private def box19941_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram92_right 0 0 4 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram94_right : Option (Grid 12) := box19941_12_gram94_rightRows.map Grid.ofRows
private theorem box19941_12_gram94_right_eq : splitChild? row19941Orientation.signs box19941_12_gram92_right 0 0 4 11 (89861023753827) true = box19941_12_gram94_right := by decide +kernel

private theorem box19941_12_gram95_run : box19941_12_gram94_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram94_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram94_left

private def box19941_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram94_left 0 0 1 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram95_left : Option (Grid 12) := box19941_12_gram95_leftRows.map Grid.ofRows
private theorem box19941_12_gram95_left_eq : splitChild? row19941Orientation.signs box19941_12_gram94_left 0 0 1 11 (43329746641927) false = box19941_12_gram95_left := by decide +kernel

private def box19941_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram94_left 0 0 1 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram95_right : Option (Grid 12) := box19941_12_gram95_rightRows.map Grid.ofRows
private theorem box19941_12_gram95_right_eq : splitChild? row19941Orientation.signs box19941_12_gram94_left 0 0 1 11 (43329746641927) true = box19941_12_gram95_right := by decide +kernel

private def box19941_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram95_left.bind (run row19941Orientation.signs 20 0xb073b052653270b1b7a1657143b781b787b371b3b073a5b170b1b7a1a1b474b154b1b251b051b731))).map Grid.toRows)
private def box19941_12_gram96_run0 : Option (Grid 12) := box19941_12_gram96_run0Rows.map Grid.ofRows
private theorem box19941_12_gram96_run0_eq : (box19941_12_gram95_left.bind (run row19941Orientation.signs 20 0xb073b052653270b1b7a1657143b781b787b371b3b073a5b170b1b7a1a1b474b154b1b251b051b731)) = box19941_12_gram96_run0 := by decide +kernel

private theorem box19941_12_gram96_run : box19941_12_gram95_left.bind (run row19941Orientation.signs 20 0xb073b052653270b1b7a1657143b781b787b371b3b073a5b170b1b7a1a1b474b154b1b251b051b731) = box19941_12_gram96_run0 :=
  box19941_12_gram96_run0_eq

private def box19941_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram96_run0 0 0 3 11 (-124759481587752) false).map Grid.toRows)
private def box19941_12_gram96_left : Option (Grid 12) := box19941_12_gram96_leftRows.map Grid.ofRows
private theorem box19941_12_gram96_left_eq : splitChild? row19941Orientation.signs box19941_12_gram96_run0 0 0 3 11 (-124759481587752) false = box19941_12_gram96_left := by decide +kernel

private def box19941_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram96_run0 0 0 3 11 (-124759481587752) true).map Grid.toRows)
private def box19941_12_gram96_right : Option (Grid 12) := box19941_12_gram96_rightRows.map Grid.ofRows
private theorem box19941_12_gram96_right_eq : splitChild? row19941Orientation.signs box19941_12_gram96_run0 0 0 3 11 (-124759481587752) true = box19941_12_gram96_right := by decide +kernel

private def box19941_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram96_left.bind (run row19941Orientation.signs 32 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b143b172b142b140b1b7a1b731b031b21075ba74ba649885b784b754b7a1b786756375a1b487b371b3b173b0736532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b731b031703175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b173b7a1a57175baa1b771b3b731))).map Grid.toRows)
private def box19941_12_gram97_run0 : Option (Grid 12) := box19941_12_gram97_run0Rows.map Grid.ofRows
private theorem box19941_12_gram97_run0_eq : (box19941_12_gram96_left.bind (run row19941Orientation.signs 32 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b143b172b142b140b1b7a1b731b031b21075ba74ba649885b784b754b7a1b786756375a1b487b371b3b173b0736532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b731b031703175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b173b7a1a57175baa1b771b3b731)) = box19941_12_gram97_run0 := by decide +kernel

private def box19941_12_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram97_run0.bind (run row19941Orientation.signs 32 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b143b172b142b140b1b7a1b731b031b21075ba74ba649885b784b754b7a1b786756375a1b487b371b3b173b0736532a5b174b1b7a1b73175ba74ba85b7a1b76375))).map Grid.toRows)
private def box19941_12_gram97_run32 : Option (Grid 12) := box19941_12_gram97_run32Rows.map Grid.ofRows
private theorem box19941_12_gram97_run32_eq : (box19941_12_gram97_run0.bind (run row19941Orientation.signs 32 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b143b172b142b140b1b7a1b731b031b21075ba74ba649885b784b754b7a1b786756375a1b487b371b3b173b0736532a5b174b1b7a1b73175ba74ba85b7a1b76375)) = box19941_12_gram97_run32 := by decide +kernel

private def box19941_12_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram97_run32.bind (run row19941Orientation.signs 32 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b1))).map Grid.toRows)
private def box19941_12_gram97_run64 : Option (Grid 12) := box19941_12_gram97_run64Rows.map Grid.ofRows
private theorem box19941_12_gram97_run64_eq : (box19941_12_gram97_run32.bind (run row19941Orientation.signs 32 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b1)) = box19941_12_gram97_run64 := by decide +kernel

private def box19941_12_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram97_run64.bind (run row19941Orientation.signs 16 0x4362634242b143606340b24032402130649884b7849642768675869487b37253))).map Grid.toRows)
private def box19941_12_gram97_run96 : Option (Grid 12) := box19941_12_gram97_run96Rows.map Grid.ofRows
private theorem box19941_12_gram97_run96_eq : (box19941_12_gram97_run64.bind (run row19941Orientation.signs 16 0x4362634242b143606340b24032402130649884b7849642768675869487b37253)) = box19941_12_gram97_run96 := by decide +kernel

private theorem box19941_12_gram97_run : box19941_12_gram96_left.bind (run row19941Orientation.signs 112 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b143b172b142b140b1b7a1b731b031b21075ba74ba649885b784b754b7a1b786756375a1b487b371b3b173b0736532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b731b031703175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b173b7a1a57175baa1b771b3b731) = box19941_12_gram97_run96 :=
  run_from_eq row19941Orientation.signs 32 80 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b143b172b142b140b1b7a1b731b031b21075ba74ba649885b784b754b7a1b786756375a1b487b371b3b173b0736532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b731b031703175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b173b7a1a57175baa1b771b3b731 box19941_12_gram97_run0_eq (run_from_eq row19941Orientation.signs 32 48 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b143b172b142b140b1b7a1b731b031b21075ba74ba649885b784b754b7a1b786756375a1b487b371b3b173b0736532a5b174b1b7a1b73175ba74ba85b7a1b76375 box19941_12_gram97_run32_eq (run_from_eq row19941Orientation.signs 32 16 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b1 box19941_12_gram97_run64_eq (box19941_12_gram97_run96_eq)))

def box19941_12_gram97 : Tree 12 := .close 112 0x4362634242b143606340b24032402130649884b7849642768675869487b372532153604360526532643274b143b172b1b7a15071324075ba74ba649885b784b7a1b78496427686756375a1b4869487b384b371b3b17364536532a5b174b154b143b172b142b140b1b7a1b731b031b21075ba74ba649885b784b754b7a1b786756375a1b487b371b3b173b0736532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b731b031703175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b173b7a1a57175baa1b771b3b731
private theorem box19941_12_gram97_checked : box19941_12_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram97_run (by decide +kernel)

private def box19941_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram96_right.bind (run row19941Orientation.signs 32 0xb253215350b2b05260526032b67161b021b03210b253215350b2b0526052b67161b021b03210b253215350b2b05260526032b67161b021b03210b253215350b2b652b05260523210b253b67121b0321071b3b07350b2b052b7a121b071b3b073b253b05270b1b7a18031b21081b371b3b073b05270b1b210))).map Grid.toRows)
private def box19941_12_gram98_run0 : Option (Grid 12) := box19941_12_gram98_run0Rows.map Grid.ofRows
private theorem box19941_12_gram98_run0_eq : (box19941_12_gram96_right.bind (run row19941Orientation.signs 32 0xb253215350b2b05260526032b67161b021b03210b253215350b2b0526052b67161b021b03210b253215350b2b05260526032b67161b021b03210b253215350b2b652b05260523210b253b67121b0321071b3b07350b2b052b7a121b071b3b073b253b05270b1b7a18031b21081b371b3b073b05270b1b210)) = box19941_12_gram98_run0 := by decide +kernel

private def box19941_12_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram98_run0.bind (run row19941Orientation.signs 28 0xb253215350b2b05260526032b67161b021b03210b253215350b2b0526052b67161b021b03210b253215350b2b05260526032b67161b021b0))).map Grid.toRows)
private def box19941_12_gram98_run32 : Option (Grid 12) := box19941_12_gram98_run32Rows.map Grid.ofRows
private theorem box19941_12_gram98_run32_eq : (box19941_12_gram98_run0.bind (run row19941Orientation.signs 28 0xb253215350b2b05260526032b67161b021b03210b253215350b2b0526052b67161b021b03210b253215350b2b05260526032b67161b021b0)) = box19941_12_gram98_run32 := by decide +kernel

private theorem box19941_12_gram98_run : box19941_12_gram96_right.bind (run row19941Orientation.signs 60 0xb253215350b2b05260526032b67161b021b03210b253215350b2b0526052b67161b021b03210b253215350b2b05260526032b67161b021b03210b253215350b2b652b05260523210b253b67121b0321071b3b07350b2b052b7a121b071b3b073b253b05270b1b7a18031b21081b371b3b073b05270b1b210) = box19941_12_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xb253215350b2b05260526032b67161b021b03210b253215350b2b0526052b67161b021b03210b253215350b2b05260526032b67161b021b03210b253215350b2b652b05260523210b253b67121b0321071b3b07350b2b052b7a121b071b3b073b253b05270b1b7a18031b21081b371b3b073b05270b1b210 box19941_12_gram98_run0_eq (box19941_12_gram98_run32_eq)

private def box19941_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram98_run32 0 0 4 11 (78228204475852) false).map Grid.toRows)
private def box19941_12_gram98_left : Option (Grid 12) := box19941_12_gram98_leftRows.map Grid.ofRows
private theorem box19941_12_gram98_left_eq : splitChild? row19941Orientation.signs box19941_12_gram98_run32 0 0 4 11 (78228204475852) false = box19941_12_gram98_left := by decide +kernel

private def box19941_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram98_run32 0 0 4 11 (78228204475852) true).map Grid.toRows)
private def box19941_12_gram98_right : Option (Grid 12) := box19941_12_gram98_rightRows.map Grid.ofRows
private theorem box19941_12_gram98_right_eq : splitChild? row19941Orientation.signs box19941_12_gram98_run32 0 0 4 11 (78228204475852) true = box19941_12_gram98_right := by decide +kernel

private def box19941_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram98_left.bind (run row19941Orientation.signs 32 0x2153b652b0526052603263b140b1b67161b021b03210b253215350b2b652b0526052b67161b021b03210b253215350b260526032b6713210b253215350b2b05261b021b03210b2532153b05260526032b67161b021b0321085b7b253215350b2b652321075ba87b371b3b073b7a121b071b3b073a5b170b1b7a1a1b443b1))).map Grid.toRows)
private def box19941_12_gram99_run0 : Option (Grid 12) := box19941_12_gram99_run0Rows.map Grid.ofRows
private theorem box19941_12_gram99_run0_eq : (box19941_12_gram98_left.bind (run row19941Orientation.signs 32 0x2153b652b0526052603263b140b1b67161b021b03210b253215350b2b652b0526052b67161b021b03210b253215350b260526032b6713210b253215350b2b05261b021b03210b2532153b05260526032b67161b021b0321085b7b253215350b2b652321075ba87b371b3b073b7a121b071b3b073a5b170b1b7a1a1b443b1)) = box19941_12_gram99_run0 := by decide +kernel

private def box19941_12_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram99_run0.bind (run row19941Orientation.signs 31 0x2153b652b0526052603263b140b1b67161b021b03210b253215350b2b652b0526052b67161b021b03210b253215350b260526032b6713210b253215350b2))).map Grid.toRows)
private def box19941_12_gram99_run32 : Option (Grid 12) := box19941_12_gram99_run32Rows.map Grid.ofRows
private theorem box19941_12_gram99_run32_eq : (box19941_12_gram99_run0.bind (run row19941Orientation.signs 31 0x2153b652b0526052603263b140b1b67161b021b03210b253215350b2b652b0526052b67161b021b03210b253215350b260526032b6713210b253215350b2)) = box19941_12_gram99_run32 := by decide +kernel

private theorem box19941_12_gram99_run : box19941_12_gram98_left.bind (run row19941Orientation.signs 63 0x2153b652b0526052603263b140b1b67161b021b03210b253215350b2b652b0526052b67161b021b03210b253215350b260526032b6713210b253215350b2b05261b021b03210b2532153b05260526032b67161b021b0321085b7b253215350b2b652321075ba87b371b3b073b7a121b071b3b073a5b170b1b7a1a1b443b1) = box19941_12_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x2153b652b0526052603263b140b1b67161b021b03210b253215350b2b652b0526052b67161b021b03210b253215350b260526032b6713210b253215350b2b05261b021b03210b2532153b05260526032b67161b021b0321085b7b253215350b2b652321075ba87b371b3b073b7a121b071b3b073a5b170b1b7a1a1b443b1 box19941_12_gram99_run0_eq (box19941_12_gram99_run32_eq)

private def box19941_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram99_run32 0 0 1 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram99_left : Option (Grid 12) := box19941_12_gram99_leftRows.map Grid.ofRows
private theorem box19941_12_gram99_left_eq : splitChild? row19941Orientation.signs box19941_12_gram99_run32 0 0 1 11 (31696927363952) false = box19941_12_gram99_left := by decide +kernel

private def box19941_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram99_run32 0 0 1 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram99_right : Option (Grid 12) := box19941_12_gram99_rightRows.map Grid.ofRows
private theorem box19941_12_gram99_right_eq : splitChild? row19941Orientation.signs box19941_12_gram99_run32 0 0 1 11 (31696927363952) true = box19941_12_gram99_right := by decide +kernel

private def box19941_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram99_left.bind (run row19941Orientation.signs 32 0x80766085869487b3653285b163b1b7a18031502161b021b0b640864064303210649863a78675a3b4a1b4869487b384b381b371b360526532603263b143b140b1b671a671b731b031502161b021b064303210))).map Grid.toRows)
private def box19941_12_gram100_run0 : Option (Grid 12) := box19941_12_gram100_run0Rows.map Grid.ofRows
private theorem box19941_12_gram100_run0_eq : (box19941_12_gram99_left.bind (run row19941Orientation.signs 32 0x80766085869487b3653285b163b1b7a18031502161b021b0b640864064303210649863a78675a3b4a1b4869487b384b381b371b360526532603263b143b140b1b671a671b731b031502161b021b064303210)) = box19941_12_gram100_run0 := by decide +kernel

private def box19941_12_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram100_run0.bind (run row19941Orientation.signs 9 0x80766085869487b3653285b163b1b7a18031))).map Grid.toRows)
private def box19941_12_gram100_run32 : Option (Grid 12) := box19941_12_gram100_run32Rows.map Grid.ofRows
private theorem box19941_12_gram100_run32_eq : (box19941_12_gram100_run0.bind (run row19941Orientation.signs 9 0x80766085869487b3653285b163b1b7a18031)) = box19941_12_gram100_run32 := by decide +kernel

private theorem box19941_12_gram100_run : box19941_12_gram99_left.bind (run row19941Orientation.signs 41 0x80766085869487b3653285b163b1b7a18031502161b021b0b640864064303210649863a78675a3b4a1b4869487b384b381b371b360526532603263b143b140b1b671a671b731b031502161b021b064303210) = box19941_12_gram100_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x80766085869487b3653285b163b1b7a18031502161b021b0b640864064303210649863a78675a3b4a1b4869487b384b381b371b360526532603263b143b140b1b671a671b731b031502161b021b064303210 box19941_12_gram100_run0_eq (box19941_12_gram100_run32_eq)

def box19941_12_gram100 : Tree 12 := .close 41 0x80766085869487b3653285b163b1b7a18031502161b021b0b640864064303210649863a78675a3b4a1b4869487b384b381b371b360526532603263b143b140b1b671a671b731b031502161b021b064303210
private theorem box19941_12_gram100_checked : box19941_12_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram99_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram100_run (by decide +kernel)

private def box19941_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram99_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_12_gram101_run0 : Option (Grid 12) := box19941_12_gram101_run0Rows.map Grid.ofRows
private theorem box19941_12_gram101_run0_eq : (box19941_12_gram99_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_12_gram101_run0 := by decide +kernel

private theorem box19941_12_gram101_run : box19941_12_gram99_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_12_gram101_run0 :=
  box19941_12_gram101_run0_eq

def box19941_12_gram101 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_12_gram101_checked : box19941_12_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram99_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram101_run (by decide +kernel)

def box19941_12_gram99 : Tree 12 := .split 63 0x2153b652b0526052603263b140b1b67161b021b03210b253215350b2b652b0526052b67161b021b03210b253215350b260526032b6713210b253215350b2b05261b021b03210b2532153b05260526032b67161b021b0321085b7b253215350b2b652321075ba87b371b3b073b7a121b071b3b073a5b170b1b7a1a1b443b1 1 11 (31696927363952) box19941_12_gram100 box19941_12_gram101
private theorem box19941_12_gram99_checked : box19941_12_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram99_run box19941_12_gram99_left_eq box19941_12_gram99_right_eq box19941_12_gram100_checked box19941_12_gram101_checked

private def box19941_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram98_right.bind (run row19941Orientation.signs 32 0x436063406498849660858675869487b350b26052653240b1b7a16430321075ba649885b786756375869487b371b3b073215350b2b05260526532603270b140b1b7a1a571502121b06430321075ba85b7637575b487b374b371b3b073b2532153b052605265326032a5b174b163b170b140b1b7a161b021b0321075baa5b4a1b484b354b3b253215350b2b652b0526052603243b1b67161b021b03210))).map Grid.toRows)
private def box19941_12_gram102_run0 : Option (Grid 12) := box19941_12_gram102_run0Rows.map Grid.ofRows
private theorem box19941_12_gram102_run0_eq : (box19941_12_gram98_right.bind (run row19941Orientation.signs 32 0x436063406498849660858675869487b350b26052653240b1b7a16430321075ba649885b786756375869487b371b3b073215350b2b05260526532603270b140b1b7a1a571502121b06430321075ba85b7637575b487b374b371b3b073b2532153b052605265326032a5b174b163b170b140b1b7a161b021b0321075baa5b4a1b484b354b3b253215350b2b652b0526052603243b1b67161b021b03210)) = box19941_12_gram102_run0 := by decide +kernel

private def box19941_12_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram102_run0.bind (run row19941Orientation.signs 32 0x436063406498849660858675869487b350b26052653240b1b7a16430321075ba649885b786756375869487b371b3b073215350b2b05260526532603270b140b1b7a1a571502121b06430321075ba85b7637575b487b374b371b3b073))).map Grid.toRows)
private def box19941_12_gram102_run32 : Option (Grid 12) := box19941_12_gram102_run32Rows.map Grid.ofRows
private theorem box19941_12_gram102_run32_eq : (box19941_12_gram102_run0.bind (run row19941Orientation.signs 32 0x436063406498849660858675869487b350b26052653240b1b7a16430321075ba649885b786756375869487b371b3b073215350b2b05260526532603270b140b1b7a1a571502121b06430321075ba85b7637575b487b374b371b3b073)) = box19941_12_gram102_run32 := by decide +kernel

private def box19941_12_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram102_run32.bind (run row19941Orientation.signs 14 0x436063406498849660858675869487b350b26052653240b1b7a16430))).map Grid.toRows)
private def box19941_12_gram102_run64 : Option (Grid 12) := box19941_12_gram102_run64Rows.map Grid.ofRows
private theorem box19941_12_gram102_run64_eq : (box19941_12_gram102_run32.bind (run row19941Orientation.signs 14 0x436063406498849660858675869487b350b26052653240b1b7a16430)) = box19941_12_gram102_run64 := by decide +kernel

private theorem box19941_12_gram102_run : box19941_12_gram98_right.bind (run row19941Orientation.signs 78 0x436063406498849660858675869487b350b26052653240b1b7a16430321075ba649885b786756375869487b371b3b073215350b2b05260526532603270b140b1b7a1a571502121b06430321075ba85b7637575b487b374b371b3b073b2532153b052605265326032a5b174b163b170b140b1b7a161b021b0321075baa5b4a1b484b354b3b253215350b2b652b0526052603243b1b67161b021b03210) = box19941_12_gram102_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x436063406498849660858675869487b350b26052653240b1b7a16430321075ba649885b786756375869487b371b3b073215350b2b05260526532603270b140b1b7a1a571502121b06430321075ba85b7637575b487b374b371b3b073b2532153b052605265326032a5b174b163b170b140b1b7a161b021b0321075baa5b4a1b484b354b3b253215350b2b652b0526052603243b1b67161b021b03210 box19941_12_gram102_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x436063406498849660858675869487b350b26052653240b1b7a16430321075ba649885b786756375869487b371b3b073215350b2b05260526532603270b140b1b7a1a571502121b06430321075ba85b7637575b487b374b371b3b073 box19941_12_gram102_run32_eq (box19941_12_gram102_run64_eq))

def box19941_12_gram102 : Tree 12 := .close 78 0x436063406498849660858675869487b350b26052653240b1b7a16430321075ba649885b786756375869487b371b3b073215350b2b05260526532603270b140b1b7a1a571502121b06430321075ba85b7637575b487b374b371b3b073b2532153b052605265326032a5b174b163b170b140b1b7a161b021b0321075baa5b4a1b484b354b3b253215350b2b652b0526052603243b1b67161b021b03210
private theorem box19941_12_gram102_checked : box19941_12_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram102_run (by decide +kernel)

def box19941_12_gram98 : Tree 12 := .split 60 0xb253215350b2b05260526032b67161b021b03210b253215350b2b0526052b67161b021b03210b253215350b2b05260526032b67161b021b03210b253215350b2b652b05260523210b253b67121b0321071b3b07350b2b052b7a121b071b3b073b253b05270b1b7a18031b21081b371b3b073b05270b1b210 4 11 (78228204475852) box19941_12_gram99 box19941_12_gram102
private theorem box19941_12_gram98_checked : box19941_12_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram98_run box19941_12_gram98_left_eq box19941_12_gram98_right_eq box19941_12_gram99_checked box19941_12_gram102_checked

def box19941_12_gram96 : Tree 12 := .split 20 0xb073b052653270b1b7a1657143b781b787b371b3b073a5b170b1b7a1a1b474b154b1b251b051b731 3 11 (-124759481587752) box19941_12_gram97 box19941_12_gram98
private theorem box19941_12_gram96_checked : box19941_12_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram96_run box19941_12_gram96_left_eq box19941_12_gram96_right_eq box19941_12_gram97_checked box19941_12_gram98_checked

private def box19941_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram95_right.bind (run row19941Orientation.signs 19 0x10b5b17575b471b450b4b073b7a1703175ba70b4b7a474b174ba71baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_12_gram103_run0 : Option (Grid 12) := box19941_12_gram103_run0Rows.map Grid.ofRows
private theorem box19941_12_gram103_run0_eq : (box19941_12_gram95_right.bind (run row19941Orientation.signs 19 0x10b5b17575b471b450b4b073b7a1703175ba70b4b7a474b174ba71baa5b4a1b454b1b051b731)) = box19941_12_gram103_run0 := by decide +kernel

private theorem box19941_12_gram103_run : box19941_12_gram95_right.bind (run row19941Orientation.signs 19 0x10b5b17575b471b450b4b073b7a1703175ba70b4b7a474b174ba71baa5b4a1b454b1b051b731) = box19941_12_gram103_run0 :=
  box19941_12_gram103_run0_eq

def box19941_12_gram103 : Tree 12 := .close 19 0x10b5b17575b471b450b4b073b7a1703175ba70b4b7a474b174ba71baa5b4a1b454b1b051b731
private theorem box19941_12_gram103_checked : box19941_12_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram95_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram103_run (by decide +kernel)

def box19941_12_gram95 : Tree 12 := .split 0 0x0 1 11 (43329746641927) box19941_12_gram96 box19941_12_gram103
private theorem box19941_12_gram95_checked : box19941_12_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram95_run box19941_12_gram95_left_eq box19941_12_gram95_right_eq box19941_12_gram96_checked box19941_12_gram103_checked

private def box19941_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram94_right.bind (run row19941Orientation.signs 16 0xb173b7a16571b27143b7a1b471b3b17374b1b7a1b7a474b1b7a474baa1b474b1))).map Grid.toRows)
private def box19941_12_gram104_run0 : Option (Grid 12) := box19941_12_gram104_run0Rows.map Grid.ofRows
private theorem box19941_12_gram104_run0_eq : (box19941_12_gram94_right.bind (run row19941Orientation.signs 16 0xb173b7a16571b27143b7a1b471b3b17374b1b7a1b7a474b1b7a474baa1b474b1)) = box19941_12_gram104_run0 := by decide +kernel

private theorem box19941_12_gram104_run : box19941_12_gram94_right.bind (run row19941Orientation.signs 16 0xb173b7a16571b27143b7a1b471b3b17374b1b7a1b7a474b1b7a474baa1b474b1) = box19941_12_gram104_run0 :=
  box19941_12_gram104_run0_eq

private def box19941_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram104_run0 0 0 1 11 (34039138102127) false).map Grid.toRows)
private def box19941_12_gram104_left : Option (Grid 12) := box19941_12_gram104_leftRows.map Grid.ofRows
private theorem box19941_12_gram104_left_eq : splitChild? row19941Orientation.signs box19941_12_gram104_run0 0 0 1 11 (34039138102127) false = box19941_12_gram104_left := by decide +kernel

private def box19941_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram104_run0 0 0 1 11 (34039138102127) true).map Grid.toRows)
private def box19941_12_gram104_right : Option (Grid 12) := box19941_12_gram104_rightRows.map Grid.ofRows
private theorem box19941_12_gram104_right_eq : splitChild? row19941Orientation.signs box19941_12_gram104_run0 0 0 1 11 (34039138102127) true = box19941_12_gram104_right := by decide +kernel

private def box19941_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram104_left.bind (run row19941Orientation.signs 32 0x4276637542536052653272b140b1504164306375b0736052653270b140b150416375b073b052653270b140b1b2106375b073b052653270b1b21085b775ba6375b073b052653270b1a571b21075ba84b7637587b371b3b073b052653270b1b7a1a571b21081b7637575b487b371b3b0736532a5b170b1b7a175ba74baa1b4b05274b154b143b1b731))).map Grid.toRows)
private def box19941_12_gram105_run0 : Option (Grid 12) := box19941_12_gram105_run0Rows.map Grid.ofRows
private theorem box19941_12_gram105_run0_eq : (box19941_12_gram104_left.bind (run row19941Orientation.signs 32 0x4276637542536052653272b140b1504164306375b0736052653270b140b150416375b073b052653270b140b1b2106375b073b052653270b1b21085b775ba6375b073b052653270b1a571b21075ba84b7637587b371b3b073b052653270b1b7a1a571b21081b7637575b487b371b3b0736532a5b170b1b7a175ba74baa1b4b05274b154b143b1b731)) = box19941_12_gram105_run0 := by decide +kernel

private def box19941_12_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram105_run0.bind (run row19941Orientation.signs 32 0x4276637542536052653272b140b1504164306375b0736052653270b140b150416375b073b052653270b140b1b2106375b073b052653270b1b21085b775ba6375b073b052653270b1))).map Grid.toRows)
private def box19941_12_gram105_run32 : Option (Grid 12) := box19941_12_gram105_run32Rows.map Grid.ofRows
private theorem box19941_12_gram105_run32_eq : (box19941_12_gram105_run0.bind (run row19941Orientation.signs 32 0x4276637542536052653272b140b1504164306375b0736052653270b140b150416375b073b052653270b140b1b2106375b073b052653270b1b21085b775ba6375b073b052653270b1)) = box19941_12_gram105_run32 := by decide +kernel

private def box19941_12_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram105_run32.bind (run row19941Orientation.signs 4 0x4276637542536052))).map Grid.toRows)
private def box19941_12_gram105_run64 : Option (Grid 12) := box19941_12_gram105_run64Rows.map Grid.ofRows
private theorem box19941_12_gram105_run64_eq : (box19941_12_gram105_run32.bind (run row19941Orientation.signs 4 0x4276637542536052)) = box19941_12_gram105_run64 := by decide +kernel

private theorem box19941_12_gram105_run : box19941_12_gram104_left.bind (run row19941Orientation.signs 68 0x4276637542536052653272b140b1504164306375b0736052653270b140b150416375b073b052653270b140b1b2106375b073b052653270b1b21085b775ba6375b073b052653270b1a571b21075ba84b7637587b371b3b073b052653270b1b7a1a571b21081b7637575b487b371b3b0736532a5b170b1b7a175ba74baa1b4b05274b154b143b1b731) = box19941_12_gram105_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x4276637542536052653272b140b1504164306375b0736052653270b140b150416375b073b052653270b140b1b2106375b073b052653270b1b21085b775ba6375b073b052653270b1a571b21075ba84b7637587b371b3b073b052653270b1b7a1a571b21081b7637575b487b371b3b0736532a5b170b1b7a175ba74baa1b4b05274b154b143b1b731 box19941_12_gram105_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x4276637542536052653272b140b1504164306375b0736052653270b140b150416375b073b052653270b140b1b2106375b073b052653270b1b21085b775ba6375b073b052653270b1 box19941_12_gram105_run32_eq (box19941_12_gram105_run64_eq))

private def box19941_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram105_run64 0 0 3 11 (-124759481587752) false).map Grid.toRows)
private def box19941_12_gram105_left : Option (Grid 12) := box19941_12_gram105_leftRows.map Grid.ofRows
private theorem box19941_12_gram105_left_eq : splitChild? row19941Orientation.signs box19941_12_gram105_run64 0 0 3 11 (-124759481587752) false = box19941_12_gram105_left := by decide +kernel

private def box19941_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram105_run64 0 0 3 11 (-124759481587752) true).map Grid.toRows)
private def box19941_12_gram105_right : Option (Grid 12) := box19941_12_gram105_rightRows.map Grid.ofRows
private theorem box19941_12_gram105_right_eq : splitChild? row19941Orientation.signs box19941_12_gram105_run64 0 0 3 11 (-124759481587752) true = box19941_12_gram105_right := by decide +kernel

private def box19941_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram105_left.bind (run row19941Orientation.signs 11 0x649884b7b4a784968675869487b384b374b143b1b731))).map Grid.toRows)
private def box19941_12_gram106_run0 : Option (Grid 12) := box19941_12_gram106_run0Rows.map Grid.ofRows
private theorem box19941_12_gram106_run0_eq : (box19941_12_gram105_left.bind (run row19941Orientation.signs 11 0x649884b7b4a784968675869487b384b374b143b1b731)) = box19941_12_gram106_run0 := by decide +kernel

private theorem box19941_12_gram106_run : box19941_12_gram105_left.bind (run row19941Orientation.signs 11 0x649884b7b4a784968675869487b384b374b143b1b731) = box19941_12_gram106_run0 :=
  box19941_12_gram106_run0_eq

def box19941_12_gram106 : Tree 12 := .close 11 0x649884b7b4a784968675869487b384b374b143b1b731
private theorem box19941_12_gram106_checked : box19941_12_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram106_run (by decide +kernel)

private def box19941_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram105_right.bind (run row19941Orientation.signs 29 0x91849164615454636453615365436152653221b0634032406498849642768675869487b384b381b372536052653243b140b15041b03132406430))).map Grid.toRows)
private def box19941_12_gram107_run0 : Option (Grid 12) := box19941_12_gram107_run0Rows.map Grid.ofRows
private theorem box19941_12_gram107_run0_eq : (box19941_12_gram105_right.bind (run row19941Orientation.signs 29 0x91849164615454636453615365436152653221b0634032406498849642768675869487b384b381b372536052653243b140b15041b03132406430)) = box19941_12_gram107_run0 := by decide +kernel

private theorem box19941_12_gram107_run : box19941_12_gram105_right.bind (run row19941Orientation.signs 29 0x91849164615454636453615365436152653221b0634032406498849642768675869487b384b381b372536052653243b140b15041b03132406430) = box19941_12_gram107_run0 :=
  box19941_12_gram107_run0_eq

def box19941_12_gram107 : Tree 12 := .close 29 0x91849164615454636453615365436152653221b0634032406498849642768675869487b384b381b372536052653243b140b15041b03132406430
private theorem box19941_12_gram107_checked : box19941_12_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram107_run (by decide +kernel)

def box19941_12_gram105 : Tree 12 := .split 68 0x4276637542536052653272b140b1504164306375b0736052653270b140b150416375b073b052653270b140b1b2106375b073b052653270b1b21085b775ba6375b073b052653270b1a571b21075ba84b7637587b371b3b073b052653270b1b7a1a571b21081b7637575b487b371b3b0736532a5b170b1b7a175ba74baa1b4b05274b154b143b1b731 3 11 (-124759481587752) box19941_12_gram106 box19941_12_gram107
private theorem box19941_12_gram105_checked : box19941_12_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram104_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram105_run box19941_12_gram105_left_eq box19941_12_gram105_right_eq box19941_12_gram106_checked box19941_12_gram107_checked

private def box19941_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram104_right.bind (run row19941Orientation.signs 8 0x71b575b475a471b374b154b1b7a1b731))).map Grid.toRows)
private def box19941_12_gram108_run0 : Option (Grid 12) := box19941_12_gram108_run0Rows.map Grid.ofRows
private theorem box19941_12_gram108_run0_eq : (box19941_12_gram104_right.bind (run row19941Orientation.signs 8 0x71b575b475a471b374b154b1b7a1b731)) = box19941_12_gram108_run0 := by decide +kernel

private theorem box19941_12_gram108_run : box19941_12_gram104_right.bind (run row19941Orientation.signs 8 0x71b575b475a471b374b154b1b7a1b731) = box19941_12_gram108_run0 :=
  box19941_12_gram108_run0_eq

def box19941_12_gram108 : Tree 12 := .close 8 0x71b575b475a471b374b154b1b7a1b731
private theorem box19941_12_gram108_checked : box19941_12_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram108_run (by decide +kernel)

def box19941_12_gram104 : Tree 12 := .split 16 0xb173b7a16571b27143b7a1b471b3b17374b1b7a1b7a474b1b7a474baa1b474b1 1 11 (34039138102127) box19941_12_gram105 box19941_12_gram108
private theorem box19941_12_gram104_checked : box19941_12_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram104_run box19941_12_gram104_left_eq box19941_12_gram104_right_eq box19941_12_gram105_checked box19941_12_gram108_checked

def box19941_12_gram94 : Tree 12 := .split 0 0x0 4 11 (89861023753827) box19941_12_gram95 box19941_12_gram104
private theorem box19941_12_gram94_checked : box19941_12_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram94_run box19941_12_gram94_left_eq box19941_12_gram94_right_eq box19941_12_gram95_checked box19941_12_gram104_checked

def box19941_12_gram92 : Tree 12 := .split 1 0xa1b4 3 11 (-136392300865727) box19941_12_gram93 box19941_12_gram94
theorem box19941_12_gram92_checked : box19941_12_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram92_run box19941_12_gram92_left_eq box19941_12_gram92_right_eq box19941_12_gram93_checked box19941_12_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
