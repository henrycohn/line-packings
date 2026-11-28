module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_17_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram10_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_17_gram92_run0 : Option (Grid 12) := box19941_17_gram92_run0Rows.map Grid.ofRows
private theorem box19941_17_gram92_run0_eq : (box19941_17_gram10_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_17_gram92_run0 := by decide +kernel

private theorem box19941_17_gram92_run : box19941_17_gram10_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_17_gram92_run0 :=
  box19941_17_gram92_run0_eq

private def box19941_17_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram92_run0 0 0 3 11 (-137985745758452) false).map Grid.toRows)
private def box19941_17_gram92_left : Option (Grid 12) := box19941_17_gram92_leftRows.map Grid.ofRows
private theorem box19941_17_gram92_left_eq : splitChild? row19941Orientation.signs box19941_17_gram92_run0 0 0 3 11 (-137985745758452) false = box19941_17_gram92_left := by decide +kernel

private def box19941_17_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram92_run0 0 0 3 11 (-137985745758452) true).map Grid.toRows)
private def box19941_17_gram92_right : Option (Grid 12) := box19941_17_gram92_rightRows.map Grid.ofRows
private theorem box19941_17_gram92_right_eq : splitChild? row19941Orientation.signs box19941_17_gram92_run0 0 0 3 11 (-137985745758452) true = box19941_17_gram92_right := by decide +kernel

private def box19941_17_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram92_left.bind (run row19941Orientation.signs 16 0xb1a7a1b471b4b7a474b1b471b74174ba71ba74b1b74174bab74174ba74b1b731))).map Grid.toRows)
private def box19941_17_gram93_run0 : Option (Grid 12) := box19941_17_gram93_run0Rows.map Grid.ofRows
private theorem box19941_17_gram93_run0_eq : (box19941_17_gram92_left.bind (run row19941Orientation.signs 16 0xb1a7a1b471b4b7a474b1b471b74174ba71ba74b1b74174bab74174ba74b1b731)) = box19941_17_gram93_run0 := by decide +kernel

private theorem box19941_17_gram93_run : box19941_17_gram92_left.bind (run row19941Orientation.signs 16 0xb1a7a1b471b4b7a474b1b471b74174ba71ba74b1b74174bab74174ba74b1b731) = box19941_17_gram93_run0 :=
  box19941_17_gram93_run0_eq

def box19941_17_gram93 : Tree 12 := .close 16 0xb1a7a1b471b4b7a474b1b471b74174ba71ba74b1b74174bab74174ba74b1b731
private theorem box19941_17_gram93_checked : box19941_17_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram93_run (by decide +kernel)

private theorem box19941_17_gram94_run : box19941_17_gram92_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram92_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram92_right

private def box19941_17_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram92_right 0 0 4 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram94_left : Option (Grid 12) := box19941_17_gram94_leftRows.map Grid.ofRows
private theorem box19941_17_gram94_left_eq : splitChild? row19941Orientation.signs box19941_17_gram92_right 0 0 4 11 (91901038730146) false = box19941_17_gram94_left := by decide +kernel

private def box19941_17_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram92_right 0 0 4 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram94_right : Option (Grid 12) := box19941_17_gram94_rightRows.map Grid.ofRows
private theorem box19941_17_gram94_right_eq : splitChild? row19941Orientation.signs box19941_17_gram92_right 0 0 4 11 (91901038730146) true = box19941_17_gram94_right := by decide +kernel

private theorem box19941_17_gram95_run : box19941_17_gram94_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram94_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram94_left

private def box19941_17_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram94_left 0 0 1 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram95_left : Option (Grid 12) := box19941_17_gram95_leftRows.map Grid.ofRows
private theorem box19941_17_gram95_left_eq : splitChild? row19941Orientation.signs box19941_17_gram94_left 0 0 1 11 (45816331701842) false = box19941_17_gram95_left := by decide +kernel

private def box19941_17_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram94_left 0 0 1 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram95_right : Option (Grid 12) := box19941_17_gram95_rightRows.map Grid.ofRows
private theorem box19941_17_gram95_right_eq : splitChild? row19941Orientation.signs box19941_17_gram94_left 0 0 1 11 (45816331701842) true = box19941_17_gram95_right := by decide +kernel

private def box19941_17_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram95_left.bind (run row19941Orientation.signs 8 0x43b781b787b374b1b7a1a1b4b652b251))).map Grid.toRows)
private def box19941_17_gram96_run0 : Option (Grid 12) := box19941_17_gram96_run0Rows.map Grid.ofRows
private theorem box19941_17_gram96_run0_eq : (box19941_17_gram95_left.bind (run row19941Orientation.signs 8 0x43b781b787b374b1b7a1a1b4b652b251)) = box19941_17_gram96_run0 := by decide +kernel

private theorem box19941_17_gram96_run : box19941_17_gram95_left.bind (run row19941Orientation.signs 8 0x43b781b787b374b1b7a1a1b4b652b251) = box19941_17_gram96_run0 :=
  box19941_17_gram96_run0_eq

private def box19941_17_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram96_run0 0 0 3 11 (-126464569001376) false).map Grid.toRows)
private def box19941_17_gram96_left : Option (Grid 12) := box19941_17_gram96_leftRows.map Grid.ofRows
private theorem box19941_17_gram96_left_eq : splitChild? row19941Orientation.signs box19941_17_gram96_run0 0 0 3 11 (-126464569001376) false = box19941_17_gram96_left := by decide +kernel

private def box19941_17_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram96_run0 0 0 3 11 (-126464569001376) true).map Grid.toRows)
private def box19941_17_gram96_right : Option (Grid 12) := box19941_17_gram96_rightRows.map Grid.ofRows
private theorem box19941_17_gram96_right_eq : splitChild? row19941Orientation.signs box19941_17_gram96_run0 0 0 3 11 (-126464569001376) true = box19941_17_gram96_right := by decide +kernel

private def box19941_17_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram96_left.bind (run row19941Orientation.signs 32 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b1736532b7a175baa1b76375a1b471b3b173b7a1b73175baa1b7a1b471b3b1736532a5b1b7a1b731a1b7a1b471b3b173b7a1b731a1b471b3b173b7a1a1b7a1b471b3b173b7a1657171b3b731))).map Grid.toRows)
private def box19941_17_gram97_run0 : Option (Grid 12) := box19941_17_gram97_run0Rows.map Grid.ofRows
private theorem box19941_17_gram97_run0_eq : (box19941_17_gram96_left.bind (run row19941Orientation.signs 32 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b1736532b7a175baa1b76375a1b471b3b173b7a1b73175baa1b7a1b471b3b1736532a5b1b7a1b731a1b7a1b471b3b173b7a1b731a1b471b3b173b7a1a1b7a1b471b3b173b7a1657171b3b731)) = box19941_17_gram97_run0 := by decide +kernel

private def box19941_17_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram97_run0.bind (run row19941Orientation.signs 32 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b1736532b7a175baa1b76375))).map Grid.toRows)
private def box19941_17_gram97_run32 : Option (Grid 12) := box19941_17_gram97_run32Rows.map Grid.ofRows
private theorem box19941_17_gram97_run32_eq : (box19941_17_gram97_run0.bind (run row19941Orientation.signs 32 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b1736532b7a175baa1b76375)) = box19941_17_gram97_run32 := by decide +kernel

private def box19941_17_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram97_run32.bind (run row19941Orientation.signs 25 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b4))).map Grid.toRows)
private def box19941_17_gram97_run64 : Option (Grid 12) := box19941_17_gram97_run64Rows.map Grid.ofRows
private theorem box19941_17_gram97_run64_eq : (box19941_17_gram97_run32.bind (run row19941Orientation.signs 25 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b4)) = box19941_17_gram97_run64 := by decide +kernel

private theorem box19941_17_gram97_run : box19941_17_gram96_left.bind (run row19941Orientation.signs 89 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b1736532b7a175baa1b76375a1b471b3b173b7a1b73175baa1b7a1b471b3b1736532a5b1b7a1b731a1b7a1b471b3b173b7a1b731a1b471b3b173b7a1a1b7a1b471b3b173b7a1657171b3b731) = box19941_17_gram97_run64 :=
  run_from_eq row19941Orientation.signs 32 57 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b1736532b7a175baa1b76375a1b471b3b173b7a1b73175baa1b7a1b471b3b1736532a5b1b7a1b731a1b7a1b471b3b173b7a1b731a1b471b3b173b7a1a1b7a1b471b3b173b7a1657171b3b731 box19941_17_gram97_run0_eq (run_from_eq row19941Orientation.signs 32 25 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b1736532b7a175baa1b76375 box19941_17_gram97_run32_eq (box19941_17_gram97_run64_eq))

private def box19941_17_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram97_run64 0 0 4 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram97_left : Option (Grid 12) := box19941_17_gram97_leftRows.map Grid.ofRows
private theorem box19941_17_gram97_left_eq : splitChild? row19941Orientation.signs box19941_17_gram97_run64 0 0 4 11 (80379861973070) false = box19941_17_gram97_left := by decide +kernel

private def box19941_17_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram97_run64 0 0 4 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram97_right : Option (Grid 12) := box19941_17_gram97_rightRows.map Grid.ofRows
private theorem box19941_17_gram97_right_eq : splitChild? row19941Orientation.signs box19941_17_gram97_run64 0 0 4 11 (80379861973070) true = box19941_17_gram97_right := by decide +kernel

private def box19941_17_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram97_left.bind (run row19941Orientation.signs 32 0x649884b78496867575b4869487b3653274b164b154b1b7a1b671b73174ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b1736152653274b164b143b1b7a1b671b731))).map Grid.toRows)
private def box19941_17_gram98_run0 : Option (Grid 12) := box19941_17_gram98_run0Rows.map Grid.ofRows
private theorem box19941_17_gram98_run0_eq : (box19941_17_gram97_left.bind (run row19941Orientation.signs 32 0x649884b78496867575b4869487b3653274b164b154b1b7a1b671b73174ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b1736152653274b164b143b1b7a1b671b731)) = box19941_17_gram98_run0 := by decide +kernel

private def box19941_17_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram98_run0.bind (run row19941Orientation.signs 5 0x649884b78496867575b4))).map Grid.toRows)
private def box19941_17_gram98_run32 : Option (Grid 12) := box19941_17_gram98_run32Rows.map Grid.ofRows
private theorem box19941_17_gram98_run32_eq : (box19941_17_gram98_run0.bind (run row19941Orientation.signs 5 0x649884b78496867575b4)) = box19941_17_gram98_run32 := by decide +kernel

private theorem box19941_17_gram98_run : box19941_17_gram97_left.bind (run row19941Orientation.signs 37 0x649884b78496867575b4869487b3653274b164b154b1b7a1b671b73174ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b1736152653274b164b143b1b7a1b671b731) = box19941_17_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x649884b78496867575b4869487b3653274b164b154b1b7a1b671b73174ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b1736152653274b164b143b1b7a1b671b731 box19941_17_gram98_run0_eq (box19941_17_gram98_run32_eq)

def box19941_17_gram98 : Tree 12 := .close 37 0x649884b78496867575b4869487b3653274b164b154b1b7a1b671b73174ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b1736152653274b164b143b1b7a1b671b731
private theorem box19941_17_gram98_checked : box19941_17_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram97_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram98_run (by decide +kernel)

private def box19941_17_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram97_right.bind (run row19941Orientation.signs 7 0xa74174ba71baa1b7a1b4b7a474b1))).map Grid.toRows)
private def box19941_17_gram99_run0 : Option (Grid 12) := box19941_17_gram99_run0Rows.map Grid.ofRows
private theorem box19941_17_gram99_run0_eq : (box19941_17_gram97_right.bind (run row19941Orientation.signs 7 0xa74174ba71baa1b7a1b4b7a474b1)) = box19941_17_gram99_run0 := by decide +kernel

private theorem box19941_17_gram99_run : box19941_17_gram97_right.bind (run row19941Orientation.signs 7 0xa74174ba71baa1b7a1b4b7a474b1) = box19941_17_gram99_run0 :=
  box19941_17_gram99_run0_eq

def box19941_17_gram99 : Tree 12 := .close 7 0xa74174ba71baa1b7a1b4b7a474b1
private theorem box19941_17_gram99_checked : box19941_17_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram97_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram99_run (by decide +kernel)

def box19941_17_gram97 : Tree 12 := .split 89 0x75ba74ba649885b784b7a1b7867563756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74ba85b7a1b76375a1b487b371b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b1736532b7a175baa1b76375a1b471b3b173b7a1b73175baa1b7a1b471b3b1736532a5b1b7a1b731a1b7a1b471b3b173b7a1b731a1b471b3b173b7a1a1b7a1b471b3b173b7a1657171b3b731 4 11 (80379861973070) box19941_17_gram98 box19941_17_gram99
private theorem box19941_17_gram97_checked : box19941_17_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram96_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram97_run box19941_17_gram97_left_eq box19941_17_gram97_right_eq box19941_17_gram98_checked box19941_17_gram99_checked

private def box19941_17_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram96_right.bind (run row19941Orientation.signs 1 0xb052))).map Grid.toRows)
private def box19941_17_gram100_run0 : Option (Grid 12) := box19941_17_gram100_run0Rows.map Grid.ofRows
private theorem box19941_17_gram100_run0_eq : (box19941_17_gram96_right.bind (run row19941Orientation.signs 1 0xb052)) = box19941_17_gram100_run0 := by decide +kernel

private theorem box19941_17_gram100_run : box19941_17_gram96_right.bind (run row19941Orientation.signs 1 0xb052) = box19941_17_gram100_run0 :=
  box19941_17_gram100_run0_eq

private def box19941_17_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram100_run0 0 0 1 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram100_left : Option (Grid 12) := box19941_17_gram100_leftRows.map Grid.ofRows
private theorem box19941_17_gram100_left_eq : splitChild? row19941Orientation.signs box19941_17_gram100_run0 0 0 1 11 (34295154944766) false = box19941_17_gram100_left := by decide +kernel

private def box19941_17_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram100_run0 0 0 1 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram100_right : Option (Grid 12) := box19941_17_gram100_rightRows.map Grid.ofRows
private theorem box19941_17_gram100_right_eq : splitChild? row19941Orientation.signs box19941_17_gram100_run0 0 0 1 11 (34295154944766) true = box19941_17_gram100_right := by decide +kernel

private def box19941_17_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram100_left.bind (run row19941Orientation.signs 32 0x63752153b0526052653240b1502121b032106375b2532153b0526532603232106375b2532153653232106375653221b063752153b05265326375b2536532321075ba637587b371b321536532b7a121b03210637571b365326375b052653275ba637521536532b7a121b06320321075ba71b3b253b05260526532a5b185b1b7a15041803121b06320b210a1b481b371b3605254b143b150b140b1b731b031))).map Grid.toRows)
private def box19941_17_gram101_run0 : Option (Grid 12) := box19941_17_gram101_run0Rows.map Grid.ofRows
private theorem box19941_17_gram101_run0_eq : (box19941_17_gram100_left.bind (run row19941Orientation.signs 32 0x63752153b0526052653240b1502121b032106375b2532153b0526532603232106375b2532153653232106375653221b063752153b05265326375b2536532321075ba637587b371b321536532b7a121b03210637571b365326375b052653275ba637521536532b7a121b06320321075ba71b3b253b05260526532a5b185b1b7a15041803121b06320b210a1b481b371b3605254b143b150b140b1b731b031)) = box19941_17_gram101_run0 := by decide +kernel

private def box19941_17_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram101_run0.bind (run row19941Orientation.signs 32 0x63752153b0526052653240b1502121b032106375b2532153b0526532603232106375b2532153653232106375653221b063752153b05265326375b2536532321075ba637587b371b321536532b7a121b03210637571b365326375b0526532))).map Grid.toRows)
private def box19941_17_gram101_run32 : Option (Grid 12) := box19941_17_gram101_run32Rows.map Grid.ofRows
private theorem box19941_17_gram101_run32_eq : (box19941_17_gram101_run0.bind (run row19941Orientation.signs 32 0x63752153b0526052653240b1502121b032106375b2532153b0526532603232106375b2532153653232106375653221b063752153b05265326375b2536532321075ba637587b371b321536532b7a121b03210637571b365326375b0526532)) = box19941_17_gram101_run32 := by decide +kernel

private def box19941_17_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram101_run32.bind (run row19941Orientation.signs 15 0x63752153b0526052653240b1502121b032106375b2532153b05265326032))).map Grid.toRows)
private def box19941_17_gram101_run64 : Option (Grid 12) := box19941_17_gram101_run64Rows.map Grid.ofRows
private theorem box19941_17_gram101_run64_eq : (box19941_17_gram101_run32.bind (run row19941Orientation.signs 15 0x63752153b0526052653240b1502121b032106375b2532153b05265326032)) = box19941_17_gram101_run64 := by decide +kernel

private theorem box19941_17_gram101_run : box19941_17_gram100_left.bind (run row19941Orientation.signs 79 0x63752153b0526052653240b1502121b032106375b2532153b0526532603232106375b2532153653232106375653221b063752153b05265326375b2536532321075ba637587b371b321536532b7a121b03210637571b365326375b052653275ba637521536532b7a121b06320321075ba71b3b253b05260526532a5b185b1b7a15041803121b06320b210a1b481b371b3605254b143b150b140b1b731b031) = box19941_17_gram101_run64 :=
  run_from_eq row19941Orientation.signs 32 47 0x63752153b0526052653240b1502121b032106375b2532153b0526532603232106375b2532153653232106375653221b063752153b05265326375b2536532321075ba637587b371b321536532b7a121b03210637571b365326375b052653275ba637521536532b7a121b06320321075ba71b3b253b05260526532a5b185b1b7a15041803121b06320b210a1b481b371b3605254b143b150b140b1b731b031 box19941_17_gram101_run0_eq (run_from_eq row19941Orientation.signs 32 15 0x63752153b0526052653240b1502121b032106375b2532153b0526532603232106375b2532153653232106375653221b063752153b05265326375b2536532321075ba637587b371b321536532b7a121b03210637571b365326375b0526532 box19941_17_gram101_run32_eq (box19941_17_gram101_run64_eq))

private def box19941_17_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram101_run64 0 0 4 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram101_left : Option (Grid 12) := box19941_17_gram101_leftRows.map Grid.ofRows
private theorem box19941_17_gram101_left_eq : splitChild? row19941Orientation.signs box19941_17_gram101_run64 0 0 4 11 (80379861973070) false = box19941_17_gram101_left := by decide +kernel

private def box19941_17_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram101_run64 0 0 4 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram101_right : Option (Grid 12) := box19941_17_gram101_rightRows.map Grid.ofRows
private theorem box19941_17_gram101_right_eq : splitChild? row19941Orientation.signs box19941_17_gram101_run64 0 0 4 11 (80379861973070) true = box19941_17_gram101_right := by decide +kernel

private def box19941_17_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram101_left.bind (run row19941Orientation.signs 31 0x846086406430649884968675869487b360526532b7a1504164303210649886756375a1b4869484b3215360526532603254b143b140b1502121b064303210))).map Grid.toRows)
private def box19941_17_gram102_run0 : Option (Grid 12) := box19941_17_gram102_run0Rows.map Grid.ofRows
private theorem box19941_17_gram102_run0_eq : (box19941_17_gram101_left.bind (run row19941Orientation.signs 31 0x846086406430649884968675869487b360526532b7a1504164303210649886756375a1b4869484b3215360526532603254b143b140b1502121b064303210)) = box19941_17_gram102_run0 := by decide +kernel

private theorem box19941_17_gram102_run : box19941_17_gram101_left.bind (run row19941Orientation.signs 31 0x846086406430649884968675869487b360526532b7a1504164303210649886756375a1b4869484b3215360526532603254b143b140b1502121b064303210) = box19941_17_gram102_run0 :=
  box19941_17_gram102_run0_eq

def box19941_17_gram102 : Tree 12 := .close 31 0x846086406430649884968675869487b360526532b7a1504164303210649886756375a1b4869484b3215360526532603254b143b140b1502121b064303210
private theorem box19941_17_gram102_checked : box19941_17_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram102_run (by decide +kernel)

private def box19941_17_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram101_right.bind (run row19941Orientation.signs 32 0x643242b121b04360634032406498849642768675637575b4869487b3b0737253605274b172b142b170b1b7a15041643074ba64988675a1b4869484b343b140b16430))).map Grid.toRows)
private def box19941_17_gram103_run0 : Option (Grid 12) := box19941_17_gram103_run0Rows.map Grid.ofRows
private theorem box19941_17_gram103_run0_eq : (box19941_17_gram101_right.bind (run row19941Orientation.signs 32 0x643242b121b04360634032406498849642768675637575b4869487b3b0737253605274b172b142b170b1b7a15041643074ba64988675a1b4869484b343b140b16430)) = box19941_17_gram103_run0 := by decide +kernel

private def box19941_17_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram103_run0.bind (run row19941Orientation.signs 1 0x6432))).map Grid.toRows)
private def box19941_17_gram103_run32 : Option (Grid 12) := box19941_17_gram103_run32Rows.map Grid.ofRows
private theorem box19941_17_gram103_run32_eq : (box19941_17_gram103_run0.bind (run row19941Orientation.signs 1 0x6432)) = box19941_17_gram103_run32 := by decide +kernel

private theorem box19941_17_gram103_run : box19941_17_gram101_right.bind (run row19941Orientation.signs 33 0x643242b121b04360634032406498849642768675637575b4869487b3b0737253605274b172b142b170b1b7a15041643074ba64988675a1b4869484b343b140b16430) = box19941_17_gram103_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x643242b121b04360634032406498849642768675637575b4869487b3b0737253605274b172b142b170b1b7a15041643074ba64988675a1b4869484b343b140b16430 box19941_17_gram103_run0_eq (box19941_17_gram103_run32_eq)

def box19941_17_gram103 : Tree 12 := .close 33 0x643242b121b04360634032406498849642768675637575b4869487b3b0737253605274b172b142b170b1b7a15041643074ba64988675a1b4869484b343b140b16430
private theorem box19941_17_gram103_checked : box19941_17_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram103_run (by decide +kernel)

def box19941_17_gram101 : Tree 12 := .split 79 0x63752153b0526052653240b1502121b032106375b2532153b0526532603232106375b2532153653232106375653221b063752153b05265326375b2536532321075ba637587b371b321536532b7a121b03210637571b365326375b052653275ba637521536532b7a121b06320321075ba71b3b253b05260526532a5b185b1b7a15041803121b06320b210a1b481b371b3605254b143b150b140b1b731b031 4 11 (80379861973070) box19941_17_gram102 box19941_17_gram103
private theorem box19941_17_gram101_checked : box19941_17_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram100_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram101_run box19941_17_gram101_left_eq box19941_17_gram101_right_eq box19941_17_gram102_checked box19941_17_gram103_checked

private def box19941_17_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram100_right.bind (run row19941Orientation.signs 12 0x10b5b07350b1b7a1b730a1b450b471b354b170b1b051b031))).map Grid.toRows)
private def box19941_17_gram104_run0 : Option (Grid 12) := box19941_17_gram104_run0Rows.map Grid.ofRows
private theorem box19941_17_gram104_run0_eq : (box19941_17_gram100_right.bind (run row19941Orientation.signs 12 0x10b5b07350b1b7a1b730a1b450b471b354b170b1b051b031)) = box19941_17_gram104_run0 := by decide +kernel

private theorem box19941_17_gram104_run : box19941_17_gram100_right.bind (run row19941Orientation.signs 12 0x10b5b07350b1b7a1b730a1b450b471b354b170b1b051b031) = box19941_17_gram104_run0 :=
  box19941_17_gram104_run0_eq

def box19941_17_gram104 : Tree 12 := .close 12 0x10b5b07350b1b7a1b730a1b450b471b354b170b1b051b031
private theorem box19941_17_gram104_checked : box19941_17_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram100_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram104_run (by decide +kernel)

def box19941_17_gram100 : Tree 12 := .split 1 0xb052 1 11 (34295154944766) box19941_17_gram101 box19941_17_gram104
private theorem box19941_17_gram100_checked : box19941_17_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram100_run box19941_17_gram100_left_eq box19941_17_gram100_right_eq box19941_17_gram101_checked box19941_17_gram104_checked

def box19941_17_gram96 : Tree 12 := .split 8 0x43b781b787b374b1b7a1a1b4b652b251 3 11 (-126464569001376) box19941_17_gram97 box19941_17_gram100
private theorem box19941_17_gram96_checked : box19941_17_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram96_run box19941_17_gram96_left_eq box19941_17_gram96_right_eq box19941_17_gram97_checked box19941_17_gram100_checked

private def box19941_17_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram95_right.bind (run row19941Orientation.signs 15 0x753171b575b475a474b1b7a1b7a474b1b7a474b174ba71baa1b454b1b731))).map Grid.toRows)
private def box19941_17_gram105_run0 : Option (Grid 12) := box19941_17_gram105_run0Rows.map Grid.ofRows
private theorem box19941_17_gram105_run0_eq : (box19941_17_gram95_right.bind (run row19941Orientation.signs 15 0x753171b575b475a474b1b7a1b7a474b1b7a474b174ba71baa1b454b1b731)) = box19941_17_gram105_run0 := by decide +kernel

private theorem box19941_17_gram105_run : box19941_17_gram95_right.bind (run row19941Orientation.signs 15 0x753171b575b475a474b1b7a1b7a474b1b7a474b174ba71baa1b454b1b731) = box19941_17_gram105_run0 :=
  box19941_17_gram105_run0_eq

def box19941_17_gram105 : Tree 12 := .close 15 0x753171b575b475a474b1b7a1b7a474b1b7a474b174ba71baa1b454b1b731
private theorem box19941_17_gram105_checked : box19941_17_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram95_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram105_run (by decide +kernel)

def box19941_17_gram95 : Tree 12 := .split 0 0x0 1 11 (45816331701842) box19941_17_gram96 box19941_17_gram105
private theorem box19941_17_gram95_checked : box19941_17_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram95_run box19941_17_gram95_left_eq box19941_17_gram95_right_eq box19941_17_gram96_checked box19941_17_gram105_checked

private def box19941_17_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram94_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_17_gram106_run0 : Option (Grid 12) := box19941_17_gram106_run0Rows.map Grid.ofRows
private theorem box19941_17_gram106_run0_eq : (box19941_17_gram94_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_17_gram106_run0 := by decide +kernel

private theorem box19941_17_gram106_run : box19941_17_gram94_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_17_gram106_run0 :=
  box19941_17_gram106_run0_eq

private def box19941_17_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram106_run0 0 0 1 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram106_left : Option (Grid 12) := box19941_17_gram106_leftRows.map Grid.ofRows
private theorem box19941_17_gram106_left_eq : splitChild? row19941Orientation.signs box19941_17_gram106_run0 0 0 1 11 (45816331701842) false = box19941_17_gram106_left := by decide +kernel

private def box19941_17_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram106_run0 0 0 1 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram106_right : Option (Grid 12) := box19941_17_gram106_rightRows.map Grid.ofRows
private theorem box19941_17_gram106_right_eq : splitChild? row19941Orientation.signs box19941_17_gram106_run0 0 0 1 11 (45816331701842) true = box19941_17_gram106_right := by decide +kernel

private def box19941_17_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram106_left.bind (run row19941Orientation.signs 22 0xb7a1a571703175b471b374b1b7a171b3a5b1b7a175ba74ba43b7a5b4a1b470b474b154b1b7a1b251b051b731))).map Grid.toRows)
private def box19941_17_gram107_run0 : Option (Grid 12) := box19941_17_gram107_run0Rows.map Grid.ofRows
private theorem box19941_17_gram107_run0_eq : (box19941_17_gram106_left.bind (run row19941Orientation.signs 22 0xb7a1a571703175b471b374b1b7a171b3a5b1b7a175ba74ba43b7a5b4a1b470b474b154b1b7a1b251b051b731)) = box19941_17_gram107_run0 := by decide +kernel

private theorem box19941_17_gram107_run : box19941_17_gram106_left.bind (run row19941Orientation.signs 22 0xb7a1a571703175b471b374b1b7a171b3a5b1b7a175ba74ba43b7a5b4a1b470b474b154b1b7a1b251b051b731) = box19941_17_gram107_run0 :=
  box19941_17_gram107_run0_eq

private def box19941_17_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram107_run0 0 0 3 11 (-126464569001376) false).map Grid.toRows)
private def box19941_17_gram107_left : Option (Grid 12) := box19941_17_gram107_leftRows.map Grid.ofRows
private theorem box19941_17_gram107_left_eq : splitChild? row19941Orientation.signs box19941_17_gram107_run0 0 0 3 11 (-126464569001376) false = box19941_17_gram107_left := by decide +kernel

private def box19941_17_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram107_run0 0 0 3 11 (-126464569001376) true).map Grid.toRows)
private def box19941_17_gram107_right : Option (Grid 12) := box19941_17_gram107_rightRows.map Grid.ofRows
private theorem box19941_17_gram107_right_eq : splitChild? row19941Orientation.signs box19941_17_gram107_run0 0 0 3 11 (-126464569001376) true = box19941_17_gram107_right := by decide +kernel

private def box19941_17_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram107_left.bind (run row19941Orientation.signs 8 0x754175ba74ba54b7b4a775b474b1b731))).map Grid.toRows)
private def box19941_17_gram108_run0 : Option (Grid 12) := box19941_17_gram108_run0Rows.map Grid.ofRows
private theorem box19941_17_gram108_run0_eq : (box19941_17_gram107_left.bind (run row19941Orientation.signs 8 0x754175ba74ba54b7b4a775b474b1b731)) = box19941_17_gram108_run0 := by decide +kernel

private theorem box19941_17_gram108_run : box19941_17_gram107_left.bind (run row19941Orientation.signs 8 0x754175ba74ba54b7b4a775b474b1b731) = box19941_17_gram108_run0 :=
  box19941_17_gram108_run0_eq

def box19941_17_gram108 : Tree 12 := .close 8 0x754175ba74ba54b7b4a775b474b1b731
private theorem box19941_17_gram108_checked : box19941_17_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram107_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram108_run (by decide +kernel)

private def box19941_17_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram107_right.bind (run row19941Orientation.signs 23 0x637565326375b0526532637565326375605265326320b21085b775b487b371b36052b7a1504154b740b171b3b073))).map Grid.toRows)
private def box19941_17_gram109_run0 : Option (Grid 12) := box19941_17_gram109_run0Rows.map Grid.ofRows
private theorem box19941_17_gram109_run0_eq : (box19941_17_gram107_right.bind (run row19941Orientation.signs 23 0x637565326375b0526532637565326375605265326320b21085b775b487b371b36052b7a1504154b740b171b3b073)) = box19941_17_gram109_run0 := by decide +kernel

private theorem box19941_17_gram109_run : box19941_17_gram107_right.bind (run row19941Orientation.signs 23 0x637565326375b0526532637565326375605265326320b21085b775b487b371b36052b7a1504154b740b171b3b073) = box19941_17_gram109_run0 :=
  box19941_17_gram109_run0_eq

private def box19941_17_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram109_run0 0 0 4 11 (103422215487222) false).map Grid.toRows)
private def box19941_17_gram109_left : Option (Grid 12) := box19941_17_gram109_leftRows.map Grid.ofRows
private theorem box19941_17_gram109_left_eq : splitChild? row19941Orientation.signs box19941_17_gram109_run0 0 0 4 11 (103422215487222) false = box19941_17_gram109_left := by decide +kernel

private def box19941_17_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram109_run0 0 0 4 11 (103422215487222) true).map Grid.toRows)
private def box19941_17_gram109_right : Option (Grid 12) := box19941_17_gram109_rightRows.map Grid.ofRows
private theorem box19941_17_gram109_right_eq : splitChild? row19941Orientation.signs box19941_17_gram109_run0 0 0 4 11 (103422215487222) true = box19941_17_gram109_right := by decide +kernel

private def box19941_17_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram109_left.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b073b0526052653274b143b172b142b140b1b7a150717251b731703121b0b210649885b784b754b78675637575b4a1b4869487b371b3b173b073b052653274b170b1b7a16430b2103210649885b754b78675637575b4a1b484b3653274b143b121b0))).map Grid.toRows)
private def box19941_17_gram110_run0 : Option (Grid 12) := box19941_17_gram110_run0Rows.map Grid.ofRows
private theorem box19941_17_gram110_run0_eq : (box19941_17_gram109_left.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b073b0526052653274b143b172b142b140b1b7a150717251b731703121b0b210649885b784b754b78675637575b4a1b4869487b371b3b173b073b052653274b170b1b7a16430b2103210649885b754b78675637575b4a1b484b3653274b143b121b0)) = box19941_17_gram110_run0 := by decide +kernel

private def box19941_17_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram110_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b073b0526052653274b143b172b142b140b1b7a150717251b731703121b0b2106498))).map Grid.toRows)
private def box19941_17_gram110_run32 : Option (Grid 12) := box19941_17_gram110_run32Rows.map Grid.ofRows
private theorem box19941_17_gram110_run32_eq : (box19941_17_gram110_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b073b0526052653274b143b172b142b140b1b7a150717251b731703121b0b2106498)) = box19941_17_gram110_run32 := by decide +kernel

private def box19941_17_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram110_run32.bind (run row19941Orientation.signs 1 0x6432))).map Grid.toRows)
private def box19941_17_gram110_run64 : Option (Grid 12) := box19941_17_gram110_run64Rows.map Grid.ofRows
private theorem box19941_17_gram110_run64_eq : (box19941_17_gram110_run32.bind (run row19941Orientation.signs 1 0x6432)) = box19941_17_gram110_run64 := by decide +kernel

private theorem box19941_17_gram110_run : box19941_17_gram109_left.bind (run row19941Orientation.signs 65 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b073b0526052653274b143b172b142b140b1b7a150717251b731703121b0b210649885b784b754b78675637575b4a1b4869487b371b3b173b073b052653274b170b1b7a16430b2103210649885b754b78675637575b4a1b484b3653274b143b121b0) = box19941_17_gram110_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b073b0526052653274b143b172b142b140b1b7a150717251b731703121b0b210649885b784b754b78675637575b4a1b4869487b371b3b173b073b052653274b170b1b7a16430b2103210649885b754b78675637575b4a1b484b3653274b143b121b0 box19941_17_gram110_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b073b0526052653274b143b172b142b140b1b7a150717251b731703121b0b2106498 box19941_17_gram110_run32_eq (box19941_17_gram110_run64_eq))

def box19941_17_gram110 : Tree 12 := .close 65 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b073b0526052653274b143b172b142b140b1b7a150717251b731703121b0b210649885b784b754b78675637575b4a1b4869487b371b3b173b073b052653274b170b1b7a16430b2103210649885b754b78675637575b4a1b484b3653274b143b121b0
private theorem box19941_17_gram110_checked : box19941_17_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram110_run (by decide +kernel)

private def box19941_17_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram109_right.bind (run row19941Orientation.signs 32 0x876575b4869487b3845364535362653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b1737253653274b1b7a153716430321074ba649885b78675637575b4a1b484b354b3653274b143b140b121b0))).map Grid.toRows)
private def box19941_17_gram111_run0 : Option (Grid 12) := box19941_17_gram111_run0Rows.map Grid.ofRows
private theorem box19941_17_gram111_run0_eq : (box19941_17_gram109_right.bind (run row19941Orientation.signs 32 0x876575b4869487b3845364535362653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b1737253653274b1b7a153716430321074ba649885b78675637575b4a1b484b354b3653274b143b140b121b0)) = box19941_17_gram111_run0 := by decide +kernel

private def box19941_17_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram111_run0.bind (run row19941Orientation.signs 17 0x876575b4869487b3845364535362653274b143b1b7a15371b7313240649885b784b7))).map Grid.toRows)
private def box19941_17_gram111_run32 : Option (Grid 12) := box19941_17_gram111_run32Rows.map Grid.ofRows
private theorem box19941_17_gram111_run32_eq : (box19941_17_gram111_run0.bind (run row19941Orientation.signs 17 0x876575b4869487b3845364535362653274b143b1b7a15371b7313240649885b784b7)) = box19941_17_gram111_run32 := by decide +kernel

private theorem box19941_17_gram111_run : box19941_17_gram109_right.bind (run row19941Orientation.signs 49 0x876575b4869487b3845364535362653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b1737253653274b1b7a153716430321074ba649885b78675637575b4a1b484b354b3653274b143b140b121b0) = box19941_17_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x876575b4869487b3845364535362653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b1737253653274b1b7a153716430321074ba649885b78675637575b4a1b484b354b3653274b143b140b121b0 box19941_17_gram111_run0_eq (box19941_17_gram111_run32_eq)

def box19941_17_gram111 : Tree 12 := .close 49 0x876575b4869487b3845364535362653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b1737253653274b1b7a153716430321074ba649885b78675637575b4a1b484b354b3653274b143b140b121b0
private theorem box19941_17_gram111_checked : box19941_17_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram111_run (by decide +kernel)

def box19941_17_gram109 : Tree 12 := .split 23 0x637565326375b0526532637565326375605265326320b21085b775b487b371b36052b7a1504154b740b171b3b073 4 11 (103422215487222) box19941_17_gram110 box19941_17_gram111
private theorem box19941_17_gram109_checked : box19941_17_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram107_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram109_run box19941_17_gram109_left_eq box19941_17_gram109_right_eq box19941_17_gram110_checked box19941_17_gram111_checked

def box19941_17_gram107 : Tree 12 := .split 22 0xb7a1a571703175b471b374b1b7a171b3a5b1b7a175ba74ba43b7a5b4a1b470b474b154b1b7a1b251b051b731 3 11 (-126464569001376) box19941_17_gram108 box19941_17_gram109
private theorem box19941_17_gram107_checked : box19941_17_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram106_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram107_run box19941_17_gram107_left_eq box19941_17_gram107_right_eq box19941_17_gram108_checked box19941_17_gram109_checked

private def box19941_17_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram106_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731))).map Grid.toRows)
private def box19941_17_gram112_run0 : Option (Grid 12) := box19941_17_gram112_run0Rows.map Grid.ofRows
private theorem box19941_17_gram112_run0_eq : (box19941_17_gram106_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731)) = box19941_17_gram112_run0 := by decide +kernel

private theorem box19941_17_gram112_run : box19941_17_gram106_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731) = box19941_17_gram112_run0 :=
  box19941_17_gram112_run0_eq

def box19941_17_gram112 : Tree 12 := .close 6 0x71bab1a7a1b4b7a474b1b731
private theorem box19941_17_gram112_checked : box19941_17_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram112_run (by decide +kernel)

def box19941_17_gram106 : Tree 12 := .split 2 0x74baa1b4 1 11 (45816331701842) box19941_17_gram107 box19941_17_gram112
private theorem box19941_17_gram106_checked : box19941_17_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram94_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram106_run box19941_17_gram106_left_eq box19941_17_gram106_right_eq box19941_17_gram107_checked box19941_17_gram112_checked

def box19941_17_gram94 : Tree 12 := .split 0 0x0 4 11 (91901038730146) box19941_17_gram95 box19941_17_gram106
private theorem box19941_17_gram94_checked : box19941_17_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram94_run box19941_17_gram94_left_eq box19941_17_gram94_right_eq box19941_17_gram95_checked box19941_17_gram106_checked

def box19941_17_gram92 : Tree 12 := .split 1 0xa1b4 3 11 (-137985745758452) box19941_17_gram93 box19941_17_gram94
theorem box19941_17_gram92_checked : box19941_17_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram92_run box19941_17_gram92_left_eq box19941_17_gram92_right_eq box19941_17_gram93_checked box19941_17_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
