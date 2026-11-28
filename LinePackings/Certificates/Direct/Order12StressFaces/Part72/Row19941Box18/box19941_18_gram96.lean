module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_18_gram96_run : box19941_18_gram10_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram10_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram10_right

private def box19941_18_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram10_right 0 0 1 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram96_left : Option (Grid 12) := box19941_18_gram96_leftRows.map Grid.ofRows
private theorem box19941_18_gram96_left_eq : splitChild? row19941Orientation.signs box19941_18_gram10_right 0 0 1 11 (46314921535971) false = box19941_18_gram96_left := by decide +kernel

private def box19941_18_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram10_right 0 0 1 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram96_right : Option (Grid 12) := box19941_18_gram96_rightRows.map Grid.ofRows
private theorem box19941_18_gram96_right_eq : splitChild? row19941Orientation.signs box19941_18_gram10_right 0 0 1 11 (46314921535971) true = box19941_18_gram96_right := by decide +kernel

private def box19941_18_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram96_left.bind (run row19941Orientation.signs 5 0x74baa1b4b652b251b731))).map Grid.toRows)
private def box19941_18_gram97_run0 : Option (Grid 12) := box19941_18_gram97_run0Rows.map Grid.ofRows
private theorem box19941_18_gram97_run0_eq : (box19941_18_gram96_left.bind (run row19941Orientation.signs 5 0x74baa1b4b652b251b731)) = box19941_18_gram97_run0 := by decide +kernel

private theorem box19941_18_gram97_run : box19941_18_gram96_left.bind (run row19941Orientation.signs 5 0x74baa1b4b652b251b731) = box19941_18_gram97_run0 :=
  box19941_18_gram97_run0_eq

private def box19941_18_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram97_run0 0 0 3 11 (-138304980232202) false).map Grid.toRows)
private def box19941_18_gram97_left : Option (Grid 12) := box19941_18_gram97_leftRows.map Grid.ofRows
private theorem box19941_18_gram97_left_eq : splitChild? row19941Orientation.signs box19941_18_gram97_run0 0 0 3 11 (-138304980232202) false = box19941_18_gram97_left := by decide +kernel

private def box19941_18_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram97_run0 0 0 3 11 (-138304980232202) true).map Grid.toRows)
private def box19941_18_gram97_right : Option (Grid 12) := box19941_18_gram97_rightRows.map Grid.ofRows
private theorem box19941_18_gram97_right_eq : splitChild? row19941Orientation.signs box19941_18_gram97_run0 0 0 3 11 (-138304980232202) true = box19941_18_gram97_right := by decide +kernel

private def box19941_18_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram97_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba74b1b731))).map Grid.toRows)
private def box19941_18_gram98_run0 : Option (Grid 12) := box19941_18_gram98_run0Rows.map Grid.ofRows
private theorem box19941_18_gram98_run0_eq : (box19941_18_gram97_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba74b1b731)) = box19941_18_gram98_run0 := by decide +kernel

private theorem box19941_18_gram98_run : box19941_18_gram97_left.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba74b1b731) = box19941_18_gram98_run0 :=
  box19941_18_gram98_run0_eq

def box19941_18_gram98 : Tree 12 := .close 7 0xb7a474b1b7a1b74174ba74b1b731
private theorem box19941_18_gram98_checked : box19941_18_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram97_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram98_run (by decide +kernel)

private theorem box19941_18_gram99_run : box19941_18_gram97_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram97_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram97_right

private def box19941_18_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram97_right 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram99_left : Option (Grid 12) := box19941_18_gram99_leftRows.map Grid.ofRows
private theorem box19941_18_gram99_left_eq : splitChild? row19941Orientation.signs box19941_18_gram97_right 0 0 4 11 (92309950884086) false = box19941_18_gram99_left := by decide +kernel

private def box19941_18_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram97_right 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram99_right : Option (Grid 12) := box19941_18_gram99_rightRows.map Grid.ofRows
private theorem box19941_18_gram99_right_eq : splitChild? row19941Orientation.signs box19941_18_gram97_right 0 0 4 11 (92309950884086) true = box19941_18_gram99_right := by decide +kernel

private def box19941_18_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram99_left.bind (run row19941Orientation.signs 9 0x43b781b787b3a5b174b1b7a1a1b4b7a474b1))).map Grid.toRows)
private def box19941_18_gram100_run0 : Option (Grid 12) := box19941_18_gram100_run0Rows.map Grid.ofRows
private theorem box19941_18_gram100_run0_eq : (box19941_18_gram99_left.bind (run row19941Orientation.signs 9 0x43b781b787b3a5b174b1b7a1a1b4b7a474b1)) = box19941_18_gram100_run0 := by decide +kernel

private theorem box19941_18_gram100_run : box19941_18_gram99_left.bind (run row19941Orientation.signs 9 0x43b781b787b3a5b174b1b7a1a1b4b7a474b1) = box19941_18_gram100_run0 :=
  box19941_18_gram100_run0_eq

private def box19941_18_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram100_run0 0 0 3 11 (-126806222895173) false).map Grid.toRows)
private def box19941_18_gram100_left : Option (Grid 12) := box19941_18_gram100_leftRows.map Grid.ofRows
private theorem box19941_18_gram100_left_eq : splitChild? row19941Orientation.signs box19941_18_gram100_run0 0 0 3 11 (-126806222895173) false = box19941_18_gram100_left := by decide +kernel

private def box19941_18_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram100_run0 0 0 3 11 (-126806222895173) true).map Grid.toRows)
private def box19941_18_gram100_right : Option (Grid 12) := box19941_18_gram100_rightRows.map Grid.ofRows
private theorem box19941_18_gram100_right_eq : splitChild? row19941Orientation.signs box19941_18_gram100_run0 0 0 3 11 (-126806222895173) true = box19941_18_gram100_right := by decide +kernel

private def box19941_18_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram100_left.bind (run row19941Orientation.signs 32 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a587a1b4a8b371b3b17385b7a3b787b371b3b173b7a1657175baa1b771b3b731))).map Grid.toRows)
private def box19941_18_gram101_run0 : Option (Grid 12) := box19941_18_gram101_run0Rows.map Grid.ofRows
private theorem box19941_18_gram101_run0_eq : (box19941_18_gram100_left.bind (run row19941Orientation.signs 32 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a587a1b4a8b371b3b17385b7a3b787b371b3b173b7a1657175baa1b771b3b731)) = box19941_18_gram101_run0 := by decide +kernel

private def box19941_18_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram101_run0.bind (run row19941Orientation.signs 32 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a175baa1b76375))).map Grid.toRows)
private def box19941_18_gram101_run32 : Option (Grid 12) := box19941_18_gram101_run32Rows.map Grid.ofRows
private theorem box19941_18_gram101_run32_eq : (box19941_18_gram101_run0.bind (run row19941Orientation.signs 32 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a175baa1b76375)) = box19941_18_gram101_run32 := by decide +kernel

private def box19941_18_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram101_run32.bind (run row19941Orientation.signs 32 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532))).map Grid.toRows)
private def box19941_18_gram101_run64 : Option (Grid 12) := box19941_18_gram101_run64Rows.map Grid.ofRows
private theorem box19941_18_gram101_run64_eq : (box19941_18_gram101_run32.bind (run row19941Orientation.signs 32 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532)) = box19941_18_gram101_run64 := by decide +kernel

private def box19941_18_gram101_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram101_run64.bind (run row19941Orientation.signs 3 0x75ba74ba85b7))).map Grid.toRows)
private def box19941_18_gram101_run96 : Option (Grid 12) := box19941_18_gram101_run96Rows.map Grid.ofRows
private theorem box19941_18_gram101_run96_eq : (box19941_18_gram101_run64.bind (run row19941Orientation.signs 3 0x75ba74ba85b7)) = box19941_18_gram101_run96 := by decide +kernel

private theorem box19941_18_gram101_run : box19941_18_gram100_left.bind (run row19941Orientation.signs 99 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a587a1b4a8b371b3b17385b7a3b787b371b3b173b7a1657175baa1b771b3b731) = box19941_18_gram101_run96 :=
  run_from_eq row19941Orientation.signs 32 67 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a587a1b4a8b371b3b17385b7a3b787b371b3b173b7a1657175baa1b771b3b731 box19941_18_gram101_run0_eq (run_from_eq row19941Orientation.signs 32 35 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a175baa1b76375 box19941_18_gram101_run32_eq (run_from_eq row19941Orientation.signs 32 3 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532 box19941_18_gram101_run64_eq (box19941_18_gram101_run96_eq)))

private def box19941_18_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram101_run96 0 0 4 11 (80811193547057) false).map Grid.toRows)
private def box19941_18_gram101_left : Option (Grid 12) := box19941_18_gram101_leftRows.map Grid.ofRows
private theorem box19941_18_gram101_left_eq : splitChild? row19941Orientation.signs box19941_18_gram101_run96 0 0 4 11 (80811193547057) false = box19941_18_gram101_left := by decide +kernel

private def box19941_18_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram101_run96 0 0 4 11 (80811193547057) true).map Grid.toRows)
private def box19941_18_gram101_right : Option (Grid 12) := box19941_18_gram101_rightRows.map Grid.ofRows
private theorem box19941_18_gram101_right_eq : splitChild? row19941Orientation.signs box19941_18_gram101_run96 0 0 4 11 (80811193547057) true = box19941_18_gram101_right := by decide +kernel

private def box19941_18_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram101_left.bind (run row19941Orientation.signs 32 0x643063b8b698649884b743b784968675637575b48694b974976487b360436052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b173b07361526532a5b174b164b143b1b7a1b671b731))).map Grid.toRows)
private def box19941_18_gram102_run0 : Option (Grid 12) := box19941_18_gram102_run0Rows.map Grid.ofRows
private theorem box19941_18_gram102_run0_eq : (box19941_18_gram101_left.bind (run row19941Orientation.signs 32 0x643063b8b698649884b743b784968675637575b48694b974976487b360436052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b173b07361526532a5b174b164b143b1b7a1b671b731)) = box19941_18_gram102_run0 := by decide +kernel

private def box19941_18_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram102_run0.bind (run row19941Orientation.signs 21 0x643063b8b698649884b743b784968675637575b48694b974976487b360436052653274b164b154b143b1))).map Grid.toRows)
private def box19941_18_gram102_run32 : Option (Grid 12) := box19941_18_gram102_run32Rows.map Grid.ofRows
private theorem box19941_18_gram102_run32_eq : (box19941_18_gram102_run0.bind (run row19941Orientation.signs 21 0x643063b8b698649884b743b784968675637575b48694b974976487b360436052653274b164b154b143b1)) = box19941_18_gram102_run32 := by decide +kernel

private theorem box19941_18_gram102_run : box19941_18_gram101_left.bind (run row19941Orientation.signs 53 0x643063b8b698649884b743b784968675637575b48694b974976487b360436052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b173b07361526532a5b174b164b143b1b7a1b671b731) = box19941_18_gram102_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x643063b8b698649884b743b784968675637575b48694b974976487b360436052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b173b07361526532a5b174b164b143b1b7a1b671b731 box19941_18_gram102_run0_eq (box19941_18_gram102_run32_eq)

def box19941_18_gram102 : Tree 12 := .close 53 0x643063b8b698649884b743b784968675637575b48694b974976487b360436052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b754b7867563756175a1b471b4b7a4869487b384b3b173b07361526532a5b174b164b143b1b7a1b671b731
private theorem box19941_18_gram102_checked : box19941_18_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram102_run (by decide +kernel)

private def box19941_18_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram101_right.bind (run row19941Orientation.signs 7 0xa74174ba71baa1b7a1b4b7a474b1))).map Grid.toRows)
private def box19941_18_gram103_run0 : Option (Grid 12) := box19941_18_gram103_run0Rows.map Grid.ofRows
private theorem box19941_18_gram103_run0_eq : (box19941_18_gram101_right.bind (run row19941Orientation.signs 7 0xa74174ba71baa1b7a1b4b7a474b1)) = box19941_18_gram103_run0 := by decide +kernel

private theorem box19941_18_gram103_run : box19941_18_gram101_right.bind (run row19941Orientation.signs 7 0xa74174ba71baa1b7a1b4b7a474b1) = box19941_18_gram103_run0 :=
  box19941_18_gram103_run0_eq

def box19941_18_gram103 : Tree 12 := .close 7 0xa74174ba71baa1b7a1b4b7a474b1
private theorem box19941_18_gram103_checked : box19941_18_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram103_run (by decide +kernel)

def box19941_18_gram101 : Tree 12 := .split 99 0x75ba74ba85b784b7a1b763756175a1b487b371b3b17361526532a5b174b1b7a1b73175ba74baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532a5b1b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a587a1b4a8b371b3b17385b7a3b787b371b3b173b7a1657175baa1b771b3b731 4 11 (80811193547057) box19941_18_gram102 box19941_18_gram103
private theorem box19941_18_gram101_checked : box19941_18_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram100_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram101_run box19941_18_gram101_left_eq box19941_18_gram101_right_eq box19941_18_gram102_checked box19941_18_gram103_checked

private def box19941_18_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram100_right.bind (run row19941Orientation.signs 2 0x71b3b052))).map Grid.toRows)
private def box19941_18_gram104_run0 : Option (Grid 12) := box19941_18_gram104_run0Rows.map Grid.ofRows
private theorem box19941_18_gram104_run0_eq : (box19941_18_gram100_right.bind (run row19941Orientation.signs 2 0x71b3b052)) = box19941_18_gram104_run0 := by decide +kernel

private theorem box19941_18_gram104_run : box19941_18_gram100_right.bind (run row19941Orientation.signs 2 0x71b3b052) = box19941_18_gram104_run0 :=
  box19941_18_gram104_run0_eq

private def box19941_18_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram104_run0 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram104_left : Option (Grid 12) := box19941_18_gram104_leftRows.map Grid.ofRows
private theorem box19941_18_gram104_left_eq : splitChild? row19941Orientation.signs box19941_18_gram104_run0 0 0 1 11 (34816164198942) false = box19941_18_gram104_left := by decide +kernel

private def box19941_18_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram104_run0 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram104_right : Option (Grid 12) := box19941_18_gram104_rightRows.map Grid.ofRows
private theorem box19941_18_gram104_right_eq : splitChild? row19941Orientation.signs box19941_18_gram104_run0 0 0 1 11 (34816164198942) true = box19941_18_gram104_right := by decide +kernel

private def box19941_18_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram104_left.bind (run row19941Orientation.signs 32 0x63752153653260326375653232106375653240b121b06375b0526532b210321063752153b052653232106375653275ba637521536532b7a121b0b210321075ba637587b371b32153b0526532b7a121b06320b210321075ba71b3b05260526532a5b185b1b7a16571504121b06320b210a1b481b3605254b143b150b140b1b731b031))).map Grid.toRows)
private def box19941_18_gram105_run0 : Option (Grid 12) := box19941_18_gram105_run0Rows.map Grid.ofRows
private theorem box19941_18_gram105_run0_eq : (box19941_18_gram104_left.bind (run row19941Orientation.signs 32 0x63752153653260326375653232106375653240b121b06375b0526532b210321063752153b052653232106375653275ba637521536532b7a121b0b210321075ba637587b371b32153b0526532b7a121b06320b210321075ba71b3b05260526532a5b185b1b7a16571504121b06320b210a1b481b3605254b143b150b140b1b731b031)) = box19941_18_gram105_run0 := by decide +kernel

private def box19941_18_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram105_run0.bind (run row19941Orientation.signs 32 0x63752153653260326375653232106375653240b121b06375b0526532b210321063752153b052653232106375653275ba637521536532b7a121b0b210321075ba6375))).map Grid.toRows)
private def box19941_18_gram105_run32 : Option (Grid 12) := box19941_18_gram105_run32Rows.map Grid.ofRows
private theorem box19941_18_gram105_run32_eq : (box19941_18_gram105_run0.bind (run row19941Orientation.signs 32 0x63752153653260326375653232106375653240b121b06375b0526532b210321063752153b052653232106375653275ba637521536532b7a121b0b210321075ba6375)) = box19941_18_gram105_run32 := by decide +kernel

private def box19941_18_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram105_run32.bind (run row19941Orientation.signs 1 0x6375))).map Grid.toRows)
private def box19941_18_gram105_run64 : Option (Grid 12) := box19941_18_gram105_run64Rows.map Grid.ofRows
private theorem box19941_18_gram105_run64_eq : (box19941_18_gram105_run32.bind (run row19941Orientation.signs 1 0x6375)) = box19941_18_gram105_run64 := by decide +kernel

private theorem box19941_18_gram105_run : box19941_18_gram104_left.bind (run row19941Orientation.signs 65 0x63752153653260326375653232106375653240b121b06375b0526532b210321063752153b052653232106375653275ba637521536532b7a121b0b210321075ba637587b371b32153b0526532b7a121b06320b210321075ba71b3b05260526532a5b185b1b7a16571504121b06320b210a1b481b3605254b143b150b140b1b731b031) = box19941_18_gram105_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x63752153653260326375653232106375653240b121b06375b0526532b210321063752153b052653232106375653275ba637521536532b7a121b0b210321075ba637587b371b32153b0526532b7a121b06320b210321075ba71b3b05260526532a5b185b1b7a16571504121b06320b210a1b481b3605254b143b150b140b1b731b031 box19941_18_gram105_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x63752153653260326375653232106375653240b121b06375b0526532b210321063752153b052653232106375653275ba637521536532b7a121b0b210321075ba6375 box19941_18_gram105_run32_eq (box19941_18_gram105_run64_eq))

private def box19941_18_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram105_run64 0 0 4 11 (80811193547057) false).map Grid.toRows)
private def box19941_18_gram105_left : Option (Grid 12) := box19941_18_gram105_leftRows.map Grid.ofRows
private theorem box19941_18_gram105_left_eq : splitChild? row19941Orientation.signs box19941_18_gram105_run64 0 0 4 11 (80811193547057) false = box19941_18_gram105_left := by decide +kernel

private def box19941_18_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram105_run64 0 0 4 11 (80811193547057) true).map Grid.toRows)
private def box19941_18_gram105_right : Option (Grid 12) := box19941_18_gram105_rightRows.map Grid.ofRows
private theorem box19941_18_gram105_right_eq : splitChild? row19941Orientation.signs box19941_18_gram105_run64 0 0 4 11 (80811193547057) true = box19941_18_gram105_right := by decide +kernel

private def box19941_18_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram105_left.bind (run row19941Orientation.signs 26 0x84608640649884968675869487b3b7a1643075ba64988675869487b371b360526532a5b140b1b7a150416430a1b484b354b143b1))).map Grid.toRows)
private def box19941_18_gram106_run0 : Option (Grid 12) := box19941_18_gram106_run0Rows.map Grid.ofRows
private theorem box19941_18_gram106_run0_eq : (box19941_18_gram105_left.bind (run row19941Orientation.signs 26 0x84608640649884968675869487b3b7a1643075ba64988675869487b371b360526532a5b140b1b7a150416430a1b484b354b143b1)) = box19941_18_gram106_run0 := by decide +kernel

private theorem box19941_18_gram106_run : box19941_18_gram105_left.bind (run row19941Orientation.signs 26 0x84608640649884968675869487b3b7a1643075ba64988675869487b371b360526532a5b140b1b7a150416430a1b484b354b143b1) = box19941_18_gram106_run0 :=
  box19941_18_gram106_run0_eq

def box19941_18_gram106 : Tree 12 := .close 26 0x84608640649884968675869487b3b7a1643075ba64988675869487b371b360526532a5b140b1b7a150416430a1b484b354b143b1
private theorem box19941_18_gram106_checked : box19941_18_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram105_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram106_run (by decide +kernel)

private def box19941_18_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram105_right.bind (run row19941Orientation.signs 32 0x849684768675869487b36532b7a1643075ba649885b78675637575b4869487b371b3605265326032a5b174b140b1b7a150416430321074ba649886756375a1b4869484b32153b0526532603254b143b140b16430b2103210))).map Grid.toRows)
private def box19941_18_gram107_run0 : Option (Grid 12) := box19941_18_gram107_run0Rows.map Grid.ofRows
private theorem box19941_18_gram107_run0_eq : (box19941_18_gram105_right.bind (run row19941Orientation.signs 32 0x849684768675869487b36532b7a1643075ba649885b78675637575b4869487b371b3605265326032a5b174b140b1b7a150416430321074ba649886756375a1b4869484b32153b0526532603254b143b140b16430b2103210)) = box19941_18_gram107_run0 := by decide +kernel

private def box19941_18_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram107_run0.bind (run row19941Orientation.signs 12 0x849684768675869487b36532b7a1643075ba649885b78675))).map Grid.toRows)
private def box19941_18_gram107_run32 : Option (Grid 12) := box19941_18_gram107_run32Rows.map Grid.ofRows
private theorem box19941_18_gram107_run32_eq : (box19941_18_gram107_run0.bind (run row19941Orientation.signs 12 0x849684768675869487b36532b7a1643075ba649885b78675)) = box19941_18_gram107_run32 := by decide +kernel

private theorem box19941_18_gram107_run : box19941_18_gram105_right.bind (run row19941Orientation.signs 44 0x849684768675869487b36532b7a1643075ba649885b78675637575b4869487b371b3605265326032a5b174b140b1b7a150416430321074ba649886756375a1b4869484b32153b0526532603254b143b140b16430b2103210) = box19941_18_gram107_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x849684768675869487b36532b7a1643075ba649885b78675637575b4869487b371b3605265326032a5b174b140b1b7a150416430321074ba649886756375a1b4869484b32153b0526532603254b143b140b16430b2103210 box19941_18_gram107_run0_eq (box19941_18_gram107_run32_eq)

def box19941_18_gram107 : Tree 12 := .close 44 0x849684768675869487b36532b7a1643075ba649885b78675637575b4869487b371b3605265326032a5b174b140b1b7a150416430321074ba649886756375a1b4869484b32153b0526532603254b143b140b16430b2103210
private theorem box19941_18_gram107_checked : box19941_18_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram105_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram107_run (by decide +kernel)

def box19941_18_gram105 : Tree 12 := .split 65 0x63752153653260326375653232106375653240b121b06375b0526532b210321063752153b052653232106375653275ba637521536532b7a121b0b210321075ba637587b371b32153b0526532b7a121b06320b210321075ba71b3b05260526532a5b185b1b7a16571504121b06320b210a1b481b3605254b143b150b140b1b731b031 4 11 (80811193547057) box19941_18_gram106 box19941_18_gram107
private theorem box19941_18_gram105_checked : box19941_18_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram104_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram105_run box19941_18_gram105_left_eq box19941_18_gram105_right_eq box19941_18_gram106_checked box19941_18_gram107_checked

private def box19941_18_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram104_right.bind (run row19941Orientation.signs 32 0x643064988675637587b36052653275b160b150b1b7a1b67184b061b06370b730713075ba85b7617575b4a1b450b487b371b380b370b3b073a5b154b143b170b140b1b7a1b671b051b731b031))).map Grid.toRows)
private def box19941_18_gram108_run0 : Option (Grid 12) := box19941_18_gram108_run0Rows.map Grid.ofRows
private theorem box19941_18_gram108_run0_eq : (box19941_18_gram104_right.bind (run row19941Orientation.signs 32 0x643064988675637587b36052653275b160b150b1b7a1b67184b061b06370b730713075ba85b7617575b4a1b450b487b371b380b370b3b073a5b154b143b170b140b1b7a1b671b051b731b031)) = box19941_18_gram108_run0 := by decide +kernel

private def box19941_18_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram108_run0.bind (run row19941Orientation.signs 6 0x643064988675637587b36052))).map Grid.toRows)
private def box19941_18_gram108_run32 : Option (Grid 12) := box19941_18_gram108_run32Rows.map Grid.ofRows
private theorem box19941_18_gram108_run32_eq : (box19941_18_gram108_run0.bind (run row19941Orientation.signs 6 0x643064988675637587b36052)) = box19941_18_gram108_run32 := by decide +kernel

private theorem box19941_18_gram108_run : box19941_18_gram104_right.bind (run row19941Orientation.signs 38 0x643064988675637587b36052653275b160b150b1b7a1b67184b061b06370b730713075ba85b7617575b4a1b450b487b371b380b370b3b073a5b154b143b170b140b1b7a1b671b051b731b031) = box19941_18_gram108_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x643064988675637587b36052653275b160b150b1b7a1b67184b061b06370b730713075ba85b7617575b4a1b450b487b371b380b370b3b073a5b154b143b170b140b1b7a1b671b051b731b031 box19941_18_gram108_run0_eq (box19941_18_gram108_run32_eq)

def box19941_18_gram108 : Tree 12 := .close 38 0x643064988675637587b36052653275b160b150b1b7a1b67184b061b06370b730713075ba85b7617575b4a1b450b487b371b380b370b3b073a5b154b143b170b140b1b7a1b671b051b731b031
private theorem box19941_18_gram108_checked : box19941_18_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram108_run (by decide +kernel)

def box19941_18_gram104 : Tree 12 := .split 2 0x71b3b052 1 11 (34816164198942) box19941_18_gram105 box19941_18_gram108
private theorem box19941_18_gram104_checked : box19941_18_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram100_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram104_run box19941_18_gram104_left_eq box19941_18_gram104_right_eq box19941_18_gram105_checked box19941_18_gram108_checked

def box19941_18_gram100 : Tree 12 := .split 9 0x43b781b787b3a5b174b1b7a1a1b4b7a474b1 3 11 (-126806222895173) box19941_18_gram101 box19941_18_gram104
private theorem box19941_18_gram100_checked : box19941_18_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram99_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram100_run box19941_18_gram100_left_eq box19941_18_gram100_right_eq box19941_18_gram101_checked box19941_18_gram104_checked

private def box19941_18_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram99_right.bind (run row19941Orientation.signs 10 0x657143b770b475b371b3b07374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_18_gram109_run0 : Option (Grid 12) := box19941_18_gram109_run0Rows.map Grid.ofRows
private theorem box19941_18_gram109_run0_eq : (box19941_18_gram99_right.bind (run row19941Orientation.signs 10 0x657143b770b475b371b3b07374b1b7a174baa1b4)) = box19941_18_gram109_run0 := by decide +kernel

private theorem box19941_18_gram109_run : box19941_18_gram99_right.bind (run row19941Orientation.signs 10 0x657143b770b475b371b3b07374b1b7a174baa1b4) = box19941_18_gram109_run0 :=
  box19941_18_gram109_run0_eq

private def box19941_18_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram109_run0 0 0 3 11 (-126806222895173) false).map Grid.toRows)
private def box19941_18_gram109_left : Option (Grid 12) := box19941_18_gram109_leftRows.map Grid.ofRows
private theorem box19941_18_gram109_left_eq : splitChild? row19941Orientation.signs box19941_18_gram109_run0 0 0 3 11 (-126806222895173) false = box19941_18_gram109_left := by decide +kernel

private def box19941_18_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram109_run0 0 0 3 11 (-126806222895173) true).map Grid.toRows)
private def box19941_18_gram109_right : Option (Grid 12) := box19941_18_gram109_rightRows.map Grid.ofRows
private theorem box19941_18_gram109_right_eq : splitChild? row19941Orientation.signs box19941_18_gram109_run0 0 0 3 11 (-126806222895173) true = box19941_18_gram109_right := by decide +kernel

private def box19941_18_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram109_left.bind (run row19941Orientation.signs 6 0xa74174ba71baa1b774b1b731))).map Grid.toRows)
private def box19941_18_gram110_run0 : Option (Grid 12) := box19941_18_gram110_run0Rows.map Grid.ofRows
private theorem box19941_18_gram110_run0_eq : (box19941_18_gram109_left.bind (run row19941Orientation.signs 6 0xa74174ba71baa1b774b1b731)) = box19941_18_gram110_run0 := by decide +kernel

private theorem box19941_18_gram110_run : box19941_18_gram109_left.bind (run row19941Orientation.signs 6 0xa74174ba71baa1b774b1b731) = box19941_18_gram110_run0 :=
  box19941_18_gram110_run0_eq

def box19941_18_gram110 : Tree 12 := .close 6 0xa74174ba71baa1b774b1b731
private theorem box19941_18_gram110_checked : box19941_18_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram110_run (by decide +kernel)

private def box19941_18_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram109_right.bind (run row19941Orientation.signs 32 0x6375b052653221b0b210321063752153b0526532b2103210637565326375653263756532637560526532504121b0637575b4653240b1321085b754b775b487b371b3b0732153b7a1703121b0b0526370b21054b771b3b073b05274b1b7a17031b21071b3b073))).map Grid.toRows)
private def box19941_18_gram111_run0 : Option (Grid 12) := box19941_18_gram111_run0Rows.map Grid.ofRows
private theorem box19941_18_gram111_run0_eq : (box19941_18_gram109_right.bind (run row19941Orientation.signs 32 0x6375b052653221b0b210321063752153b0526532b2103210637565326375653263756532637560526532504121b0637575b4653240b1321085b754b775b487b371b3b0732153b7a1703121b0b0526370b21054b771b3b073b05274b1b7a17031b21071b3b073)) = box19941_18_gram111_run0 := by decide +kernel

private def box19941_18_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram111_run0.bind (run row19941Orientation.signs 19 0x6375b052653221b0b210321063752153b0526532b21032106375653263756532637565326375))).map Grid.toRows)
private def box19941_18_gram111_run32 : Option (Grid 12) := box19941_18_gram111_run32Rows.map Grid.ofRows
private theorem box19941_18_gram111_run32_eq : (box19941_18_gram111_run0.bind (run row19941Orientation.signs 19 0x6375b052653221b0b210321063752153b0526532b21032106375653263756532637565326375)) = box19941_18_gram111_run32 := by decide +kernel

private theorem box19941_18_gram111_run : box19941_18_gram109_right.bind (run row19941Orientation.signs 51 0x6375b052653221b0b210321063752153b0526532b2103210637565326375653263756532637560526532504121b0637575b4653240b1321085b754b775b487b371b3b0732153b7a1703121b0b0526370b21054b771b3b073b05274b1b7a17031b21071b3b073) = box19941_18_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x6375b052653221b0b210321063752153b0526532b2103210637565326375653263756532637560526532504121b0637575b4653240b1321085b754b775b487b371b3b0732153b7a1703121b0b0526370b21054b771b3b073b05274b1b7a17031b21071b3b073 box19941_18_gram111_run0_eq (box19941_18_gram111_run32_eq)

private def box19941_18_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram111_run32 0 0 4 11 (103808708221115) false).map Grid.toRows)
private def box19941_18_gram111_left : Option (Grid 12) := box19941_18_gram111_leftRows.map Grid.ofRows
private theorem box19941_18_gram111_left_eq : splitChild? row19941Orientation.signs box19941_18_gram111_run32 0 0 4 11 (103808708221115) false = box19941_18_gram111_left := by decide +kernel

private def box19941_18_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram111_run32 0 0 4 11 (103808708221115) true).map Grid.toRows)
private def box19941_18_gram111_right : Option (Grid 12) := box19941_18_gram111_rightRows.map Grid.ofRows
private theorem box19941_18_gram111_right_eq : splitChild? row19941Orientation.signs box19941_18_gram111_run32 0 0 4 11 (103808708221115) true = box19941_18_gram111_right := by decide +kernel

private def box19941_18_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram111_left.bind (run row19941Orientation.signs 32 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4869487b384b381b371b3b1738173b0732153b0526052653274b143b172b142b140b1b7a1537150717251b731703121b0b2103210649885b784b754b78675637575b4a1b4869487b371b3b173b0732153b052653274b1b7a121b06430b2103210649885b754b78675637575b4a1b484b32153b052653274b143b121b0b2103210))).map Grid.toRows)
private def box19941_18_gram112_run0 : Option (Grid 12) := box19941_18_gram112_run0Rows.map Grid.ofRows
private theorem box19941_18_gram112_run0_eq : (box19941_18_gram111_left.bind (run row19941Orientation.signs 32 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4869487b384b381b371b3b1738173b0732153b0526052653274b143b172b142b140b1b7a1537150717251b731703121b0b2103210649885b784b754b78675637575b4a1b4869487b371b3b173b0732153b052653274b1b7a121b06430b2103210649885b754b78675637575b4a1b484b32153b052653274b143b121b0b2103210)) = box19941_18_gram112_run0 := by decide +kernel

private def box19941_18_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram112_run0.bind (run row19941Orientation.signs 32 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4869487b384b381b371b3b1738173b0732153b0526052653274b143b172b142b140b1b7a1537150717251b731703121b0b2103210649885b784b754b786756375))).map Grid.toRows)
private def box19941_18_gram112_run32 : Option (Grid 12) := box19941_18_gram112_run32Rows.map Grid.ofRows
private theorem box19941_18_gram112_run32_eq : (box19941_18_gram112_run0.bind (run row19941Orientation.signs 32 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4869487b384b381b371b3b1738173b0732153b0526052653274b143b172b142b140b1b7a1537150717251b731703121b0b2103210649885b784b754b786756375)) = box19941_18_gram112_run32 := by decide +kernel

private def box19941_18_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram112_run32.bind (run row19941Orientation.signs 32 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4))).map Grid.toRows)
private def box19941_18_gram112_run64 : Option (Grid 12) := box19941_18_gram112_run64Rows.map Grid.ofRows
private theorem box19941_18_gram112_run64_eq : (box19941_18_gram112_run32.bind (run row19941Orientation.signs 32 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4)) = box19941_18_gram112_run64 := by decide +kernel

private def box19941_18_gram112_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram112_run64.bind (run row19941Orientation.signs 1 0x8076))).map Grid.toRows)
private def box19941_18_gram112_run96 : Option (Grid 12) := box19941_18_gram112_run96Rows.map Grid.ofRows
private theorem box19941_18_gram112_run96_eq : (box19941_18_gram112_run64.bind (run row19941Orientation.signs 1 0x8076)) = box19941_18_gram112_run96 := by decide +kernel

private theorem box19941_18_gram112_run : box19941_18_gram111_left.bind (run row19941Orientation.signs 97 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4869487b384b381b371b3b1738173b0732153b0526052653274b143b172b142b140b1b7a1537150717251b731703121b0b2103210649885b784b754b78675637575b4a1b4869487b371b3b173b0732153b052653274b1b7a121b06430b2103210649885b754b78675637575b4a1b484b32153b052653274b143b121b0b2103210) = box19941_18_gram112_run96 :=
  run_from_eq row19941Orientation.signs 32 65 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4869487b384b381b371b3b1738173b0732153b0526052653274b143b172b142b140b1b7a1537150717251b731703121b0b2103210649885b784b754b78675637575b4a1b4869487b371b3b173b0732153b052653274b1b7a121b06430b2103210649885b754b78675637575b4a1b484b32153b052653274b143b121b0b2103210 box19941_18_gram112_run0_eq (run_from_eq row19941Orientation.signs 32 33 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4869487b384b381b371b3b1738173b0732153b0526052653274b143b172b142b140b1b7a1537150717251b731703121b0b2103210649885b784b754b786756375 box19941_18_gram112_run32_eq (run_from_eq row19941Orientation.signs 32 1 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4 box19941_18_gram112_run64_eq (box19941_18_gram112_run96_eq)))

def box19941_18_gram112 : Tree 12 := .close 97 0x80768675876575b4869487b384b354636043536260526532643274b143b142b1b7a153715041b731803121b06340b240324074ba649885b784964276867575b4a1b4869487b384b381b371b3b1738173b0732153b0526052653274b143b172b142b140b1b7a1537150717251b731703121b0b2103210649885b784b754b78675637575b4a1b4869487b371b3b173b0732153b052653274b1b7a121b06430b2103210649885b754b78675637575b4a1b484b32153b052653274b143b121b0b2103210
private theorem box19941_18_gram112_checked : box19941_18_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram111_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram112_run (by decide +kernel)

private def box19941_18_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram111_right.bind (run row19941Orientation.signs 32 0x8576867575b4869487b384b36453653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b173653274b1b7a1643074ba649885b754b78675637575b4a1b484b354b343b140b1))).map Grid.toRows)
private def box19941_18_gram113_run0 : Option (Grid 12) := box19941_18_gram113_run0Rows.map Grid.ofRows
private theorem box19941_18_gram113_run0_eq : (box19941_18_gram111_right.bind (run row19941Orientation.signs 32 0x8576867575b4869487b384b36453653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b173653274b1b7a1643074ba649885b754b78675637575b4a1b484b354b343b140b1)) = box19941_18_gram113_run0 := by decide +kernel

private def box19941_18_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram113_run0.bind (run row19941Orientation.signs 12 0x8576867575b4869487b384b36453653274b143b1b7a15371))).map Grid.toRows)
private def box19941_18_gram113_run32 : Option (Grid 12) := box19941_18_gram113_run32Rows.map Grid.ofRows
private theorem box19941_18_gram113_run32_eq : (box19941_18_gram113_run0.bind (run row19941Orientation.signs 12 0x8576867575b4869487b384b36453653274b143b1b7a15371)) = box19941_18_gram113_run32 := by decide +kernel

private theorem box19941_18_gram113_run : box19941_18_gram111_right.bind (run row19941Orientation.signs 44 0x8576867575b4869487b384b36453653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b173653274b1b7a1643074ba649885b754b78675637575b4a1b484b354b343b140b1) = box19941_18_gram113_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x8576867575b4869487b384b36453653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b173653274b1b7a1643074ba649885b754b78675637575b4a1b484b354b343b140b1 box19941_18_gram113_run0_eq (box19941_18_gram113_run32_eq)

def box19941_18_gram113 : Tree 12 := .close 44 0x8576867575b4869487b384b36453653274b143b1b7a15371b7313240649885b784b754b7427672b542b58675637575b4a1b487b371b3b173653274b1b7a1643074ba649885b754b78675637575b4a1b484b354b343b140b1
private theorem box19941_18_gram113_checked : box19941_18_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram111_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram113_run (by decide +kernel)

def box19941_18_gram111 : Tree 12 := .split 51 0x6375b052653221b0b210321063752153b0526532b2103210637565326375653263756532637560526532504121b0637575b4653240b1321085b754b775b487b371b3b0732153b7a1703121b0b0526370b21054b771b3b073b05274b1b7a17031b21071b3b073 4 11 (103808708221115) box19941_18_gram112 box19941_18_gram113
private theorem box19941_18_gram111_checked : box19941_18_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram109_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram111_run box19941_18_gram111_left_eq box19941_18_gram111_right_eq box19941_18_gram112_checked box19941_18_gram113_checked

def box19941_18_gram109 : Tree 12 := .split 10 0x657143b770b475b371b3b07374b1b7a174baa1b4 3 11 (-126806222895173) box19941_18_gram110 box19941_18_gram111
private theorem box19941_18_gram109_checked : box19941_18_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram99_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram109_run box19941_18_gram109_left_eq box19941_18_gram109_right_eq box19941_18_gram110_checked box19941_18_gram111_checked

def box19941_18_gram99 : Tree 12 := .split 0 0x0 4 11 (92309950884086) box19941_18_gram100 box19941_18_gram109
private theorem box19941_18_gram99_checked : box19941_18_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram99_run box19941_18_gram99_left_eq box19941_18_gram99_right_eq box19941_18_gram100_checked box19941_18_gram109_checked

def box19941_18_gram97 : Tree 12 := .split 5 0x74baa1b4b652b251b731 3 11 (-138304980232202) box19941_18_gram98 box19941_18_gram99
private theorem box19941_18_gram97_checked : box19941_18_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram96_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram97_run box19941_18_gram97_left_eq box19941_18_gram97_right_eq box19941_18_gram98_checked box19941_18_gram99_checked

private def box19941_18_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram96_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_18_gram114_run0 : Option (Grid 12) := box19941_18_gram114_run0Rows.map Grid.ofRows
private theorem box19941_18_gram114_run0_eq : (box19941_18_gram96_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_18_gram114_run0 := by decide +kernel

private theorem box19941_18_gram114_run : box19941_18_gram96_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_18_gram114_run0 :=
  box19941_18_gram114_run0_eq

private def box19941_18_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram114_run0 0 0 3 11 (-138304980232202) false).map Grid.toRows)
private def box19941_18_gram114_left : Option (Grid 12) := box19941_18_gram114_leftRows.map Grid.ofRows
private theorem box19941_18_gram114_left_eq : splitChild? row19941Orientation.signs box19941_18_gram114_run0 0 0 3 11 (-138304980232202) false = box19941_18_gram114_left := by decide +kernel

private def box19941_18_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram114_run0 0 0 3 11 (-138304980232202) true).map Grid.toRows)
private def box19941_18_gram114_right : Option (Grid 12) := box19941_18_gram114_rightRows.map Grid.ofRows
private theorem box19941_18_gram114_right_eq : splitChild? row19941Orientation.signs box19941_18_gram114_run0 0 0 3 11 (-138304980232202) true = box19941_18_gram114_right := by decide +kernel

private def box19941_18_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram114_left.bind (run row19941Orientation.signs 7 0x71b4b7a474b1b471b74174bab731))).map Grid.toRows)
private def box19941_18_gram115_run0 : Option (Grid 12) := box19941_18_gram115_run0Rows.map Grid.ofRows
private theorem box19941_18_gram115_run0_eq : (box19941_18_gram114_left.bind (run row19941Orientation.signs 7 0x71b4b7a474b1b471b74174bab731)) = box19941_18_gram115_run0 := by decide +kernel

private theorem box19941_18_gram115_run : box19941_18_gram114_left.bind (run row19941Orientation.signs 7 0x71b4b7a474b1b471b74174bab731) = box19941_18_gram115_run0 :=
  box19941_18_gram115_run0_eq

def box19941_18_gram115 : Tree 12 := .close 7 0x71b4b7a474b1b471b74174bab731
private theorem box19941_18_gram115_checked : box19941_18_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram114_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram115_run (by decide +kernel)

private theorem box19941_18_gram116_run : box19941_18_gram114_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram114_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram114_right

private def box19941_18_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram114_right 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram116_left : Option (Grid 12) := box19941_18_gram116_leftRows.map Grid.ofRows
private theorem box19941_18_gram116_left_eq : splitChild? row19941Orientation.signs box19941_18_gram114_right 0 0 4 11 (92309950884086) false = box19941_18_gram116_left := by decide +kernel

private def box19941_18_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram114_right 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram116_right : Option (Grid 12) := box19941_18_gram116_rightRows.map Grid.ofRows
private theorem box19941_18_gram116_right_eq : splitChild? row19941Orientation.signs box19941_18_gram114_right 0 0 4 11 (92309950884086) true = box19941_18_gram116_right := by decide +kernel

private def box19941_18_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram116_left.bind (run row19941Orientation.signs 19 0x753175baa5b771b575b4a57474b1b7a175bab7a474b1b7a4a5b174b171baa1b4b7a474b154b1))).map Grid.toRows)
private def box19941_18_gram117_run0 : Option (Grid 12) := box19941_18_gram117_run0Rows.map Grid.ofRows
private theorem box19941_18_gram117_run0_eq : (box19941_18_gram116_left.bind (run row19941Orientation.signs 19 0x753175baa5b771b575b4a57474b1b7a175bab7a474b1b7a4a5b174b171baa1b4b7a474b154b1)) = box19941_18_gram117_run0 := by decide +kernel

private theorem box19941_18_gram117_run : box19941_18_gram116_left.bind (run row19941Orientation.signs 19 0x753175baa5b771b575b4a57474b1b7a175bab7a474b1b7a4a5b174b171baa1b4b7a474b154b1) = box19941_18_gram117_run0 :=
  box19941_18_gram117_run0_eq

def box19941_18_gram117 : Tree 12 := .close 19 0x753175baa5b771b575b4a57474b1b7a175bab7a474b1b7a4a5b174b171baa1b4b7a474b154b1
private theorem box19941_18_gram117_checked : box19941_18_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram117_run (by decide +kernel)

private def box19941_18_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram116_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_18_gram118_run0 : Option (Grid 12) := box19941_18_gram118_run0Rows.map Grid.ofRows
private theorem box19941_18_gram118_run0_eq : (box19941_18_gram116_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1)) = box19941_18_gram118_run0 := by decide +kernel

private theorem box19941_18_gram118_run : box19941_18_gram116_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1) = box19941_18_gram118_run0 :=
  box19941_18_gram118_run0_eq

def box19941_18_gram118 : Tree 12 := .close 5 0x71bab1a7a1b4b7a474b1
private theorem box19941_18_gram118_checked : box19941_18_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram118_run (by decide +kernel)

def box19941_18_gram116 : Tree 12 := .split 0 0x0 4 11 (92309950884086) box19941_18_gram117 box19941_18_gram118
private theorem box19941_18_gram116_checked : box19941_18_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram114_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram116_run box19941_18_gram116_left_eq box19941_18_gram116_right_eq box19941_18_gram117_checked box19941_18_gram118_checked

def box19941_18_gram114 : Tree 12 := .split 2 0x74bab731 3 11 (-138304980232202) box19941_18_gram115 box19941_18_gram116
private theorem box19941_18_gram114_checked : box19941_18_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram114_run box19941_18_gram114_left_eq box19941_18_gram114_right_eq box19941_18_gram115_checked box19941_18_gram116_checked

def box19941_18_gram96 : Tree 12 := .split 0 0x0 1 11 (46314921535971) box19941_18_gram97 box19941_18_gram114
theorem box19941_18_gram96_checked : box19941_18_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram96_run box19941_18_gram96_left_eq box19941_18_gram96_right_eq box19941_18_gram97_checked box19941_18_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
