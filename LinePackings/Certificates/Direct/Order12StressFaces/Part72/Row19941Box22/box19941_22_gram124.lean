module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_22_gram124_run : box19941_22_gram122_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram122_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram122_right

private def box19941_22_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram122_right 0 0 4 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram124_left : Option (Grid 12) := box19941_22_gram124_leftRows.map Grid.ofRows
private theorem box19941_22_gram124_left_eq : splitChild? row19941Orientation.signs box19941_22_gram122_right 0 0 4 11 (93948630028776) false = box19941_22_gram124_left := by decide +kernel

private def box19941_22_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram122_right 0 0 4 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram124_right : Option (Grid 12) := box19941_22_gram124_rightRows.map Grid.ofRows
private theorem box19941_22_gram124_right_eq : splitChild? row19941Orientation.signs box19941_22_gram122_right 0 0 4 11 (93948630028776) true = box19941_22_gram124_right := by decide +kernel

private theorem box19941_22_gram125_run : box19941_22_gram124_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram124_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram124_left

private def box19941_22_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram124_left 0 0 1 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram125_left : Option (Grid 12) := box19941_22_gram125_leftRows.map Grid.ofRows
private theorem box19941_22_gram125_left_eq : splitChild? row19941Orientation.signs box19941_22_gram124_left 0 0 1 11 (48313523612990) false = box19941_22_gram125_left := by decide +kernel

private def box19941_22_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram124_left 0 0 1 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram125_right : Option (Grid 12) := box19941_22_gram125_rightRows.map Grid.ofRows
private theorem box19941_22_gram125_right_eq : splitChild? row19941Orientation.signs box19941_22_gram124_left 0 0 1 11 (48313523612990) true = box19941_22_gram125_right := by decide +kernel

private def box19941_22_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram125_left.bind (run row19941Orientation.signs 6 0x42b5a1b4b652b052b251b731))).map Grid.toRows)
private def box19941_22_gram126_run0 : Option (Grid 12) := box19941_22_gram126_run0Rows.map Grid.ofRows
private theorem box19941_22_gram126_run0_eq : (box19941_22_gram125_left.bind (run row19941Orientation.signs 6 0x42b5a1b4b652b052b251b731)) = box19941_22_gram126_run0 := by decide +kernel

private theorem box19941_22_gram126_run : box19941_22_gram125_left.bind (run row19941Orientation.signs 6 0x42b5a1b4b652b052b251b731) = box19941_22_gram126_run0 :=
  box19941_22_gram126_run0_eq

private def box19941_22_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram126_run0 0 0 3 11 (-128174959840616) false).map Grid.toRows)
private def box19941_22_gram126_left : Option (Grid 12) := box19941_22_gram126_leftRows.map Grid.ofRows
private theorem box19941_22_gram126_left_eq : splitChild? row19941Orientation.signs box19941_22_gram126_run0 0 0 3 11 (-128174959840616) false = box19941_22_gram126_left := by decide +kernel

private def box19941_22_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram126_run0 0 0 3 11 (-128174959840616) true).map Grid.toRows)
private def box19941_22_gram126_right : Option (Grid 12) := box19941_22_gram126_rightRows.map Grid.ofRows
private theorem box19941_22_gram126_right_eq : splitChild? row19941Orientation.signs box19941_22_gram126_run0 0 0 3 11 (-128174959840616) true = box19941_22_gram126_right := by decide +kernel

private def box19941_22_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram126_left.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4b173b7a175ba74baa1b7a587a1b471b4a8b3b173b7a1b731a8b0a1b7a1b471b4b173653274b163b1a0b1b7a1b671b73161b075ba85b7a3b7a1b7a0876175a1b471b487b3b173b0736532a5b174b1b7a1b6716571703161b0a1b7617575b471b4b67475b3b07385b174b170b1b7a1b031b7a4b671657174ba71ba81b374b1b731))).map Grid.toRows)
private def box19941_22_gram127_run0 : Option (Grid 12) := box19941_22_gram127_run0Rows.map Grid.ofRows
private theorem box19941_22_gram127_run0_eq : (box19941_22_gram126_left.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4b173b7a175ba74baa1b7a587a1b471b4a8b3b173b7a1b731a8b0a1b7a1b471b4b173653274b163b1a0b1b7a1b671b73161b075ba85b7a3b7a1b7a0876175a1b471b487b3b173b0736532a5b174b1b7a1b6716571703161b0a1b7617575b471b4b67475b3b07385b174b170b1b7a1b031b7a4b671657174ba71ba81b374b1b731)) = box19941_22_gram127_run0 := by decide +kernel

private def box19941_22_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram127_run0.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4b173b7a175ba74baa1b7a587a1b471b4a8b3b173b7a1b731a8b0a1b7a1b471b4b173653274b163b1a0b1b7a1b671b73161b075ba85b7a3b7a1b7a0876175a1b4))).map Grid.toRows)
private def box19941_22_gram127_run32 : Option (Grid 12) := box19941_22_gram127_run32Rows.map Grid.ofRows
private theorem box19941_22_gram127_run32_eq : (box19941_22_gram127_run0.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4b173b7a175ba74baa1b7a587a1b471b4a8b3b173b7a1b731a8b0a1b7a1b471b4b173653274b163b1a0b1b7a1b671b73161b075ba85b7a3b7a1b7a0876175a1b4)) = box19941_22_gram127_run32 := by decide +kernel

private def box19941_22_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram127_run32.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4))).map Grid.toRows)
private def box19941_22_gram127_run64 : Option (Grid 12) := box19941_22_gram127_run64Rows.map Grid.ofRows
private theorem box19941_22_gram127_run64_eq : (box19941_22_gram127_run32.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4)) = box19941_22_gram127_run64 := by decide +kernel

private def box19941_22_gram127_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram127_run64.bind (run row19941Orientation.signs 25 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b4))).map Grid.toRows)
private def box19941_22_gram127_run96 : Option (Grid 12) := box19941_22_gram127_run96Rows.map Grid.ofRows
private theorem box19941_22_gram127_run96_eq : (box19941_22_gram127_run64.bind (run row19941Orientation.signs 25 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b4)) = box19941_22_gram127_run96 := by decide +kernel

private theorem box19941_22_gram127_run : box19941_22_gram126_left.bind (run row19941Orientation.signs 121 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4b173b7a175ba74baa1b7a587a1b471b4a8b3b173b7a1b731a8b0a1b7a1b471b4b173653274b163b1a0b1b7a1b671b73161b075ba85b7a3b7a1b7a0876175a1b471b487b3b173b0736532a5b174b1b7a1b6716571703161b0a1b7617575b471b4b67475b3b07385b174b170b1b7a1b031b7a4b671657174ba71ba81b374b1b731) = box19941_22_gram127_run96 :=
  run_from_eq row19941Orientation.signs 32 89 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4b173b7a175ba74baa1b7a587a1b471b4a8b3b173b7a1b731a8b0a1b7a1b471b4b173653274b163b1a0b1b7a1b671b73161b075ba85b7a3b7a1b7a0876175a1b471b487b3b173b0736532a5b174b1b7a1b6716571703161b0a1b7617575b471b4b67475b3b07385b174b170b1b7a1b031b7a4b671657174ba71ba81b374b1b731 box19941_22_gram127_run0_eq (run_from_eq row19941Orientation.signs 32 57 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4b173b7a175ba74baa1b7a587a1b471b4a8b3b173b7a1b731a8b0a1b7a1b471b4b173653274b163b1a0b1b7a1b671b73161b075ba85b7a3b7a1b7a0876175a1b4 box19941_22_gram127_run32_eq (run_from_eq row19941Orientation.signs 32 25 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4 box19941_22_gram127_run64_eq (box19941_22_gram127_run96_eq)))

private def box19941_22_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram127_run96 0 0 4 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram127_left : Option (Grid 12) := box19941_22_gram127_leftRows.map Grid.ofRows
private theorem box19941_22_gram127_left_eq : splitChild? row19941Orientation.signs box19941_22_gram127_run96 0 0 4 11 (82539853424829) false = box19941_22_gram127_left := by decide +kernel

private def box19941_22_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram127_run96 0 0 4 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram127_right : Option (Grid 12) := box19941_22_gram127_rightRows.map Grid.ofRows
private theorem box19941_22_gram127_right_eq : splitChild? row19941Orientation.signs box19941_22_gram127_run96 0 0 4 11 (82539853424829) true = box19941_22_gram127_right := by decide +kernel

private def box19941_22_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram127_left.bind (run row19941Orientation.signs 32 0x6340649884b743b78496867575b4869487b36052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b7867563756175a1b471b4869487b3b173b07361526532a5b174b164b1b7a1b671b73184b075ba74ba85b784b763756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031))).map Grid.toRows)
private def box19941_22_gram128_run0 : Option (Grid 12) := box19941_22_gram128_run0Rows.map Grid.ofRows
private theorem box19941_22_gram128_run0_eq : (box19941_22_gram127_left.bind (run row19941Orientation.signs 32 0x6340649884b743b78496867575b4869487b36052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b7867563756175a1b471b4869487b3b173b07361526532a5b174b164b1b7a1b671b73184b075ba74ba85b784b763756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031)) = box19941_22_gram128_run0 := by decide +kernel

private def box19941_22_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram128_run0.bind (run row19941Orientation.signs 32 0x6340649884b743b78496867575b4869487b36052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b7867563756175a1b471b48694))).map Grid.toRows)
private def box19941_22_gram128_run32 : Option (Grid 12) := box19941_22_gram128_run32Rows.map Grid.ofRows
private theorem box19941_22_gram128_run32_eq : (box19941_22_gram128_run0.bind (run row19941Orientation.signs 32 0x6340649884b743b78496867575b4869487b36052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b7867563756175a1b471b48694)) = box19941_22_gram128_run32 := by decide +kernel

private theorem box19941_22_gram128_run : box19941_22_gram127_left.bind (run row19941Orientation.signs 64 0x6340649884b743b78496867575b4869487b36052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b7867563756175a1b471b4869487b3b173b07361526532a5b174b164b1b7a1b671b73184b075ba74ba85b784b763756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031) = box19941_22_gram128_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x6340649884b743b78496867575b4869487b36052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b7867563756175a1b471b4869487b3b173b07361526532a5b174b164b1b7a1b671b73184b075ba74ba85b784b763756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031 box19941_22_gram128_run0_eq (box19941_22_gram128_run32_eq)

def box19941_22_gram128 : Tree 12 := .close 64 0x6340649884b743b78496867575b4869487b36052653274b164b154b143b140b1b7a1b6715071b731b03175ba74ba649885b784b7867563756175a1b471b4869487b3b173b07361526532a5b174b164b1b7a1b671b73184b075ba74ba85b784b763756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031
private theorem box19941_22_gram128_checked : box19941_22_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram127_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram128_run (by decide +kernel)

private def box19941_22_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram127_right.bind (run row19941Orientation.signs 2 0xb74174ba))).map Grid.toRows)
private def box19941_22_gram129_run0 : Option (Grid 12) := box19941_22_gram129_run0Rows.map Grid.ofRows
private theorem box19941_22_gram129_run0_eq : (box19941_22_gram127_right.bind (run row19941Orientation.signs 2 0xb74174ba)) = box19941_22_gram129_run0 := by decide +kernel

private theorem box19941_22_gram129_run : box19941_22_gram127_right.bind (run row19941Orientation.signs 2 0xb74174ba) = box19941_22_gram129_run0 :=
  box19941_22_gram129_run0_eq

def box19941_22_gram129 : Tree 12 := .close 2 0xb74174ba
private theorem box19941_22_gram129_checked : box19941_22_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram129_run (by decide +kernel)

def box19941_22_gram127 : Tree 12 := .split 121 0x75ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b1738173653274b1b7a1a1b76375a1b471b487b3b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b73175ba74baa1b76375a1b471b4b173653274b1b7a1b7316375a1b471b4b173b7a175ba74baa1b7a587a1b471b4a8b3b173b7a1b731a8b0a1b7a1b471b4b173653274b163b1a0b1b7a1b671b73161b075ba85b7a3b7a1b7a0876175a1b471b487b3b173b0736532a5b174b1b7a1b6716571703161b0a1b7617575b471b4b67475b3b07385b174b170b1b7a1b031b7a4b671657174ba71ba81b374b1b731 4 11 (82539853424829) box19941_22_gram128 box19941_22_gram129
private theorem box19941_22_gram127_checked : box19941_22_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram126_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram127_run box19941_22_gram127_left_eq box19941_22_gram127_right_eq box19941_22_gram128_checked box19941_22_gram129_checked

private def box19941_22_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram126_right.bind (run row19941Orientation.signs 3 0x43b081b0b031))).map Grid.toRows)
private def box19941_22_gram130_run0 : Option (Grid 12) := box19941_22_gram130_run0Rows.map Grid.ofRows
private theorem box19941_22_gram130_run0_eq : (box19941_22_gram126_right.bind (run row19941Orientation.signs 3 0x43b081b0b031)) = box19941_22_gram130_run0 := by decide +kernel

private theorem box19941_22_gram130_run : box19941_22_gram126_right.bind (run row19941Orientation.signs 3 0x43b081b0b031) = box19941_22_gram130_run0 :=
  box19941_22_gram130_run0_eq

private def box19941_22_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram130_run0 0 0 4 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram130_left : Option (Grid 12) := box19941_22_gram130_leftRows.map Grid.ofRows
private theorem box19941_22_gram130_left_eq : splitChild? row19941Orientation.signs box19941_22_gram130_run0 0 0 4 11 (82539853424829) false = box19941_22_gram130_left := by decide +kernel

private def box19941_22_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram130_run0 0 0 4 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram130_right : Option (Grid 12) := box19941_22_gram130_rightRows.map Grid.ofRows
private theorem box19941_22_gram130_right_eq : splitChild? row19941Orientation.signs box19941_22_gram130_run0 0 0 4 11 (82539853424829) true = box19941_22_gram130_right := by decide +kernel

private def box19941_22_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram130_left.bind (run row19941Orientation.signs 14 0x6532b7a1657163206120605250b471b3b07370b1b7a14051a1b454b1))).map Grid.toRows)
private def box19941_22_gram131_run0 : Option (Grid 12) := box19941_22_gram131_run0Rows.map Grid.ofRows
private theorem box19941_22_gram131_run0_eq : (box19941_22_gram130_left.bind (run row19941Orientation.signs 14 0x6532b7a1657163206120605250b471b3b07370b1b7a14051a1b454b1)) = box19941_22_gram131_run0 := by decide +kernel

private theorem box19941_22_gram131_run : box19941_22_gram130_left.bind (run row19941Orientation.signs 14 0x6532b7a1657163206120605250b471b3b07370b1b7a14051a1b454b1) = box19941_22_gram131_run0 :=
  box19941_22_gram131_run0_eq

private def box19941_22_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram131_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram131_left : Option (Grid 12) := box19941_22_gram131_leftRows.map Grid.ofRows
private theorem box19941_22_gram131_left_eq : splitChild? row19941Orientation.signs box19941_22_gram131_run0 0 0 1 11 (36904747009044) false = box19941_22_gram131_left := by decide +kernel

private def box19941_22_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram131_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram131_right : Option (Grid 12) := box19941_22_gram131_rightRows.map Grid.ofRows
private theorem box19941_22_gram131_right_eq : splitChild? row19941Orientation.signs box19941_22_gram131_run0 0 0 1 11 (36904747009044) true = box19941_22_gram131_right := by decide +kernel

private def box19941_22_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram131_left.bind (run row19941Orientation.signs 32 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b03240643075bab675637561756052653260b140b1b7a1b671504161b0324075ba6375617571b3b0734253653263b140b1b7a1b67161b075ba617571b3b073b652605265326032a5b185b170b1b7a1b6715041803161b032406320b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210))).map Grid.toRows)
private def box19941_22_gram132_run0 : Option (Grid 12) := box19941_22_gram132_run0Rows.map Grid.ofRows
private theorem box19941_22_gram132_run0_eq : (box19941_22_gram131_left.bind (run row19941Orientation.signs 32 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b03240643075bab675637561756052653260b140b1b7a1b671504161b0324075ba6375617571b3b0734253653263b140b1b7a1b67161b075ba617571b3b073b652605265326032a5b185b170b1b7a1b6715041803161b032406320b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210)) = box19941_22_gram132_run0 := by decide +kernel

private def box19941_22_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram132_run0.bind (run row19941Orientation.signs 32 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b03240643075bab675637561756052653260b140b1b7a1b671504161b0324075ba6375617571b3b0734253653263b140b1b7a1b67161b075ba617571b3b073b652))).map Grid.toRows)
private def box19941_22_gram132_run32 : Option (Grid 12) := box19941_22_gram132_run32Rows.map Grid.ofRows
private theorem box19941_22_gram132_run32_eq : (box19941_22_gram132_run0.bind (run row19941Orientation.signs 32 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b03240643075bab675637561756052653260b140b1b7a1b671504161b0324075ba6375617571b3b0734253653263b140b1b7a1b67161b075ba617571b3b073b652)) = box19941_22_gram132_run32 := by decide +kernel

private def box19941_22_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram132_run32.bind (run row19941Orientation.signs 32 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b0))).map Grid.toRows)
private def box19941_22_gram132_run64 : Option (Grid 12) := box19941_22_gram132_run64Rows.map Grid.ofRows
private theorem box19941_22_gram132_run64_eq : (box19941_22_gram132_run32.bind (run row19941Orientation.signs 32 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b0)) = box19941_22_gram132_run64 := by decide +kernel

private def box19941_22_gram132_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram132_run64.bind (run row19941Orientation.signs 6 0xb84384604360634064988496))).map Grid.toRows)
private def box19941_22_gram132_run96 : Option (Grid 12) := box19941_22_gram132_run96Rows.map Grid.ofRows
private theorem box19941_22_gram132_run96_eq : (box19941_22_gram132_run64.bind (run row19941Orientation.signs 6 0xb84384604360634064988496)) = box19941_22_gram132_run96 := by decide +kernel

private theorem box19941_22_gram132_run : box19941_22_gram131_left.bind (run row19941Orientation.signs 102 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b03240643075bab675637561756052653260b140b1b7a1b671504161b0324075ba6375617571b3b0734253653263b140b1b7a1b67161b075ba617571b3b073b652605265326032a5b185b170b1b7a1b6715041803161b032406320b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210) = box19941_22_gram132_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b03240643075bab675637561756052653260b140b1b7a1b671504161b0324075ba6375617571b3b0734253653263b140b1b7a1b67161b075ba617571b3b073b652605265326032a5b185b170b1b7a1b6715041803161b032406320b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210 box19941_22_gram132_run0_eq (run_from_eq row19941Orientation.signs 32 38 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b03240643075bab675637561756052653260b140b1b7a1b671504161b0324075ba6375617571b3b0734253653263b140b1b7a1b67161b075ba617571b3b073b652 box19941_22_gram132_run32_eq (run_from_eq row19941Orientation.signs 32 6 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b0 box19941_22_gram132_run64_eq (box19941_22_gram132_run96_eq)))

def box19941_22_gram132 : Tree 12 := .close 102 0xb8438460436063406498849686758694604365323240643064988496427686756375869472536043653274b172b16430b210649886756375869487b321536052653260b1b671504161b021b03240643075bab675637561756052653260b140b1b7a1b671504161b0324075ba6375617571b3b0734253653263b140b1b7a1b67161b075ba617571b3b073b652605265326032a5b185b170b1b7a1b6715041803161b032406320b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210
private theorem box19941_22_gram132_checked : box19941_22_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram132_run (by decide +kernel)

private def box19941_22_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram131_right.bind (run row19941Orientation.signs 32 0x4098908784969076978586756475976570b48694957487b384b3b0739753645395436052653275b174b160b1b7a1b6715371b75143515341803184b0324075ba74baa5b785b742b56375617575b4a1b450b495a49384a97487b384b374b381b371b3a5b174b154b143b140b1b7a1b051b731))).map Grid.toRows)
private def box19941_22_gram133_run0 : Option (Grid 12) := box19941_22_gram133_run0Rows.map Grid.ofRows
private theorem box19941_22_gram133_run0_eq : (box19941_22_gram131_right.bind (run row19941Orientation.signs 32 0x4098908784969076978586756475976570b48694957487b384b3b0739753645395436052653275b174b160b1b7a1b6715371b75143515341803184b0324075ba74baa5b785b742b56375617575b4a1b450b495a49384a97487b384b374b381b371b3a5b174b154b143b140b1b7a1b051b731)) = box19941_22_gram133_run0 := by decide +kernel

private def box19941_22_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram133_run0.bind (run row19941Orientation.signs 25 0x4098908784969076978586756475976570b48694957487b384b3b0739753645395436052653275b174b160b1b7a1b6715371))).map Grid.toRows)
private def box19941_22_gram133_run32 : Option (Grid 12) := box19941_22_gram133_run32Rows.map Grid.ofRows
private theorem box19941_22_gram133_run32_eq : (box19941_22_gram133_run0.bind (run row19941Orientation.signs 25 0x4098908784969076978586756475976570b48694957487b384b3b0739753645395436052653275b174b160b1b7a1b6715371)) = box19941_22_gram133_run32 := by decide +kernel

private theorem box19941_22_gram133_run : box19941_22_gram131_right.bind (run row19941Orientation.signs 57 0x4098908784969076978586756475976570b48694957487b384b3b0739753645395436052653275b174b160b1b7a1b6715371b75143515341803184b0324075ba74baa5b785b742b56375617575b4a1b450b495a49384a97487b384b374b381b371b3a5b174b154b143b140b1b7a1b051b731) = box19941_22_gram133_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x4098908784969076978586756475976570b48694957487b384b3b0739753645395436052653275b174b160b1b7a1b6715371b75143515341803184b0324075ba74baa5b785b742b56375617575b4a1b450b495a49384a97487b384b374b381b371b3a5b174b154b143b140b1b7a1b051b731 box19941_22_gram133_run0_eq (box19941_22_gram133_run32_eq)

def box19941_22_gram133 : Tree 12 := .close 57 0x4098908784969076978586756475976570b48694957487b384b3b0739753645395436052653275b174b160b1b7a1b6715371b75143515341803184b0324075ba74baa5b785b742b56375617575b4a1b450b495a49384a97487b384b374b381b371b3a5b174b154b143b140b1b7a1b051b731
private theorem box19941_22_gram133_checked : box19941_22_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram133_run (by decide +kernel)

def box19941_22_gram131 : Tree 12 := .split 14 0x6532b7a1657163206120605250b471b3b07370b1b7a14051a1b454b1 1 11 (36904747009044) box19941_22_gram132 box19941_22_gram133
private theorem box19941_22_gram131_checked : box19941_22_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram130_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram131_run box19941_22_gram131_left_eq box19941_22_gram131_right_eq box19941_22_gram132_checked box19941_22_gram133_checked

private def box19941_22_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram130_right.bind (run row19941Orientation.signs 32 0x637561526532637565326375653263756532637561756532637575ba6532a5b1b7a1a571b73175baa1b471b3b173b073b7a1a5716370a1b4b1736052b7a1703150b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_22_gram134_run0 : Option (Grid 12) := box19941_22_gram134_run0Rows.map Grid.ofRows
private theorem box19941_22_gram134_run0_eq : (box19941_22_gram130_right.bind (run row19941Orientation.signs 32 0x637561526532637565326375653263756532637561756532637575ba6532a5b1b7a1a571b73175baa1b471b3b173b073b7a1a5716370a1b4b1736052b7a1703150b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1)) = box19941_22_gram134_run0 := by decide +kernel

private def box19941_22_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram134_run0.bind (run row19941Orientation.signs 15 0x637561526532637565326375653263756532637561756532637575ba6532))).map Grid.toRows)
private def box19941_22_gram134_run32 : Option (Grid 12) := box19941_22_gram134_run32Rows.map Grid.ofRows
private theorem box19941_22_gram134_run32_eq : (box19941_22_gram134_run0.bind (run row19941Orientation.signs 15 0x637561526532637565326375653263756532637561756532637575ba6532)) = box19941_22_gram134_run32 := by decide +kernel

private theorem box19941_22_gram134_run : box19941_22_gram130_right.bind (run row19941Orientation.signs 47 0x637561526532637565326375653263756532637561756532637575ba6532a5b1b7a1a571b73175baa1b471b3b173b073b7a1a5716370a1b4b1736052b7a1703150b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1) = box19941_22_gram134_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x637561526532637565326375653263756532637561756532637575ba6532a5b1b7a1a571b73175baa1b471b3b173b073b7a1a5716370a1b4b1736052b7a1703150b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1 box19941_22_gram134_run0_eq (box19941_22_gram134_run32_eq)

private def box19941_22_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram134_run32 0 0 1 11 (36696109469615) false).map Grid.toRows)
private def box19941_22_gram134_left : Option (Grid 12) := box19941_22_gram134_leftRows.map Grid.ofRows
private theorem box19941_22_gram134_left_eq : splitChild? row19941Orientation.signs box19941_22_gram134_run32 0 0 1 11 (36696109469615) false = box19941_22_gram134_left := by decide +kernel

private def box19941_22_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram134_run32 0 0 1 11 (36696109469615) true).map Grid.toRows)
private def box19941_22_gram134_right : Option (Grid 12) := box19941_22_gram134_rightRows.map Grid.ofRows
private theorem box19941_22_gram134_right_eq : splitChild? row19941Orientation.signs box19941_22_gram134_run32 0 0 1 11 (36696109469615) true = box19941_22_gram134_right := by decide +kernel

private def box19941_22_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram134_left.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869487b3b073725321536052653274b172b160b140b1b7a1b67153715041703121b032406430b21075ba649885b7b67586756375869487b371b3b0734253215360526532a5b185b160b140b1b7a150413240643075ba74bab67563756175a1b484b381b371b3b073425360526532a5b154b143b160b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram135_run0 : Option (Grid 12) := box19941_22_gram135_run0Rows.map Grid.ofRows
private theorem box19941_22_gram135_run0_eq : (box19941_22_gram134_left.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869487b3b073725321536052653274b172b160b140b1b7a1b67153715041703121b032406430b21075ba649885b7b67586756375869487b371b3b0734253215360526532a5b185b160b140b1b7a150413240643075ba74bab67563756175a1b484b381b371b3b073425360526532a5b154b143b160b150b140b1b671b731b031)) = box19941_22_gram135_run0 := by decide +kernel

private def box19941_22_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram135_run0.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869487b3b073725321536052653274b172b160b140b1b7a1b67153715041703121b032406430b21075ba649885b7b67586756375869487b371b3b07342532153))).map Grid.toRows)
private def box19941_22_gram135_run32 : Option (Grid 12) := box19941_22_gram135_run32Rows.map Grid.ofRows
private theorem box19941_22_gram135_run32_eq : (box19941_22_gram135_run0.bind (run row19941Orientation.signs 32 0x634242b121b043606340b24032406498849642768675869487b3b073725321536052653274b172b160b140b1b7a1b67153715041703121b032406430b21075ba649885b7b67586756375869487b371b3b07342532153)) = box19941_22_gram135_run32 := by decide +kernel

private def box19941_22_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram135_run32.bind (run row19941Orientation.signs 11 0x634242b121b043606340b24032406498849642768675))).map Grid.toRows)
private def box19941_22_gram135_run64 : Option (Grid 12) := box19941_22_gram135_run64Rows.map Grid.ofRows
private theorem box19941_22_gram135_run64_eq : (box19941_22_gram135_run32.bind (run row19941Orientation.signs 11 0x634242b121b043606340b24032406498849642768675)) = box19941_22_gram135_run64 := by decide +kernel

private theorem box19941_22_gram135_run : box19941_22_gram134_left.bind (run row19941Orientation.signs 75 0x634242b121b043606340b24032406498849642768675869487b3b073725321536052653274b172b160b140b1b7a1b67153715041703121b032406430b21075ba649885b7b67586756375869487b371b3b0734253215360526532a5b185b160b140b1b7a150413240643075ba74bab67563756175a1b484b381b371b3b073425360526532a5b154b143b160b150b140b1b671b731b031) = box19941_22_gram135_run64 :=
  run_from_eq row19941Orientation.signs 32 43 0x634242b121b043606340b24032406498849642768675869487b3b073725321536052653274b172b160b140b1b7a1b67153715041703121b032406430b21075ba649885b7b67586756375869487b371b3b0734253215360526532a5b185b160b140b1b7a150413240643075ba74bab67563756175a1b484b381b371b3b073425360526532a5b154b143b160b150b140b1b671b731b031 box19941_22_gram135_run0_eq (run_from_eq row19941Orientation.signs 32 11 0x634242b121b043606340b24032406498849642768675869487b3b073725321536052653274b172b160b140b1b7a1b67153715041703121b032406430b21075ba649885b7b67586756375869487b371b3b07342532153 box19941_22_gram135_run32_eq (box19941_22_gram135_run64_eq))

def box19941_22_gram135 : Tree 12 := .close 75 0x634242b121b043606340b24032406498849642768675869487b3b073725321536052653274b172b160b140b1b7a1b67153715041703121b032406430b21075ba649885b7b67586756375869487b371b3b0734253215360526532a5b185b160b140b1b7a150413240643075ba74bab67563756175a1b484b381b371b3b073425360526532a5b154b143b160b150b140b1b671b731b031
private theorem box19941_22_gram135_checked : box19941_22_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram134_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram135_run (by decide +kernel)

private def box19941_22_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram134_right.bind (run row19941Orientation.signs 6 0x71b575b471b374b154b1b7a1))).map Grid.toRows)
private def box19941_22_gram136_run0 : Option (Grid 12) := box19941_22_gram136_run0Rows.map Grid.ofRows
private theorem box19941_22_gram136_run0_eq : (box19941_22_gram134_right.bind (run row19941Orientation.signs 6 0x71b575b471b374b154b1b7a1)) = box19941_22_gram136_run0 := by decide +kernel

private theorem box19941_22_gram136_run : box19941_22_gram134_right.bind (run row19941Orientation.signs 6 0x71b575b471b374b154b1b7a1) = box19941_22_gram136_run0 :=
  box19941_22_gram136_run0_eq

def box19941_22_gram136 : Tree 12 := .close 6 0x71b575b471b374b154b1b7a1
private theorem box19941_22_gram136_checked : box19941_22_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram134_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram136_run (by decide +kernel)

def box19941_22_gram134 : Tree 12 := .split 47 0x637561526532637565326375653263756532637561756532637575ba6532a5b1b7a1a571b73175baa1b471b3b173b073b7a1a5716370a1b4b1736052b7a1703150b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1 1 11 (36696109469615) box19941_22_gram135 box19941_22_gram136
private theorem box19941_22_gram134_checked : box19941_22_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram130_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram134_run box19941_22_gram134_left_eq box19941_22_gram134_right_eq box19941_22_gram135_checked box19941_22_gram136_checked

def box19941_22_gram130 : Tree 12 := .split 3 0x43b081b0b031 4 11 (82539853424829) box19941_22_gram131 box19941_22_gram134
private theorem box19941_22_gram130_checked : box19941_22_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram126_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram130_run box19941_22_gram130_left_eq box19941_22_gram130_right_eq box19941_22_gram131_checked box19941_22_gram134_checked

def box19941_22_gram126 : Tree 12 := .split 6 0x42b5a1b4b652b052b251b731 3 11 (-128174959840616) box19941_22_gram127 box19941_22_gram130
private theorem box19941_22_gram126_checked : box19941_22_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram125_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram126_run box19941_22_gram126_left_eq box19941_22_gram126_right_eq box19941_22_gram127_checked box19941_22_gram130_checked

private def box19941_22_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram125_right.bind (run row19941Orientation.signs 4 0x74ba71baa1b4b731))).map Grid.toRows)
private def box19941_22_gram137_run0 : Option (Grid 12) := box19941_22_gram137_run0Rows.map Grid.ofRows
private theorem box19941_22_gram137_run0_eq : (box19941_22_gram125_right.bind (run row19941Orientation.signs 4 0x74ba71baa1b4b731)) = box19941_22_gram137_run0 := by decide +kernel

private theorem box19941_22_gram137_run : box19941_22_gram125_right.bind (run row19941Orientation.signs 4 0x74ba71baa1b4b731) = box19941_22_gram137_run0 :=
  box19941_22_gram137_run0_eq

private def box19941_22_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram137_run0 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram137_left : Option (Grid 12) := box19941_22_gram137_leftRows.map Grid.ofRows
private theorem box19941_22_gram137_left_eq : splitChild? row19941Orientation.signs box19941_22_gram137_run0 0 0 1 11 (59722300216936) false = box19941_22_gram137_left := by decide +kernel

private def box19941_22_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram137_run0 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram137_right : Option (Grid 12) := box19941_22_gram137_rightRows.map Grid.ofRows
private theorem box19941_22_gram137_right_eq : splitChild? row19941Orientation.signs box19941_22_gram137_run0 0 0 1 11 (59722300216936) true = box19941_22_gram137_right := by decide +kernel

private def box19941_22_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram137_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_22_gram138_run0 : Option (Grid 12) := box19941_22_gram138_run0Rows.map Grid.ofRows
private theorem box19941_22_gram138_run0_eq : (box19941_22_gram137_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731)) = box19941_22_gram138_run0 := by decide +kernel

private theorem box19941_22_gram138_run : box19941_22_gram137_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731) = box19941_22_gram138_run0 :=
  box19941_22_gram138_run0_eq

def box19941_22_gram138 : Tree 12 := .close 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731
private theorem box19941_22_gram138_checked : box19941_22_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram138_run (by decide +kernel)

private def box19941_22_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram137_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731))).map Grid.toRows)
private def box19941_22_gram139_run0 : Option (Grid 12) := box19941_22_gram139_run0Rows.map Grid.ofRows
private theorem box19941_22_gram139_run0_eq : (box19941_22_gram137_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731)) = box19941_22_gram139_run0 := by decide +kernel

private theorem box19941_22_gram139_run : box19941_22_gram137_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731) = box19941_22_gram139_run0 :=
  box19941_22_gram139_run0_eq

def box19941_22_gram139 : Tree 12 := .close 6 0x71bab1a7a1b4b7a474b1b731
private theorem box19941_22_gram139_checked : box19941_22_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram139_run (by decide +kernel)

def box19941_22_gram137 : Tree 12 := .split 4 0x74ba71baa1b4b731 1 11 (59722300216936) box19941_22_gram138 box19941_22_gram139
private theorem box19941_22_gram137_checked : box19941_22_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram137_run box19941_22_gram137_left_eq box19941_22_gram137_right_eq box19941_22_gram138_checked box19941_22_gram139_checked

def box19941_22_gram125 : Tree 12 := .split 0 0x0 1 11 (48313523612990) box19941_22_gram126 box19941_22_gram137
private theorem box19941_22_gram125_checked : box19941_22_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram124_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram125_run box19941_22_gram125_left_eq box19941_22_gram125_right_eq box19941_22_gram126_checked box19941_22_gram137_checked

private theorem box19941_22_gram140_run : box19941_22_gram124_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram124_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram124_right

private def box19941_22_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram124_right 0 0 1 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram140_left : Option (Grid 12) := box19941_22_gram140_leftRows.map Grid.ofRows
private theorem box19941_22_gram140_left_eq : splitChild? row19941Orientation.signs box19941_22_gram124_right 0 0 1 11 (48313523612990) false = box19941_22_gram140_left := by decide +kernel

private def box19941_22_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram124_right 0 0 1 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram140_right : Option (Grid 12) := box19941_22_gram140_rightRows.map Grid.ofRows
private theorem box19941_22_gram140_right_eq : splitChild? row19941Orientation.signs box19941_22_gram124_right 0 0 1 11 (48313523612990) true = box19941_22_gram140_right := by decide +kernel

private def box19941_22_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram140_left.bind (run row19941Orientation.signs 14 0x75b474b1b7a1657143b770b475b371b3b073b7a174baa1b454b1b731))).map Grid.toRows)
private def box19941_22_gram141_run0 : Option (Grid 12) := box19941_22_gram141_run0Rows.map Grid.ofRows
private theorem box19941_22_gram141_run0_eq : (box19941_22_gram140_left.bind (run row19941Orientation.signs 14 0x75b474b1b7a1657143b770b475b371b3b073b7a174baa1b454b1b731)) = box19941_22_gram141_run0 := by decide +kernel

private theorem box19941_22_gram141_run : box19941_22_gram140_left.bind (run row19941Orientation.signs 14 0x75b474b1b7a1657143b770b475b371b3b073b7a174baa1b454b1b731) = box19941_22_gram141_run0 :=
  box19941_22_gram141_run0_eq

private def box19941_22_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram141_run0 0 0 3 11 (-128174959840616) false).map Grid.toRows)
private def box19941_22_gram141_left : Option (Grid 12) := box19941_22_gram141_leftRows.map Grid.ofRows
private theorem box19941_22_gram141_left_eq : splitChild? row19941Orientation.signs box19941_22_gram141_run0 0 0 3 11 (-128174959840616) false = box19941_22_gram141_left := by decide +kernel

private def box19941_22_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram141_run0 0 0 3 11 (-128174959840616) true).map Grid.toRows)
private def box19941_22_gram141_right : Option (Grid 12) := box19941_22_gram141_rightRows.map Grid.ofRows
private theorem box19941_22_gram141_right_eq : splitChild? row19941Orientation.signs box19941_22_gram141_run0 0 0 3 11 (-128174959840616) true = box19941_22_gram141_right := by decide +kernel

private def box19941_22_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram141_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_22_gram142_run0 : Option (Grid 12) := box19941_22_gram142_run0Rows.map Grid.ofRows
private theorem box19941_22_gram142_run0_eq : (box19941_22_gram141_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_22_gram142_run0 := by decide +kernel

private theorem box19941_22_gram142_run : box19941_22_gram141_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_22_gram142_run0 :=
  box19941_22_gram142_run0_eq

def box19941_22_gram142 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_22_gram142_checked : box19941_22_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram142_run (by decide +kernel)

private def box19941_22_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram141_right.bind (run row19941Orientation.signs 32 0x637575b4a1b471b3b173b0736532b7a174ba54b7637575b4a1b471b3b1736532b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b17365326375653263756532637575b4653274b1b7a1a1b471b3b173b7a174ba54b7a1b471b3b173b7a1b7316370a1b471b3b1736052b7a15071703171b3))).map Grid.toRows)
private def box19941_22_gram143_run0 : Option (Grid 12) := box19941_22_gram143_run0Rows.map Grid.ofRows
private theorem box19941_22_gram143_run0_eq : (box19941_22_gram141_right.bind (run row19941Orientation.signs 32 0x637575b4a1b471b3b173b0736532b7a174ba54b7637575b4a1b471b3b1736532b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b17365326375653263756532637575b4653274b1b7a1a1b471b3b173b7a174ba54b7a1b471b3b173b7a1b7316370a1b471b3b1736052b7a15071703171b3)) = box19941_22_gram143_run0 := by decide +kernel

private def box19941_22_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram143_run0.bind (run row19941Orientation.signs 26 0x637575b4a1b471b3b173b0736532b7a174ba54b7637575b4a1b471b3b1736532b7a1b7316375a1b471b3b1736532b7a16375a1b4))).map Grid.toRows)
private def box19941_22_gram143_run32 : Option (Grid 12) := box19941_22_gram143_run32Rows.map Grid.ofRows
private theorem box19941_22_gram143_run32_eq : (box19941_22_gram143_run0.bind (run row19941Orientation.signs 26 0x637575b4a1b471b3b173b0736532b7a174ba54b7637575b4a1b471b3b1736532b7a1b7316375a1b471b3b1736532b7a16375a1b4)) = box19941_22_gram143_run32 := by decide +kernel

private theorem box19941_22_gram143_run : box19941_22_gram141_right.bind (run row19941Orientation.signs 58 0x637575b4a1b471b3b173b0736532b7a174ba54b7637575b4a1b471b3b1736532b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b17365326375653263756532637575b4653274b1b7a1a1b471b3b173b7a174ba54b7a1b471b3b173b7a1b7316370a1b471b3b1736052b7a15071703171b3) = box19941_22_gram143_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x637575b4a1b471b3b173b0736532b7a174ba54b7637575b4a1b471b3b1736532b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b17365326375653263756532637575b4653274b1b7a1a1b471b3b173b7a174ba54b7a1b471b3b173b7a1b7316370a1b471b3b1736052b7a15071703171b3 box19941_22_gram143_run0_eq (box19941_22_gram143_run32_eq)

private def box19941_22_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram143_run32 0 0 4 11 (105357406632722) false).map Grid.toRows)
private def box19941_22_gram143_left : Option (Grid 12) := box19941_22_gram143_leftRows.map Grid.ofRows
private theorem box19941_22_gram143_left_eq : splitChild? row19941Orientation.signs box19941_22_gram143_run32 0 0 4 11 (105357406632722) false = box19941_22_gram143_left := by decide +kernel

private def box19941_22_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram143_run32 0 0 4 11 (105357406632722) true).map Grid.toRows)
private def box19941_22_gram143_right : Option (Grid 12) := box19941_22_gram143_rightRows.map Grid.ofRows
private theorem box19941_22_gram143_right_eq : splitChild? row19941Orientation.signs box19941_22_gram143_run32 0 0 4 11 (105357406632722) true = box19941_22_gram143_right := by decide +kernel

private def box19941_22_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram143_left.bind (run row19941Orientation.signs 32 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073215360526532a5b174b143b140b1b7a1a57153715071b731b031703121b074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b731b21074ba54b7637575b4a1b471b3b173b052653274b1b7a1b7317031b210))).map Grid.toRows)
private def box19941_22_gram144_run0 : Option (Grid 12) := box19941_22_gram144_run0Rows.map Grid.ofRows
private theorem box19941_22_gram144_run0_eq : (box19941_22_gram143_left.bind (run row19941Orientation.signs 32 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073215360526532a5b174b143b140b1b7a1a57153715071b731b031703121b074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b731b21074ba54b7637575b4a1b471b3b173b052653274b1b7a1b7317031b210)) = box19941_22_gram144_run0 := by decide +kernel

private def box19941_22_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram144_run0.bind (run row19941Orientation.signs 32 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073215360526532a5b174b143b140b1b7a1a57153715071b731b0317031))).map Grid.toRows)
private def box19941_22_gram144_run32 : Option (Grid 12) := box19941_22_gram144_run32Rows.map Grid.ofRows
private theorem box19941_22_gram144_run32_eq : (box19941_22_gram144_run0.bind (run row19941Orientation.signs 32 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073215360526532a5b174b143b140b1b7a1a57153715071b731b0317031)) = box19941_22_gram144_run32 := by decide +kernel

private def box19941_22_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram144_run32.bind (run row19941Orientation.signs 32 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430))).map Grid.toRows)
private def box19941_22_gram144_run64 : Option (Grid 12) := box19941_22_gram144_run64Rows.map Grid.ofRows
private theorem box19941_22_gram144_run64_eq : (box19941_22_gram144_run32.bind (run row19941Orientation.signs 32 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430)) = box19941_22_gram144_run64 := by decide +kernel

private def box19941_22_gram144_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram144_run64.bind (run row19941Orientation.signs 11 0x654353626342653242b1537121b043606340b2403240))).map Grid.toRows)
private def box19941_22_gram144_run96 : Option (Grid 12) := box19941_22_gram144_run96Rows.map Grid.ofRows
private theorem box19941_22_gram144_run96_eq : (box19941_22_gram144_run64.bind (run row19941Orientation.signs 11 0x654353626342653242b1537121b043606340b2403240)) = box19941_22_gram144_run96 := by decide +kernel

private theorem box19941_22_gram144_run : box19941_22_gram143_left.bind (run row19941Orientation.signs 107 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073215360526532a5b174b143b140b1b7a1a57153715071b731b031703121b074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b731b21074ba54b7637575b4a1b471b3b173b052653274b1b7a1b7317031b210) = box19941_22_gram144_run96 :=
  run_from_eq row19941Orientation.signs 32 75 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073215360526532a5b174b143b140b1b7a1a57153715071b731b031703121b074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b731b21074ba54b7637575b4a1b471b3b173b052653274b1b7a1b7317031b210 box19941_22_gram144_run0_eq (run_from_eq row19941Orientation.signs 32 43 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073215360526532a5b174b143b140b1b7a1a57153715071b731b0317031 box19941_22_gram144_run32_eq (run_from_eq row19941Orientation.signs 32 11 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430 box19941_22_gram144_run64_eq (box19941_22_gram144_run96_eq)))

def box19941_22_gram144 : Tree 12 := .close 107 0x654353626342653242b1537121b043606340b240324075ba6498a5b754b784964276867575b4869487b384b371b3b173b07342532153604360526532a5b174b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b073215360526532a5b174b143b140b1b7a1a57153715071b731b031703121b074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b731b21074ba54b7637575b4a1b471b3b173b052653274b1b7a1b7317031b210
private theorem box19941_22_gram144_checked : box19941_22_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram144_run (by decide +kernel)

private def box19941_22_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram143_right.bind (run row19941Orientation.signs 32 0x649884b784968675869487b36453653274b143b1b7a1847153717541b731649885b784b754b7a1b78675637575b4a1b487b381b371b3b173817374b1b7a174ba85b775b4a1b487b3))).map Grid.toRows)
private def box19941_22_gram145_run0 : Option (Grid 12) := box19941_22_gram145_run0Rows.map Grid.ofRows
private theorem box19941_22_gram145_run0_eq : (box19941_22_gram143_right.bind (run row19941Orientation.signs 32 0x649884b784968675869487b36453653274b143b1b7a1847153717541b731649885b784b754b7a1b78675637575b4a1b487b381b371b3b173817374b1b7a174ba85b775b4a1b487b3)) = box19941_22_gram145_run0 := by decide +kernel

private def box19941_22_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram145_run0.bind (run row19941Orientation.signs 4 0x649884b784968675))).map Grid.toRows)
private def box19941_22_gram145_run32 : Option (Grid 12) := box19941_22_gram145_run32Rows.map Grid.ofRows
private theorem box19941_22_gram145_run32_eq : (box19941_22_gram145_run0.bind (run row19941Orientation.signs 4 0x649884b784968675)) = box19941_22_gram145_run32 := by decide +kernel

private theorem box19941_22_gram145_run : box19941_22_gram143_right.bind (run row19941Orientation.signs 36 0x649884b784968675869487b36453653274b143b1b7a1847153717541b731649885b784b754b7a1b78675637575b4a1b487b381b371b3b173817374b1b7a174ba85b775b4a1b487b3) = box19941_22_gram145_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x649884b784968675869487b36453653274b143b1b7a1847153717541b731649885b784b754b7a1b78675637575b4a1b487b381b371b3b173817374b1b7a174ba85b775b4a1b487b3 box19941_22_gram145_run0_eq (box19941_22_gram145_run32_eq)

def box19941_22_gram145 : Tree 12 := .close 36 0x649884b784968675869487b36453653274b143b1b7a1847153717541b731649885b784b754b7a1b78675637575b4a1b487b381b371b3b173817374b1b7a174ba85b775b4a1b487b3
private theorem box19941_22_gram145_checked : box19941_22_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram145_run (by decide +kernel)

def box19941_22_gram143 : Tree 12 := .split 58 0x637575b4a1b471b3b173b0736532b7a174ba54b7637575b4a1b471b3b1736532b7a1b7316375a1b471b3b1736532b7a16375a1b471b3b17365326375653263756532637575b4653274b1b7a1a1b471b3b173b7a174ba54b7a1b471b3b173b7a1b7316370a1b471b3b1736052b7a15071703171b3 4 11 (105357406632722) box19941_22_gram144 box19941_22_gram145
private theorem box19941_22_gram143_checked : box19941_22_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram143_run box19941_22_gram143_left_eq box19941_22_gram143_right_eq box19941_22_gram144_checked box19941_22_gram145_checked

def box19941_22_gram141 : Tree 12 := .split 14 0x75b474b1b7a1657143b770b475b371b3b073b7a174baa1b454b1b731 3 11 (-128174959840616) box19941_22_gram142 box19941_22_gram143
private theorem box19941_22_gram141_checked : box19941_22_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram141_run box19941_22_gram141_left_eq box19941_22_gram141_right_eq box19941_22_gram142_checked box19941_22_gram143_checked

private def box19941_22_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram140_right.bind (run row19941Orientation.signs 7 0xa7b1b7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_22_gram146_run0 : Option (Grid 12) := box19941_22_gram146_run0Rows.map Grid.ofRows
private theorem box19941_22_gram146_run0_eq : (box19941_22_gram140_right.bind (run row19941Orientation.signs 7 0xa7b1b7a1b74174ba71baa1b4b731)) = box19941_22_gram146_run0 := by decide +kernel

private theorem box19941_22_gram146_run : box19941_22_gram140_right.bind (run row19941Orientation.signs 7 0xa7b1b7a1b74174ba71baa1b4b731) = box19941_22_gram146_run0 :=
  box19941_22_gram146_run0_eq

def box19941_22_gram146 : Tree 12 := .close 7 0xa7b1b7a1b74174ba71baa1b4b731
private theorem box19941_22_gram146_checked : box19941_22_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram140_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram146_run (by decide +kernel)

def box19941_22_gram140 : Tree 12 := .split 0 0x0 1 11 (48313523612990) box19941_22_gram141 box19941_22_gram146
private theorem box19941_22_gram140_checked : box19941_22_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram140_run box19941_22_gram140_left_eq box19941_22_gram140_right_eq box19941_22_gram141_checked box19941_22_gram146_checked

def box19941_22_gram124 : Tree 12 := .split 0 0x0 4 11 (93948630028776) box19941_22_gram125 box19941_22_gram140
theorem box19941_22_gram124_checked : box19941_22_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram122_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram124_run box19941_22_gram124_left_eq box19941_22_gram124_right_eq box19941_22_gram125_checked box19941_22_gram140_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
