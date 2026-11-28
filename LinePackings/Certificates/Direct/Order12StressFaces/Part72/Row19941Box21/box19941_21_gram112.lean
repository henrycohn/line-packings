module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_21_gram112_run : box19941_21_gram10_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram10_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram10_right

private def box19941_21_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram10_right 0 0 3 11 (-139263774643869) false).map Grid.toRows)
private def box19941_21_gram112_left : Option (Grid 12) := box19941_21_gram112_leftRows.map Grid.ofRows
private theorem box19941_21_gram112_left_eq : splitChild? row19941Orientation.signs box19941_21_gram10_right 0 0 3 11 (-139263774643869) false = box19941_21_gram112_left := by decide +kernel

private def box19941_21_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram10_right 0 0 3 11 (-139263774643869) true).map Grid.toRows)
private def box19941_21_gram112_right : Option (Grid 12) := box19941_21_gram112_rightRows.map Grid.ofRows
private theorem box19941_21_gram112_right_eq : splitChild? row19941Orientation.signs box19941_21_gram10_right 0 0 3 11 (-139263774643869) true = box19941_21_gram112_right := by decide +kernel

private def box19941_21_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram112_left.bind (run row19941Orientation.signs 20 0x71b4b7a4b17474b1b471b74174ba71baa1b4b17474b1b74174bab74174bab74174bab74174bab731))).map Grid.toRows)
private def box19941_21_gram113_run0 : Option (Grid 12) := box19941_21_gram113_run0Rows.map Grid.ofRows
private theorem box19941_21_gram113_run0_eq : (box19941_21_gram112_left.bind (run row19941Orientation.signs 20 0x71b4b7a4b17474b1b471b74174ba71baa1b4b17474b1b74174bab74174bab74174bab74174bab731)) = box19941_21_gram113_run0 := by decide +kernel

private theorem box19941_21_gram113_run : box19941_21_gram112_left.bind (run row19941Orientation.signs 20 0x71b4b7a4b17474b1b471b74174ba71baa1b4b17474b1b74174bab74174bab74174bab74174bab731) = box19941_21_gram113_run0 :=
  box19941_21_gram113_run0_eq

def box19941_21_gram113 : Tree 12 := .close 20 0x71b4b7a4b17474b1b471b74174ba71baa1b4b17474b1b74174bab74174bab74174bab74174bab731
private theorem box19941_21_gram113_checked : box19941_21_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram112_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram113_run (by decide +kernel)

private def box19941_21_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram112_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_21_gram114_run0 : Option (Grid 12) := box19941_21_gram114_run0Rows.map Grid.ofRows
private theorem box19941_21_gram114_run0_eq : (box19941_21_gram112_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_21_gram114_run0 := by decide +kernel

private theorem box19941_21_gram114_run : box19941_21_gram112_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_21_gram114_run0 :=
  box19941_21_gram114_run0_eq

private def box19941_21_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram114_run0 0 0 4 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram114_left : Option (Grid 12) := box19941_21_gram114_leftRows.map Grid.ofRows
private theorem box19941_21_gram114_left_eq : splitChild? row19941Orientation.signs box19941_21_gram114_run0 0 0 4 11 (93538505663265) false = box19941_21_gram114_left := by decide +kernel

private def box19941_21_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram114_run0 0 0 4 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram114_right : Option (Grid 12) := box19941_21_gram114_rightRows.map Grid.ofRows
private theorem box19941_21_gram114_right_eq : splitChild? row19941Orientation.signs box19941_21_gram114_run0 0 0 4 11 (93538505663265) true = box19941_21_gram114_right := by decide +kernel

private theorem box19941_21_gram115_run : box19941_21_gram114_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram114_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram114_left

private def box19941_21_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram114_left 0 0 1 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram115_left : Option (Grid 12) := box19941_21_gram115_leftRows.map Grid.ofRows
private theorem box19941_21_gram115_left_eq : splitChild? row19941Orientation.signs box19941_21_gram114_left 0 0 1 11 (47813236682661) false = box19941_21_gram115_left := by decide +kernel

private def box19941_21_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram114_left 0 0 1 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram115_right : Option (Grid 12) := box19941_21_gram115_rightRows.map Grid.ofRows
private theorem box19941_21_gram115_right_eq : splitChild? row19941Orientation.signs box19941_21_gram114_left 0 0 1 11 (47813236682661) true = box19941_21_gram115_right := by decide +kernel

private def box19941_21_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram115_left.bind (run row19941Orientation.signs 7 0x74baa1b4b652b052a5b1b251b731))).map Grid.toRows)
private def box19941_21_gram116_run0 : Option (Grid 12) := box19941_21_gram116_run0Rows.map Grid.ofRows
private theorem box19941_21_gram116_run0_eq : (box19941_21_gram115_left.bind (run row19941Orientation.signs 7 0x74baa1b4b652b052a5b1b251b731)) = box19941_21_gram116_run0 := by decide +kernel

private theorem box19941_21_gram116_run : box19941_21_gram115_left.bind (run row19941Orientation.signs 7 0x74baa1b4b652b052a5b1b251b731) = box19941_21_gram116_run0 :=
  box19941_21_gram116_run0_eq

private def box19941_21_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram116_run0 0 0 3 11 (-127832457398718) false).map Grid.toRows)
private def box19941_21_gram116_left : Option (Grid 12) := box19941_21_gram116_leftRows.map Grid.ofRows
private theorem box19941_21_gram116_left_eq : splitChild? row19941Orientation.signs box19941_21_gram116_run0 0 0 3 11 (-127832457398718) false = box19941_21_gram116_left := by decide +kernel

private def box19941_21_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram116_run0 0 0 3 11 (-127832457398718) true).map Grid.toRows)
private def box19941_21_gram116_right : Option (Grid 12) := box19941_21_gram116_rightRows.map Grid.ofRows
private theorem box19941_21_gram116_right_eq : splitChild? row19941Orientation.signs box19941_21_gram116_run0 0 0 3 11 (-127832457398718) true = box19941_21_gram116_right := by decide +kernel

private def box19941_21_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram116_left.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a5876375a1b4a8b371b3b1736532b7a1a3b7a1b76375a1b471b3b173653263b1b7a1b671b73161b075ba85b7a1b76175a1b487b371b3b173b0736532a5b1b7a1b6716571703161b075ba71b38573b07370b1b7a171bab7a481b374b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram117_run0 : Option (Grid 12) := box19941_21_gram117_run0Rows.map Grid.ofRows
private theorem box19941_21_gram117_run0_eq : (box19941_21_gram116_left.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a5876375a1b4a8b371b3b1736532b7a1a3b7a1b76375a1b471b3b173653263b1b7a1b671b73161b075ba85b7a1b76175a1b487b371b3b173b0736532a5b1b7a1b6716571703161b075ba71b38573b07370b1b7a171bab7a481b374b1b671b731b031)) = box19941_21_gram117_run0 := by decide +kernel

private def box19941_21_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram117_run0.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a5876375a1b4a8b371b3b1736532b7a1a3b7a1b76375a1b471b3b173653263b1b7a1))).map Grid.toRows)
private def box19941_21_gram117_run32 : Option (Grid 12) := box19941_21_gram117_run32Rows.map Grid.ofRows
private theorem box19941_21_gram117_run32_eq : (box19941_21_gram117_run0.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a5876375a1b4a8b371b3b1736532b7a1a3b7a1b76375a1b471b3b173653263b1b7a1)) = box19941_21_gram117_run32 := by decide +kernel

private def box19941_21_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram117_run32.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b4))).map Grid.toRows)
private def box19941_21_gram117_run64 : Option (Grid 12) := box19941_21_gram117_run64Rows.map Grid.ofRows
private theorem box19941_21_gram117_run64_eq : (box19941_21_gram117_run32.bind (run row19941Orientation.signs 32 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b4)) = box19941_21_gram117_run64 := by decide +kernel

private def box19941_21_gram117_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram117_run64.bind (run row19941Orientation.signs 20 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1))).map Grid.toRows)
private def box19941_21_gram117_run96 : Option (Grid 12) := box19941_21_gram117_run96Rows.map Grid.ofRows
private theorem box19941_21_gram117_run96_eq : (box19941_21_gram117_run64.bind (run row19941Orientation.signs 20 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1)) = box19941_21_gram117_run96 := by decide +kernel

private theorem box19941_21_gram117_run : box19941_21_gram116_left.bind (run row19941Orientation.signs 116 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a5876375a1b4a8b371b3b1736532b7a1a3b7a1b76375a1b471b3b173653263b1b7a1b671b73161b075ba85b7a1b76175a1b487b371b3b173b0736532a5b1b7a1b6716571703161b075ba71b38573b07370b1b7a171bab7a481b374b1b671b731b031) = box19941_21_gram117_run96 :=
  run_from_eq row19941Orientation.signs 32 84 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a5876375a1b4a8b371b3b1736532b7a1a3b7a1b76375a1b471b3b173653263b1b7a1b671b73161b075ba85b7a1b76175a1b487b371b3b173b0736532a5b1b7a1b6716571703161b075ba71b38573b07370b1b7a171bab7a481b374b1b671b731b031 box19941_21_gram117_run0_eq (run_from_eq row19941Orientation.signs 32 52 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a5876375a1b4a8b371b3b1736532b7a1a3b7a1b76375a1b471b3b173653263b1b7a1 box19941_21_gram117_run32_eq (run_from_eq row19941Orientation.signs 32 20 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b4 box19941_21_gram117_run64_eq (box19941_21_gram117_run96_eq)))

private def box19941_21_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram117_run96 0 0 4 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram117_left : Option (Grid 12) := box19941_21_gram117_leftRows.map Grid.ofRows
private theorem box19941_21_gram117_left_eq : splitChild? row19941Orientation.signs box19941_21_gram117_run96 0 0 4 11 (82107188418114) false = box19941_21_gram117_left := by decide +kernel

private def box19941_21_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram117_run96 0 0 4 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram117_right : Option (Grid 12) := box19941_21_gram117_rightRows.map Grid.ofRows
private theorem box19941_21_gram117_right_eq : splitChild? row19941Orientation.signs box19941_21_gram117_run96 0 0 4 11 (82107188418114) true = box19941_21_gram117_right := by decide +kernel

private def box19941_21_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram117_left.bind (run row19941Orientation.signs 32 0x642060b8b698649884b78496427686758694b974976487b36052653274b164b172b142b140b1b7a1b6715071b731b031803161b0b640b21075ba74ba649885b784b7867563756175a1b471b4869487b3b1738173b07360526532a5b174b164b160b140b1b7a1b6715071b731b03184b075ba74ba85b784b7b67563756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031))).map Grid.toRows)
private def box19941_21_gram118_run0 : Option (Grid 12) := box19941_21_gram118_run0Rows.map Grid.ofRows
private theorem box19941_21_gram118_run0_eq : (box19941_21_gram117_left.bind (run row19941Orientation.signs 32 0x642060b8b698649884b78496427686758694b974976487b36052653274b164b172b142b140b1b7a1b6715071b731b031803161b0b640b21075ba74ba649885b784b7867563756175a1b471b4869487b3b1738173b07360526532a5b174b164b160b140b1b7a1b6715071b731b03184b075ba74ba85b784b7b67563756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031)) = box19941_21_gram118_run0 := by decide +kernel

private def box19941_21_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram118_run0.bind (run row19941Orientation.signs 32 0x642060b8b698649884b78496427686758694b974976487b36052653274b164b172b142b140b1b7a1b6715071b731b031803161b0b640b21075ba74ba649885b784b7867563756175a1b471b4869487b3b1738173b07360526532))).map Grid.toRows)
private def box19941_21_gram118_run32 : Option (Grid 12) := box19941_21_gram118_run32Rows.map Grid.ofRows
private theorem box19941_21_gram118_run32_eq : (box19941_21_gram118_run0.bind (run row19941Orientation.signs 32 0x642060b8b698649884b78496427686758694b974976487b36052653274b164b172b142b140b1b7a1b6715071b731b031803161b0b640b21075ba74ba649885b784b7867563756175a1b471b4869487b3b1738173b07360526532)) = box19941_21_gram118_run32 := by decide +kernel

private def box19941_21_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram118_run32.bind (run row19941Orientation.signs 13 0x642060b8b698649884b78496427686758694b974976487b36052))).map Grid.toRows)
private def box19941_21_gram118_run64 : Option (Grid 12) := box19941_21_gram118_run64Rows.map Grid.ofRows
private theorem box19941_21_gram118_run64_eq : (box19941_21_gram118_run32.bind (run row19941Orientation.signs 13 0x642060b8b698649884b78496427686758694b974976487b36052)) = box19941_21_gram118_run64 := by decide +kernel

private theorem box19941_21_gram118_run : box19941_21_gram117_left.bind (run row19941Orientation.signs 77 0x642060b8b698649884b78496427686758694b974976487b36052653274b164b172b142b140b1b7a1b6715071b731b031803161b0b640b21075ba74ba649885b784b7867563756175a1b471b4869487b3b1738173b07360526532a5b174b164b160b140b1b7a1b6715071b731b03184b075ba74ba85b784b7b67563756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031) = box19941_21_gram118_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x642060b8b698649884b78496427686758694b974976487b36052653274b164b172b142b140b1b7a1b6715071b731b031803161b0b640b21075ba74ba649885b784b7867563756175a1b471b4869487b3b1738173b07360526532a5b174b164b160b140b1b7a1b6715071b731b03184b075ba74ba85b784b7b67563756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031 box19941_21_gram118_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x642060b8b698649884b78496427686758694b974976487b36052653274b164b172b142b140b1b7a1b6715071b731b031803161b0b640b21075ba74ba649885b784b7867563756175a1b471b4869487b3b1738173b07360526532 box19941_21_gram118_run32_eq (box19941_21_gram118_run64_eq))

def box19941_21_gram118 : Tree 12 := .close 77 0x642060b8b698649884b78496427686758694b974976487b36052653274b164b172b142b140b1b7a1b6715071b731b031803161b0b640b21075ba74ba649885b784b7867563756175a1b471b4869487b3b1738173b07360526532a5b174b164b160b140b1b7a1b6715071b731b03184b075ba74ba85b784b7b67563756175a1b471b4b7a487b3b173b0736152653274b140b1b7a1b731b0318031
private theorem box19941_21_gram118_checked : box19941_21_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram118_run (by decide +kernel)

private def box19941_21_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram117_right.bind (run row19941Orientation.signs 2 0xb74174ba))).map Grid.toRows)
private def box19941_21_gram119_run0 : Option (Grid 12) := box19941_21_gram119_run0Rows.map Grid.ofRows
private theorem box19941_21_gram119_run0_eq : (box19941_21_gram117_right.bind (run row19941Orientation.signs 2 0xb74174ba)) = box19941_21_gram119_run0 := by decide +kernel

private theorem box19941_21_gram119_run : box19941_21_gram117_right.bind (run row19941Orientation.signs 2 0xb74174ba) = box19941_21_gram119_run0 :=
  box19941_21_gram119_run0_eq

def box19941_21_gram119 : Tree 12 := .close 2 0xb74174ba
private theorem box19941_21_gram119_checked : box19941_21_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram119_run (by decide +kernel)

def box19941_21_gram117 : Tree 12 := .split 116 0x75ba74baa1b76375a1b471b3b17381736532b7a1b73175baa1b76375a1b487b371b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b73175baa1b76375a1b471b3b1736532b7a1b731a1b76375a1b471b3b1736532b7a1b73175baa1b7a5876375a1b4a8b371b3b1736532b7a1a3b7a1b76375a1b471b3b173653263b1b7a1b671b73161b075ba85b7a1b76175a1b487b371b3b173b0736532a5b1b7a1b6716571703161b075ba71b38573b07370b1b7a171bab7a481b374b1b671b731b031 4 11 (82107188418114) box19941_21_gram118 box19941_21_gram119
private theorem box19941_21_gram117_checked : box19941_21_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram116_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram117_run box19941_21_gram117_left_eq box19941_21_gram117_right_eq box19941_21_gram118_checked box19941_21_gram119_checked

private def box19941_21_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram116_right.bind (run row19941Orientation.signs 3 0x43b081b0b031))).map Grid.toRows)
private def box19941_21_gram120_run0 : Option (Grid 12) := box19941_21_gram120_run0Rows.map Grid.ofRows
private theorem box19941_21_gram120_run0_eq : (box19941_21_gram116_right.bind (run row19941Orientation.signs 3 0x43b081b0b031)) = box19941_21_gram120_run0 := by decide +kernel

private theorem box19941_21_gram120_run : box19941_21_gram116_right.bind (run row19941Orientation.signs 3 0x43b081b0b031) = box19941_21_gram120_run0 :=
  box19941_21_gram120_run0_eq

private def box19941_21_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram120_run0 0 0 4 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram120_left : Option (Grid 12) := box19941_21_gram120_leftRows.map Grid.ofRows
private theorem box19941_21_gram120_left_eq : splitChild? row19941Orientation.signs box19941_21_gram120_run0 0 0 4 11 (82107188418114) false = box19941_21_gram120_left := by decide +kernel

private def box19941_21_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram120_run0 0 0 4 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram120_right : Option (Grid 12) := box19941_21_gram120_rightRows.map Grid.ofRows
private theorem box19941_21_gram120_right_eq : splitChild? row19941Orientation.signs box19941_21_gram120_run0 0 0 4 11 (82107188418114) true = box19941_21_gram120_right := by decide +kernel

private def box19941_21_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram120_left.bind (run row19941Orientation.signs 12 0x653263206052657150b471b3b07370b1b7a14051a1b454b1))).map Grid.toRows)
private def box19941_21_gram121_run0 : Option (Grid 12) := box19941_21_gram121_run0Rows.map Grid.ofRows
private theorem box19941_21_gram121_run0_eq : (box19941_21_gram120_left.bind (run row19941Orientation.signs 12 0x653263206052657150b471b3b07370b1b7a14051a1b454b1)) = box19941_21_gram121_run0 := by decide +kernel

private theorem box19941_21_gram121_run : box19941_21_gram120_left.bind (run row19941Orientation.signs 12 0x653263206052657150b471b3b07370b1b7a14051a1b454b1) = box19941_21_gram121_run0 :=
  box19941_21_gram121_run0_eq

private def box19941_21_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram121_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram121_left : Option (Grid 12) := box19941_21_gram121_leftRows.map Grid.ofRows
private theorem box19941_21_gram121_left_eq : splitChild? row19941Orientation.signs box19941_21_gram121_run0 0 0 1 11 (36381919437510) false = box19941_21_gram121_left := by decide +kernel

private def box19941_21_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram121_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram121_right : Option (Grid 12) := box19941_21_gram121_rightRows.map Grid.ofRows
private theorem box19941_21_gram121_right_eq : splitChild? row19941Orientation.signs box19941_21_gram121_run0 0 0 1 11 (36381919437510) true = box19941_21_gram121_right := by decide +kernel

private def box19941_21_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram121_left.bind (run row19941Orientation.signs 32 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b371b3b07372536052653260b140b1b7a1b671504161b03240643075ba6375617571b3b073425321536532603263b140b1b7a1b67161b0324075ba617571b3b0734253b652605265326032a5b185b170b1b7a1b671504161b03240b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210))).map Grid.toRows)
private def box19941_21_gram122_run0 : Option (Grid 12) := box19941_21_gram122_run0Rows.map Grid.ofRows
private theorem box19941_21_gram122_run0_eq : (box19941_21_gram121_left.bind (run row19941Orientation.signs 32 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b371b3b07372536052653260b140b1b7a1b671504161b03240643075ba6375617571b3b073425321536532603263b140b1b7a1b67161b0324075ba617571b3b0734253b652605265326032a5b185b170b1b7a1b671504161b03240b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210)) = box19941_21_gram122_run0 := by decide +kernel

private def box19941_21_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram122_run0.bind (run row19941Orientation.signs 32 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b371b3b07372536052653260b140b1b7a1b671504161b03240643075ba6375617571b3b073425321536532603263b140b1b7a1b67161b0324075ba617571b3b073))).map Grid.toRows)
private def box19941_21_gram122_run32 : Option (Grid 12) := box19941_21_gram122_run32Rows.map Grid.ofRows
private theorem box19941_21_gram122_run32_eq : (box19941_21_gram122_run0.bind (run row19941Orientation.signs 32 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b371b3b07372536052653260b140b1b7a1b671504161b03240643075ba6375617571b3b073425321536532603263b140b1b7a1b67161b0324075ba617571b3b073)) = box19941_21_gram122_run32 := by decide +kernel

private def box19941_21_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram122_run32.bind (run row19941Orientation.signs 32 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b3))).map Grid.toRows)
private def box19941_21_gram122_run64 : Option (Grid 12) := box19941_21_gram122_run64Rows.map Grid.ofRows
private theorem box19941_21_gram122_run64_eq : (box19941_21_gram122_run32.bind (run row19941Orientation.signs 32 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b3)) = box19941_21_gram122_run64 := by decide +kernel

private def box19941_21_gram122_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram122_run64.bind (run row19941Orientation.signs 16 0x654353624362653242b15341543121b043606340b24032406498849642768675))).map Grid.toRows)
private def box19941_21_gram122_run96 : Option (Grid 12) := box19941_21_gram122_run96Rows.map Grid.ofRows
private theorem box19941_21_gram122_run96_eq : (box19941_21_gram122_run64.bind (run row19941Orientation.signs 16 0x654353624362653242b15341543121b043606340b24032406498849642768675)) = box19941_21_gram122_run96 := by decide +kernel

private theorem box19941_21_gram122_run : box19941_21_gram121_left.bind (run row19941Orientation.signs 112 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b371b3b07372536052653260b140b1b7a1b671504161b03240643075ba6375617571b3b073425321536532603263b140b1b7a1b67161b0324075ba617571b3b0734253b652605265326032a5b185b170b1b7a1b671504161b03240b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210) = box19941_21_gram122_run96 :=
  run_from_eq row19941Orientation.signs 32 80 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b371b3b07372536052653260b140b1b7a1b671504161b03240643075ba6375617571b3b073425321536532603263b140b1b7a1b67161b0324075ba617571b3b0734253b652605265326032a5b185b170b1b7a1b671504161b03240b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210 box19941_21_gram122_run0_eq (run_from_eq row19941Orientation.signs 32 48 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b371b3b07372536052653260b140b1b7a1b671504161b03240643075ba6375617571b3b073425321536532603263b140b1b7a1b67161b0324075ba617571b3b073 box19941_21_gram122_run32_eq (run_from_eq row19941Orientation.signs 32 16 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b3 box19941_21_gram122_run64_eq (box19941_21_gram122_run96_eq)))

def box19941_21_gram122 : Tree 12 := .close 112 0x654353624362653242b15341543121b043606340b2403240649884964276867586946043653274b172b16430b21075ba649886756375869487b36052653260b140b1b7a1b671504161b021b03240643075ba6498b675867563756175869487b371b3b07372536052653260b140b1b7a1b671504161b03240643075ba6375617571b3b073425321536532603263b140b1b7a1b67161b0324075ba617571b3b0734253b652605265326032a5b185b170b1b7a1b671504161b03240b21075ba74baa1b484b381b371b34253b6526052a5b154b143b150b140b1b671b731b031b210
private theorem box19941_21_gram122_checked : box19941_21_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram122_run (by decide +kernel)

private def box19941_21_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram121_right.bind (run row19941Orientation.signs 32 0x21977296927671b59785976591849574927487b385b3975372534253715395439243653275b174b153b1b7a15371b7514351753184b021b0324075ba74baa5b785b742b571b5637575b4a1b495a4938487b384b374b381b371b380b3b073a5b174b154b143b140b1b7a1b051b731))).map Grid.toRows)
private def box19941_21_gram123_run0 : Option (Grid 12) := box19941_21_gram123_run0Rows.map Grid.ofRows
private theorem box19941_21_gram123_run0_eq : (box19941_21_gram121_right.bind (run row19941Orientation.signs 32 0x21977296927671b59785976591849574927487b385b3975372534253715395439243653275b174b153b1b7a15371b7514351753184b021b0324075ba74baa5b785b742b571b5637575b4a1b495a4938487b384b374b381b371b380b3b073a5b174b154b143b140b1b7a1b051b731)) = box19941_21_gram123_run0 := by decide +kernel

private def box19941_21_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram123_run0.bind (run row19941Orientation.signs 23 0x21977296927671b59785976591849574927487b385b3975372534253715395439243653275b174b153b1b7a15371))).map Grid.toRows)
private def box19941_21_gram123_run32 : Option (Grid 12) := box19941_21_gram123_run32Rows.map Grid.ofRows
private theorem box19941_21_gram123_run32_eq : (box19941_21_gram123_run0.bind (run row19941Orientation.signs 23 0x21977296927671b59785976591849574927487b385b3975372534253715395439243653275b174b153b1b7a15371)) = box19941_21_gram123_run32 := by decide +kernel

private theorem box19941_21_gram123_run : box19941_21_gram121_right.bind (run row19941Orientation.signs 55 0x21977296927671b59785976591849574927487b385b3975372534253715395439243653275b174b153b1b7a15371b7514351753184b021b0324075ba74baa5b785b742b571b5637575b4a1b495a4938487b384b374b381b371b380b3b073a5b174b154b143b140b1b7a1b051b731) = box19941_21_gram123_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x21977296927671b59785976591849574927487b385b3975372534253715395439243653275b174b153b1b7a15371b7514351753184b021b0324075ba74baa5b785b742b571b5637575b4a1b495a4938487b384b374b381b371b380b3b073a5b174b154b143b140b1b7a1b051b731 box19941_21_gram123_run0_eq (box19941_21_gram123_run32_eq)

def box19941_21_gram123 : Tree 12 := .close 55 0x21977296927671b59785976591849574927487b385b3975372534253715395439243653275b174b153b1b7a15371b7514351753184b021b0324075ba74baa5b785b742b571b5637575b4a1b495a4938487b384b374b381b371b380b3b073a5b174b154b143b140b1b7a1b051b731
private theorem box19941_21_gram123_checked : box19941_21_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram123_run (by decide +kernel)

def box19941_21_gram121 : Tree 12 := .split 12 0x653263206052657150b471b3b07370b1b7a14051a1b454b1 1 11 (36381919437510) box19941_21_gram122 box19941_21_gram123
private theorem box19941_21_gram121_checked : box19941_21_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram121_run box19941_21_gram121_left_eq box19941_21_gram121_right_eq box19941_21_gram122_checked box19941_21_gram123_checked

private def box19941_21_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram120_right.bind (run row19941Orientation.signs 32 0x637561756152b0526532b675637565326375653263756532b6716375653263756532637565326370b21075ba6052a5717031617550b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_21_gram124_run0 : Option (Grid 12) := box19941_21_gram124_run0Rows.map Grid.ofRows
private theorem box19941_21_gram124_run0_eq : (box19941_21_gram120_right.bind (run row19941Orientation.signs 32 0x637561756152b0526532b675637565326375653263756532b6716375653263756532637565326370b21075ba6052a5717031617550b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1)) = box19941_21_gram124_run0 := by decide +kernel

private def box19941_21_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram124_run0.bind (run row19941Orientation.signs 9 0x637561756152b0526532b675637565326375))).map Grid.toRows)
private def box19941_21_gram124_run32 : Option (Grid 12) := box19941_21_gram124_run32Rows.map Grid.ofRows
private theorem box19941_21_gram124_run32_eq : (box19941_21_gram124_run0.bind (run row19941Orientation.signs 9 0x637561756152b0526532b675637565326375)) = box19941_21_gram124_run32 := by decide +kernel

private theorem box19941_21_gram124_run : box19941_21_gram120_right.bind (run row19941Orientation.signs 41 0x637561756152b0526532b675637565326375653263756532b6716375653263756532637565326370b21075ba6052a5717031617550b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1) = box19941_21_gram124_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x637561756152b0526532b675637565326375653263756532b6716375653263756532637565326370b21075ba6052a5717031617550b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1 box19941_21_gram124_run0_eq (box19941_21_gram124_run32_eq)

private def box19941_21_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram124_run32 0 0 1 11 (36375197941958) false).map Grid.toRows)
private def box19941_21_gram124_left : Option (Grid 12) := box19941_21_gram124_leftRows.map Grid.ofRows
private theorem box19941_21_gram124_left_eq : splitChild? row19941Orientation.signs box19941_21_gram124_run32 0 0 1 11 (36375197941958) false = box19941_21_gram124_left := by decide +kernel

private def box19941_21_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram124_run32 0 0 1 11 (36375197941958) true).map Grid.toRows)
private def box19941_21_gram124_right : Option (Grid 12) := box19941_21_gram124_rightRows.map Grid.ofRows
private theorem box19941_21_gram124_right_eq : splitChild? row19941Orientation.signs box19941_21_gram124_run32 0 0 1 11 (36375197941958) true = box19941_21_gram124_right := by decide +kernel

private def box19941_21_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram124_left.bind (run row19941Orientation.signs 32 0x649884968675869487b36532b7a13240643075ba649885b786756375869487b371b3425360526532a5b160b140b1b7a1b67150413240643075ba85b7b67563756175a1b487b384b371b3b0734253615260526532a5b154b143b160b150b140b1b7a1b671b731b03121b0b210))).map Grid.toRows)
private def box19941_21_gram125_run0 : Option (Grid 12) := box19941_21_gram125_run0Rows.map Grid.ofRows
private theorem box19941_21_gram125_run0_eq : (box19941_21_gram124_left.bind (run row19941Orientation.signs 32 0x649884968675869487b36532b7a13240643075ba649885b786756375869487b371b3425360526532a5b160b140b1b7a1b67150413240643075ba85b7b67563756175a1b487b384b371b3b0734253615260526532a5b154b143b160b150b140b1b7a1b671b731b03121b0b210)) = box19941_21_gram125_run0 := by decide +kernel

private def box19941_21_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram125_run0.bind (run row19941Orientation.signs 22 0x649884968675869487b36532b7a13240643075ba649885b786756375869487b371b3425360526532a5b160b1))).map Grid.toRows)
private def box19941_21_gram125_run32 : Option (Grid 12) := box19941_21_gram125_run32Rows.map Grid.ofRows
private theorem box19941_21_gram125_run32_eq : (box19941_21_gram125_run0.bind (run row19941Orientation.signs 22 0x649884968675869487b36532b7a13240643075ba649885b786756375869487b371b3425360526532a5b160b1)) = box19941_21_gram125_run32 := by decide +kernel

private theorem box19941_21_gram125_run : box19941_21_gram124_left.bind (run row19941Orientation.signs 54 0x649884968675869487b36532b7a13240643075ba649885b786756375869487b371b3425360526532a5b160b140b1b7a1b67150413240643075ba85b7b67563756175a1b487b384b371b3b0734253615260526532a5b154b143b160b150b140b1b7a1b671b731b03121b0b210) = box19941_21_gram125_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x649884968675869487b36532b7a13240643075ba649885b786756375869487b371b3425360526532a5b160b140b1b7a1b67150413240643075ba85b7b67563756175a1b487b384b371b3b0734253615260526532a5b154b143b160b150b140b1b7a1b671b731b03121b0b210 box19941_21_gram125_run0_eq (box19941_21_gram125_run32_eq)

def box19941_21_gram125 : Tree 12 := .close 54 0x649884968675869487b36532b7a13240643075ba649885b786756375869487b371b3425360526532a5b160b140b1b7a1b67150413240643075ba85b7b67563756175a1b487b384b371b3b0734253615260526532a5b154b143b160b150b140b1b7a1b671b731b03121b0b210
private theorem box19941_21_gram125_checked : box19941_21_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram124_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram125_run (by decide +kernel)

private def box19941_21_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram124_right.bind (run row19941Orientation.signs 8 0x10b550b4b07354b170b1b7a1b051b731))).map Grid.toRows)
private def box19941_21_gram126_run0 : Option (Grid 12) := box19941_21_gram126_run0Rows.map Grid.ofRows
private theorem box19941_21_gram126_run0_eq : (box19941_21_gram124_right.bind (run row19941Orientation.signs 8 0x10b550b4b07354b170b1b7a1b051b731)) = box19941_21_gram126_run0 := by decide +kernel

private theorem box19941_21_gram126_run : box19941_21_gram124_right.bind (run row19941Orientation.signs 8 0x10b550b4b07354b170b1b7a1b051b731) = box19941_21_gram126_run0 :=
  box19941_21_gram126_run0_eq

def box19941_21_gram126 : Tree 12 := .close 8 0x10b550b4b07354b170b1b7a1b051b731
private theorem box19941_21_gram126_checked : box19941_21_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram124_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram126_run (by decide +kernel)

def box19941_21_gram124 : Tree 12 := .split 41 0x637561756152b0526532b675637565326375653263756532b6716375653263756532637565326370b21075ba6052a5717031617550b471b3b07340b1b7a16571703175ba71b3b073a5b170b1b7a1a1b454b1 1 11 (36375197941958) box19941_21_gram125 box19941_21_gram126
private theorem box19941_21_gram124_checked : box19941_21_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram120_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram124_run box19941_21_gram124_left_eq box19941_21_gram124_right_eq box19941_21_gram125_checked box19941_21_gram126_checked

def box19941_21_gram120 : Tree 12 := .split 3 0x43b081b0b031 4 11 (82107188418114) box19941_21_gram121 box19941_21_gram124
private theorem box19941_21_gram120_checked : box19941_21_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram120_run box19941_21_gram120_left_eq box19941_21_gram120_right_eq box19941_21_gram121_checked box19941_21_gram124_checked

def box19941_21_gram116 : Tree 12 := .split 7 0x74baa1b4b652b052a5b1b251b731 3 11 (-127832457398718) box19941_21_gram117 box19941_21_gram120
private theorem box19941_21_gram116_checked : box19941_21_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram116_run box19941_21_gram116_left_eq box19941_21_gram116_right_eq box19941_21_gram117_checked box19941_21_gram120_checked

private def box19941_21_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram115_right.bind (run row19941Orientation.signs 4 0x74ba71baa1b4b731))).map Grid.toRows)
private def box19941_21_gram127_run0 : Option (Grid 12) := box19941_21_gram127_run0Rows.map Grid.ofRows
private theorem box19941_21_gram127_run0_eq : (box19941_21_gram115_right.bind (run row19941Orientation.signs 4 0x74ba71baa1b4b731)) = box19941_21_gram127_run0 := by decide +kernel

private theorem box19941_21_gram127_run : box19941_21_gram115_right.bind (run row19941Orientation.signs 4 0x74ba71baa1b4b731) = box19941_21_gram127_run0 :=
  box19941_21_gram127_run0_eq

private def box19941_21_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram127_run0 0 0 1 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram127_left : Option (Grid 12) := box19941_21_gram127_leftRows.map Grid.ofRows
private theorem box19941_21_gram127_left_eq : splitChild? row19941Orientation.signs box19941_21_gram127_run0 0 0 1 11 (59244553927812) false = box19941_21_gram127_left := by decide +kernel

private def box19941_21_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram127_run0 0 0 1 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram127_right : Option (Grid 12) := box19941_21_gram127_rightRows.map Grid.ofRows
private theorem box19941_21_gram127_right_eq : splitChild? row19941Orientation.signs box19941_21_gram127_run0 0 0 1 11 (59244553927812) true = box19941_21_gram127_right := by decide +kernel

private def box19941_21_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram127_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_21_gram128_run0 : Option (Grid 12) := box19941_21_gram128_run0Rows.map Grid.ofRows
private theorem box19941_21_gram128_run0_eq : (box19941_21_gram127_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731)) = box19941_21_gram128_run0 := by decide +kernel

private theorem box19941_21_gram128_run : box19941_21_gram127_left.bind (run row19941Orientation.signs 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731) = box19941_21_gram128_run0 :=
  box19941_21_gram128_run0_eq

def box19941_21_gram128 : Tree 12 := .close 9 0xa17474b1b7a174ba71baa1b4b7a474b1b731
private theorem box19941_21_gram128_checked : box19941_21_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram127_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram128_run (by decide +kernel)

private def box19941_21_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram127_right.bind (run row19941Orientation.signs 4 0x71bab1a7a1b4b731))).map Grid.toRows)
private def box19941_21_gram129_run0 : Option (Grid 12) := box19941_21_gram129_run0Rows.map Grid.ofRows
private theorem box19941_21_gram129_run0_eq : (box19941_21_gram127_right.bind (run row19941Orientation.signs 4 0x71bab1a7a1b4b731)) = box19941_21_gram129_run0 := by decide +kernel

private theorem box19941_21_gram129_run : box19941_21_gram127_right.bind (run row19941Orientation.signs 4 0x71bab1a7a1b4b731) = box19941_21_gram129_run0 :=
  box19941_21_gram129_run0_eq

def box19941_21_gram129 : Tree 12 := .close 4 0x71bab1a7a1b4b731
private theorem box19941_21_gram129_checked : box19941_21_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram129_run (by decide +kernel)

def box19941_21_gram127 : Tree 12 := .split 4 0x74ba71baa1b4b731 1 11 (59244553927812) box19941_21_gram128 box19941_21_gram129
private theorem box19941_21_gram127_checked : box19941_21_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram127_run box19941_21_gram127_left_eq box19941_21_gram127_right_eq box19941_21_gram128_checked box19941_21_gram129_checked

def box19941_21_gram115 : Tree 12 := .split 0 0x0 1 11 (47813236682661) box19941_21_gram116 box19941_21_gram127
private theorem box19941_21_gram115_checked : box19941_21_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram115_run box19941_21_gram115_left_eq box19941_21_gram115_right_eq box19941_21_gram116_checked box19941_21_gram127_checked

private def box19941_21_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram114_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_21_gram130_run0 : Option (Grid 12) := box19941_21_gram130_run0Rows.map Grid.ofRows
private theorem box19941_21_gram130_run0_eq : (box19941_21_gram114_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_21_gram130_run0 := by decide +kernel

private theorem box19941_21_gram130_run : box19941_21_gram114_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_21_gram130_run0 :=
  box19941_21_gram130_run0_eq

private def box19941_21_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram130_run0 0 0 1 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram130_left : Option (Grid 12) := box19941_21_gram130_leftRows.map Grid.ofRows
private theorem box19941_21_gram130_left_eq : splitChild? row19941Orientation.signs box19941_21_gram130_run0 0 0 1 11 (47813236682661) false = box19941_21_gram130_left := by decide +kernel

private def box19941_21_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram130_run0 0 0 1 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram130_right : Option (Grid 12) := box19941_21_gram130_rightRows.map Grid.ofRows
private theorem box19941_21_gram130_right_eq : splitChild? row19941Orientation.signs box19941_21_gram130_run0 0 0 1 11 (47813236682661) true = box19941_21_gram130_right := by decide +kernel

private def box19941_21_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram130_left.bind (run row19941Orientation.signs 9 0xb7a1657143b770b475b371b3b073b7a1a1b4))).map Grid.toRows)
private def box19941_21_gram131_run0 : Option (Grid 12) := box19941_21_gram131_run0Rows.map Grid.ofRows
private theorem box19941_21_gram131_run0_eq : (box19941_21_gram130_left.bind (run row19941Orientation.signs 9 0xb7a1657143b770b475b371b3b073b7a1a1b4)) = box19941_21_gram131_run0 := by decide +kernel

private theorem box19941_21_gram131_run : box19941_21_gram130_left.bind (run row19941Orientation.signs 9 0xb7a1657143b770b475b371b3b073b7a1a1b4) = box19941_21_gram131_run0 :=
  box19941_21_gram131_run0_eq

private def box19941_21_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram131_run0 0 0 3 11 (-127832457398718) false).map Grid.toRows)
private def box19941_21_gram131_left : Option (Grid 12) := box19941_21_gram131_leftRows.map Grid.ofRows
private theorem box19941_21_gram131_left_eq : splitChild? row19941Orientation.signs box19941_21_gram131_run0 0 0 3 11 (-127832457398718) false = box19941_21_gram131_left := by decide +kernel

private def box19941_21_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram131_run0 0 0 3 11 (-127832457398718) true).map Grid.toRows)
private def box19941_21_gram131_right : Option (Grid 12) := box19941_21_gram131_rightRows.map Grid.ofRows
private theorem box19941_21_gram131_right_eq : splitChild? row19941Orientation.signs box19941_21_gram131_run0 0 0 3 11 (-127832457398718) true = box19941_21_gram131_right := by decide +kernel

private def box19941_21_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram131_left.bind (run row19941Orientation.signs 7 0x41baa1b7b1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_21_gram132_run0 : Option (Grid 12) := box19941_21_gram132_run0Rows.map Grid.ofRows
private theorem box19941_21_gram132_run0_eq : (box19941_21_gram131_left.bind (run row19941Orientation.signs 7 0x41baa1b7b1a7a1b471b3b173b731)) = box19941_21_gram132_run0 := by decide +kernel

private theorem box19941_21_gram132_run : box19941_21_gram131_left.bind (run row19941Orientation.signs 7 0x41baa1b7b1a7a1b471b3b173b731) = box19941_21_gram132_run0 :=
  box19941_21_gram132_run0_eq

def box19941_21_gram132 : Tree 12 := .close 7 0x41baa1b7b1a7a1b471b3b173b731
private theorem box19941_21_gram132_checked : box19941_21_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram132_run (by decide +kernel)

private def box19941_21_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram131_right.bind (run row19941Orientation.signs 28 0x54b76375a1b471b3b173b052653263756532637575b4653274b1b7a1b21054b775b4a1b471b3b173b07374ba54b7b7a1b7316370703171b3))).map Grid.toRows)
private def box19941_21_gram133_run0 : Option (Grid 12) := box19941_21_gram133_run0Rows.map Grid.ofRows
private theorem box19941_21_gram133_run0_eq : (box19941_21_gram131_right.bind (run row19941Orientation.signs 28 0x54b76375a1b471b3b173b052653263756532637575b4653274b1b7a1b21054b775b4a1b471b3b173b07374ba54b7b7a1b7316370703171b3)) = box19941_21_gram133_run0 := by decide +kernel

private theorem box19941_21_gram133_run : box19941_21_gram131_right.bind (run row19941Orientation.signs 28 0x54b76375a1b471b3b173b052653263756532637575b4653274b1b7a1b21054b775b4a1b471b3b173b07374ba54b7b7a1b7316370703171b3) = box19941_21_gram133_run0 :=
  box19941_21_gram133_run0_eq

private def box19941_21_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram133_run0 0 0 4 11 (104969822908416) false).map Grid.toRows)
private def box19941_21_gram133_left : Option (Grid 12) := box19941_21_gram133_leftRows.map Grid.ofRows
private theorem box19941_21_gram133_left_eq : splitChild? row19941Orientation.signs box19941_21_gram133_run0 0 0 4 11 (104969822908416) false = box19941_21_gram133_left := by decide +kernel

private def box19941_21_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram133_run0 0 0 4 11 (104969822908416) true).map Grid.toRows)
private def box19941_21_gram133_right : Option (Grid 12) := box19941_21_gram133_rightRows.map Grid.ofRows
private theorem box19941_21_gram133_right_eq : splitChild? row19941Orientation.signs box19941_21_gram133_run0 0 0 4 11 (104969822908416) true = box19941_21_gram133_right := by decide +kernel

private def box19941_21_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram133_left.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b07372532153b05260526532a5b174b143b140b1b7a1a57153715071b731703121b0b21074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b7317031b21074ba54b7637575b4a1b471b3b173b073b052653274b1b7a1b731b210))).map Grid.toRows)
private def box19941_21_gram134_run0 : Option (Grid 12) := box19941_21_gram134_run0Rows.map Grid.ofRows
private theorem box19941_21_gram134_run0_eq : (box19941_21_gram133_left.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b07372532153b05260526532a5b174b143b140b1b7a1a57153715071b731703121b0b21074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b7317031b21074ba54b7637575b4a1b471b3b173b073b052653274b1b7a1b731b210)) = box19941_21_gram134_run0 := by decide +kernel

private def box19941_21_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram134_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b07372532153b05260526532a5b174b143b140b1b7a1a57153715071b731703121b0b210))).map Grid.toRows)
private def box19941_21_gram134_run32 : Option (Grid 12) := box19941_21_gram134_run32Rows.map Grid.ofRows
private theorem box19941_21_gram134_run32_eq : (box19941_21_gram134_run0.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b07372532153b05260526532a5b174b143b140b1b7a1a57153715071b731703121b0b210)) = box19941_21_gram134_run32 := by decide +kernel

private def box19941_21_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram134_run32.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b21072103210))).map Grid.toRows)
private def box19941_21_gram134_run64 : Option (Grid 12) := box19941_21_gram134_run64Rows.map Grid.ofRows
private theorem box19941_21_gram134_run64_eq : (box19941_21_gram134_run32.bind (run row19941Orientation.signs 32 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b21072103210)) = box19941_21_gram134_run64 := by decide +kernel

private def box19941_21_gram134_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram134_run64.bind (run row19941Orientation.signs 5 0x643242b121b043606340))).map Grid.toRows)
private def box19941_21_gram134_run96 : Option (Grid 12) := box19941_21_gram134_run96Rows.map Grid.ofRows
private theorem box19941_21_gram134_run96_eq : (box19941_21_gram134_run64.bind (run row19941Orientation.signs 5 0x643242b121b043606340)) = box19941_21_gram134_run96 := by decide +kernel

private theorem box19941_21_gram134_run : box19941_21_gram133_left.bind (run row19941Orientation.signs 101 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b07372532153b05260526532a5b174b143b140b1b7a1a57153715071b731703121b0b21074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b7317031b21074ba54b7637575b4a1b471b3b173b073b052653274b1b7a1b731b210) = box19941_21_gram134_run96 :=
  run_from_eq row19941Orientation.signs 32 69 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b07372532153b05260526532a5b174b143b140b1b7a1a57153715071b731703121b0b21074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b7317031b21074ba54b7637575b4a1b471b3b173b073b052653274b1b7a1b731b210 box19941_21_gram134_run0_eq (run_from_eq row19941Orientation.signs 32 37 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b07372532153b05260526532a5b174b143b140b1b7a1a57153715071b731703121b0b210 box19941_21_gram134_run32_eq (run_from_eq row19941Orientation.signs 32 5 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b21072103210 box19941_21_gram134_run64_eq (box19941_21_gram134_run96_eq)))

def box19941_21_gram134 : Tree 12 := .close 101 0x643242b121b043606340b2403240649884964276867575b4869487b384b3b173b0734253215360436052653274b143b172b140b1b7a153715071b731b031703121b06430b2107210321075ba74ba649885b784b754b78675637575b4a1b487b384b371b3b173b07372532153b05260526532a5b174b143b140b1b7a1a57153715071b731703121b0b21074ba85b754b7637575b4a1b487b371b3b173b073b0526532a5b174b1b7a1b7317031b21074ba54b7637575b4a1b471b3b173b073b052653274b1b7a1b731b210
private theorem box19941_21_gram134_checked : box19941_21_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram134_run (by decide +kernel)

private def box19941_21_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram133_right.bind (run row19941Orientation.signs 32 0x649884b784968675869487b384b36453653274b143b1b7a154715371754174ba649885b784b754b7a1b78675637575b4a1b487b371b3b173653274b1b7a1b73174ba85b7637575b4a1b487b36532))).map Grid.toRows)
private def box19941_21_gram135_run0 : Option (Grid 12) := box19941_21_gram135_run0Rows.map Grid.ofRows
private theorem box19941_21_gram135_run0_eq : (box19941_21_gram133_right.bind (run row19941Orientation.signs 32 0x649884b784968675869487b384b36453653274b143b1b7a154715371754174ba649885b784b754b7a1b78675637575b4a1b487b371b3b173653274b1b7a1b73174ba85b7637575b4a1b487b36532)) = box19941_21_gram135_run0 := by decide +kernel

private def box19941_21_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram135_run0.bind (run row19941Orientation.signs 7 0x649884b784968675869487b384b3))).map Grid.toRows)
private def box19941_21_gram135_run32 : Option (Grid 12) := box19941_21_gram135_run32Rows.map Grid.ofRows
private theorem box19941_21_gram135_run32_eq : (box19941_21_gram135_run0.bind (run row19941Orientation.signs 7 0x649884b784968675869487b384b3)) = box19941_21_gram135_run32 := by decide +kernel

private theorem box19941_21_gram135_run : box19941_21_gram133_right.bind (run row19941Orientation.signs 39 0x649884b784968675869487b384b36453653274b143b1b7a154715371754174ba649885b784b754b7a1b78675637575b4a1b487b371b3b173653274b1b7a1b73174ba85b7637575b4a1b487b36532) = box19941_21_gram135_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x649884b784968675869487b384b36453653274b143b1b7a154715371754174ba649885b784b754b7a1b78675637575b4a1b487b371b3b173653274b1b7a1b73174ba85b7637575b4a1b487b36532 box19941_21_gram135_run0_eq (box19941_21_gram135_run32_eq)

def box19941_21_gram135 : Tree 12 := .close 39 0x649884b784968675869487b384b36453653274b143b1b7a154715371754174ba649885b784b754b7a1b78675637575b4a1b487b371b3b173653274b1b7a1b73174ba85b7637575b4a1b487b36532
private theorem box19941_21_gram135_checked : box19941_21_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram135_run (by decide +kernel)

def box19941_21_gram133 : Tree 12 := .split 28 0x54b76375a1b471b3b173b052653263756532637575b4653274b1b7a1b21054b775b4a1b471b3b173b07374ba54b7b7a1b7316370703171b3 4 11 (104969822908416) box19941_21_gram134 box19941_21_gram135
private theorem box19941_21_gram133_checked : box19941_21_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram131_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram133_run box19941_21_gram133_left_eq box19941_21_gram133_right_eq box19941_21_gram134_checked box19941_21_gram135_checked

def box19941_21_gram131 : Tree 12 := .split 9 0xb7a1657143b770b475b371b3b073b7a1a1b4 3 11 (-127832457398718) box19941_21_gram132 box19941_21_gram133
private theorem box19941_21_gram131_checked : box19941_21_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram130_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram131_run box19941_21_gram131_left_eq box19941_21_gram131_right_eq box19941_21_gram132_checked box19941_21_gram133_checked

private def box19941_21_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram130_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731))).map Grid.toRows)
private def box19941_21_gram136_run0 : Option (Grid 12) := box19941_21_gram136_run0Rows.map Grid.ofRows
private theorem box19941_21_gram136_run0_eq : (box19941_21_gram130_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731)) = box19941_21_gram136_run0 := by decide +kernel

private theorem box19941_21_gram136_run : box19941_21_gram130_right.bind (run row19941Orientation.signs 6 0x71bab1a7a1b4b7a474b1b731) = box19941_21_gram136_run0 :=
  box19941_21_gram136_run0_eq

def box19941_21_gram136 : Tree 12 := .close 6 0x71bab1a7a1b4b7a474b1b731
private theorem box19941_21_gram136_checked : box19941_21_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram136_run (by decide +kernel)

def box19941_21_gram130 : Tree 12 := .split 1 0x74ba 1 11 (47813236682661) box19941_21_gram131 box19941_21_gram136
private theorem box19941_21_gram130_checked : box19941_21_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram114_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram130_run box19941_21_gram130_left_eq box19941_21_gram130_right_eq box19941_21_gram131_checked box19941_21_gram136_checked

def box19941_21_gram114 : Tree 12 := .split 2 0x817387b3 4 11 (93538505663265) box19941_21_gram115 box19941_21_gram130
private theorem box19941_21_gram114_checked : box19941_21_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram114_run box19941_21_gram114_left_eq box19941_21_gram114_right_eq box19941_21_gram115_checked box19941_21_gram130_checked

def box19941_21_gram112 : Tree 12 := .split 0 0x0 3 11 (-139263774643869) box19941_21_gram113 box19941_21_gram114
theorem box19941_21_gram112_checked : box19941_21_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram112_run box19941_21_gram112_left_eq box19941_21_gram112_right_eq box19941_21_gram113_checked box19941_21_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
