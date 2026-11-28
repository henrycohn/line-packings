module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30208_4_start : Option (Grid 12) := box30208_4_startRows.map Grid.ofRows
private theorem box30208_4_start_eq : (some (angleStart row30208Pattern row30208Cuts (205265626766245, 205635062673177))) = box30208_4_start := by decide +kernel

private def box30208_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_start.bind (run row30208Orientation.signs 24 0x71a593b187ba75ba85b7ba876087a1b571b5b2a582a5a683768387ba75a885b7ba8787ba75a885b7ba8787baba856194))).map Grid.toRows)
private def box30208_4_gram0_run0 : Option (Grid 12) := box30208_4_gram0_run0Rows.map Grid.ofRows
private theorem box30208_4_gram0_run0_eq : (box30208_4_start.bind (run row30208Orientation.signs 24 0x71a593b187ba75ba85b7ba876087a1b571b5b2a582a5a683768387ba75a885b7ba8787ba75a885b7ba8787baba856194)) = box30208_4_gram0_run0 := by decide +kernel

private theorem box30208_4_gram0_run : box30208_4_start.bind (run row30208Orientation.signs 24 0x71a593b187ba75ba85b7ba876087a1b571b5b2a582a5a683768387ba75a885b7ba8787ba75a885b7ba8787baba856194) = box30208_4_gram0_run0 :=
  box30208_4_gram0_run0_eq

private def box30208_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram0_run0 0 0 8 9 (116913699246759) false).map Grid.toRows)
private def box30208_4_gram0_left : Option (Grid 12) := box30208_4_gram0_leftRows.map Grid.ofRows
private theorem box30208_4_gram0_left_eq : splitChild? row30208Orientation.signs box30208_4_gram0_run0 0 0 8 9 (116913699246759) false = box30208_4_gram0_left := by decide +kernel

private def box30208_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram0_run0 0 0 8 9 (116913699246759) true).map Grid.toRows)
private def box30208_4_gram0_right : Option (Grid 12) := box30208_4_gram0_rightRows.map Grid.ofRows
private theorem box30208_4_gram0_right_eq : splitChild? row30208Orientation.signs box30208_4_gram0_run0 0 0 8 9 (116913699246759) true = box30208_4_gram0_right := by decide +kernel

private def box30208_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram0_left.bind (run row30208Orientation.signs 14 0x71a474ba21bab498a198a697618498ba81b9a9b882b585948194a984))).map Grid.toRows)
private def box30208_4_gram1_run0 : Option (Grid 12) := box30208_4_gram1_run0Rows.map Grid.ofRows
private theorem box30208_4_gram1_run0_eq : (box30208_4_gram0_left.bind (run row30208Orientation.signs 14 0x71a474ba21bab498a198a697618498ba81b9a9b882b585948194a984)) = box30208_4_gram1_run0 := by decide +kernel

private theorem box30208_4_gram1_run : box30208_4_gram0_left.bind (run row30208Orientation.signs 14 0x71a474ba21bab498a198a697618498ba81b9a9b882b585948194a984) = box30208_4_gram1_run0 :=
  box30208_4_gram1_run0_eq

private def box30208_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram1_run0 0 0 3 9 (-99984203013723) false).map Grid.toRows)
private def box30208_4_gram1_left : Option (Grid 12) := box30208_4_gram1_leftRows.map Grid.ofRows
private theorem box30208_4_gram1_left_eq : splitChild? row30208Orientation.signs box30208_4_gram1_run0 0 0 3 9 (-99984203013723) false = box30208_4_gram1_left := by decide +kernel

private def box30208_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram1_run0 0 0 3 9 (-99984203013723) true).map Grid.toRows)
private def box30208_4_gram1_right : Option (Grid 12) := box30208_4_gram1_rightRows.map Grid.ofRows
private theorem box30208_4_gram1_right_eq : splitChild? row30208Orientation.signs box30208_4_gram1_run0 0 0 3 9 (-99984203013723) true = box30208_4_gram1_right := by decide +kernel

private def box30208_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram1_left.bind (run row30208Orientation.signs 22 0xba61a6416130312032ba21baa6973196a1868164603276b193b1b691b39161303120321032ba31baa397b391))).map Grid.toRows)
private def box30208_4_gram2_run0 : Option (Grid 12) := box30208_4_gram2_run0Rows.map Grid.ofRows
private theorem box30208_4_gram2_run0_eq : (box30208_4_gram1_left.bind (run row30208Orientation.signs 22 0xba61a6416130312032ba21baa6973196a1868164603276b193b1b691b39161303120321032ba31baa397b391)) = box30208_4_gram2_run0 := by decide +kernel

private theorem box30208_4_gram2_run : box30208_4_gram1_left.bind (run row30208Orientation.signs 22 0xba61a6416130312032ba21baa6973196a1868164603276b193b1b691b39161303120321032ba31baa397b391) = box30208_4_gram2_run0 :=
  box30208_4_gram2_run0_eq

def box30208_4_gram2 : Tree 12 := .close 22 0xba61a6416130312032ba21baa6973196a1868164603276b193b1b691b39161303120321032ba31baa397b391
private theorem box30208_4_gram2_checked : box30208_4_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_4_gram2_run (by decide +kernel)

private def box30208_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram1_right.bind (run row30208Orientation.signs 6 0x72a8729692a882a6a6977693))).map Grid.toRows)
private def box30208_4_gram3_run0 : Option (Grid 12) := box30208_4_gram3_run0Rows.map Grid.ofRows
private theorem box30208_4_gram3_run0_eq : (box30208_4_gram1_right.bind (run row30208Orientation.signs 6 0x72a8729692a882a6a6977693)) = box30208_4_gram3_run0 := by decide +kernel

private theorem box30208_4_gram3_run : box30208_4_gram1_right.bind (run row30208Orientation.signs 6 0x72a8729692a882a6a6977693) = box30208_4_gram3_run0 :=
  box30208_4_gram3_run0_eq

private def box30208_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram3_run0 0 0 3 9 (-58944571470817) false).map Grid.toRows)
private def box30208_4_gram3_left : Option (Grid 12) := box30208_4_gram3_leftRows.map Grid.ofRows
private theorem box30208_4_gram3_left_eq : splitChild? row30208Orientation.signs box30208_4_gram3_run0 0 0 3 9 (-58944571470817) false = box30208_4_gram3_left := by decide +kernel

private def box30208_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram3_run0 0 0 3 9 (-58944571470817) true).map Grid.toRows)
private def box30208_4_gram3_right : Option (Grid 12) := box30208_4_gram3_rightRows.map Grid.ofRows
private theorem box30208_4_gram3_right_eq : splitChild? row30208Orientation.signs box30208_4_gram3_run0 0 0 3 9 (-58944571470817) true = box30208_4_gram3_right := by decide +kernel

private def box30208_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram3_left.bind (run row30208Orientation.signs 32 0xa461a641612021b7a69772967196a98661a4a1647691a681612021b7719661a4816460327120612071ba21b772963296a186718661a48164612092a882a6a1866032612021b7a697608732967693))).map Grid.toRows)
private def box30208_4_gram4_run0 : Option (Grid 12) := box30208_4_gram4_run0Rows.map Grid.ofRows
private theorem box30208_4_gram4_run0_eq : (box30208_4_gram3_left.bind (run row30208Orientation.signs 32 0xa461a641612021b7a69772967196a98661a4a1647691a681612021b7719661a4816460327120612071ba21b772963296a186718661a48164612092a882a6a1866032612021b7a697608732967693)) = box30208_4_gram4_run0 := by decide +kernel

private def box30208_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram4_run0.bind (run row30208Orientation.signs 7 0xa461a641612021b7a69772967196))).map Grid.toRows)
private def box30208_4_gram4_run32 : Option (Grid 12) := box30208_4_gram4_run32Rows.map Grid.ofRows
private theorem box30208_4_gram4_run32_eq : (box30208_4_gram4_run0.bind (run row30208Orientation.signs 7 0xa461a641612021b7a69772967196)) = box30208_4_gram4_run32 := by decide +kernel

private theorem box30208_4_gram4_run : box30208_4_gram3_left.bind (run row30208Orientation.signs 39 0xa461a641612021b7a69772967196a98661a4a1647691a681612021b7719661a4816460327120612071ba21b772963296a186718661a48164612092a882a6a1866032612021b7a697608732967693) = box30208_4_gram4_run32 :=
  run_from_eq row30208Orientation.signs 32 7 0xa461a641612021b7a69772967196a98661a4a1647691a681612021b7719661a4816460327120612071ba21b772963296a186718661a48164612092a882a6a1866032612021b7a697608732967693 box30208_4_gram4_run0_eq (box30208_4_gram4_run32_eq)

def box30208_4_gram4 : Tree 12 := .close 39 0xa461a641612021b7a69772967196a98661a4a1647691a681612021b7719661a4816460327120612071ba21b772963296a186718661a48164612092a882a6a1866032612021b7a697608732967693
private theorem box30208_4_gram4_checked : box30208_4_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30208_4_gram4_run (by decide +kernel)

private def box30208_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram3_right.bind (run row30208Orientation.signs 2 0x93767693))).map Grid.toRows)
private def box30208_4_gram5_run0 : Option (Grid 12) := box30208_4_gram5_run0Rows.map Grid.ofRows
private theorem box30208_4_gram5_run0_eq : (box30208_4_gram3_right.bind (run row30208Orientation.signs 2 0x93767693)) = box30208_4_gram5_run0 := by decide +kernel

private theorem box30208_4_gram5_run : box30208_4_gram3_right.bind (run row30208Orientation.signs 2 0x93767693) = box30208_4_gram5_run0 :=
  box30208_4_gram5_run0_eq

def box30208_4_gram5 : Tree 12 := .close 2 0x93767693
private theorem box30208_4_gram5_checked : box30208_4_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box30208_4_gram5_run (by decide +kernel)

def box30208_4_gram3 : Tree 12 := .split 6 0x72a8729692a882a6a6977693 3 9 (-58944571470817) box30208_4_gram4 box30208_4_gram5
private theorem box30208_4_gram3_checked : box30208_4_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30208_4_gram3_run box30208_4_gram3_left_eq box30208_4_gram3_right_eq box30208_4_gram4_checked box30208_4_gram5_checked

def box30208_4_gram1 : Tree 12 := .split 14 0x71a474ba21bab498a198a697618498ba81b9a9b882b585948194a984 3 9 (-99984203013723) box30208_4_gram2 box30208_4_gram3
private theorem box30208_4_gram1_checked : box30208_4_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_4_gram1_run box30208_4_gram1_left_eq box30208_4_gram1_right_eq box30208_4_gram2_checked box30208_4_gram3_checked

private def box30208_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram0_right.bind (run row30208Orientation.signs 1 0xa987))).map Grid.toRows)
private def box30208_4_gram6_run0 : Option (Grid 12) := box30208_4_gram6_run0Rows.map Grid.ofRows
private theorem box30208_4_gram6_run0_eq : (box30208_4_gram0_right.bind (run row30208Orientation.signs 1 0xa987)) = box30208_4_gram6_run0 := by decide +kernel

private theorem box30208_4_gram6_run : box30208_4_gram0_right.bind (run row30208Orientation.signs 1 0xa987) = box30208_4_gram6_run0 :=
  box30208_4_gram6_run0_eq

private def box30208_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram6_run0 0 0 3 9 (-75546490411370) false).map Grid.toRows)
private def box30208_4_gram6_left : Option (Grid 12) := box30208_4_gram6_leftRows.map Grid.ofRows
private theorem box30208_4_gram6_left_eq : splitChild? row30208Orientation.signs box30208_4_gram6_run0 0 0 3 9 (-75546490411370) false = box30208_4_gram6_left := by decide +kernel

private def box30208_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram6_run0 0 0 3 9 (-75546490411370) true).map Grid.toRows)
private def box30208_4_gram6_right : Option (Grid 12) := box30208_4_gram6_rightRows.map Grid.ofRows
private theorem box30208_4_gram6_right_eq : splitChild? row30208Orientation.signs box30208_4_gram6_run0 0 0 3 9 (-75546490411370) true = box30208_4_gram6_right := by decide +kernel

private theorem box30208_4_gram7_run : box30208_4_gram6_left.bind (run row30208Orientation.signs 0 0x0) = box30208_4_gram6_left :=
  run_from_zero row30208Orientation.signs 0 box30208_4_gram6_left

private def box30208_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram6_left 0 0 8 9 (157410421744025) false).map Grid.toRows)
private def box30208_4_gram7_left : Option (Grid 12) := box30208_4_gram7_leftRows.map Grid.ofRows
private theorem box30208_4_gram7_left_eq : splitChild? row30208Orientation.signs box30208_4_gram6_left 0 0 8 9 (157410421744025) false = box30208_4_gram7_left := by decide +kernel

private def box30208_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram6_left 0 0 8 9 (157410421744025) true).map Grid.toRows)
private def box30208_4_gram7_right : Option (Grid 12) := box30208_4_gram7_rightRows.map Grid.ofRows
private theorem box30208_4_gram7_right_eq : splitChild? row30208Orientation.signs box30208_4_gram6_left 0 0 8 9 (157410421744025) true = box30208_4_gram7_right := by decide +kernel

private theorem box30208_4_gram8_run : box30208_4_gram7_left.bind (run row30208Orientation.signs 0 0x0) = box30208_4_gram7_left :=
  run_from_zero row30208Orientation.signs 0 box30208_4_gram7_left

private def box30208_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram7_left 0 0 3 9 (-104367265653100) false).map Grid.toRows)
private def box30208_4_gram8_left : Option (Grid 12) := box30208_4_gram8_leftRows.map Grid.ofRows
private theorem box30208_4_gram8_left_eq : splitChild? row30208Orientation.signs box30208_4_gram7_left 0 0 3 9 (-104367265653100) false = box30208_4_gram8_left := by decide +kernel

private def box30208_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram7_left 0 0 3 9 (-104367265653100) true).map Grid.toRows)
private def box30208_4_gram8_right : Option (Grid 12) := box30208_4_gram8_rightRows.map Grid.ofRows
private theorem box30208_4_gram8_right_eq : splitChild? row30208Orientation.signs box30208_4_gram7_left 0 0 3 9 (-104367265653100) true = box30208_4_gram8_right := by decide +kernel

private def box30208_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram8_left.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_4_gram9_run0 : Option (Grid 12) := box30208_4_gram9_run0Rows.map Grid.ofRows
private theorem box30208_4_gram9_run0_eq : (box30208_4_gram8_left.bind (run row30208Orientation.signs 1 0x9083)) = box30208_4_gram9_run0 := by decide +kernel

private theorem box30208_4_gram9_run : box30208_4_gram8_left.bind (run row30208Orientation.signs 1 0x9083) = box30208_4_gram9_run0 :=
  box30208_4_gram9_run0_eq

def box30208_4_gram9 : Tree 12 := .close 1 0x9083
private theorem box30208_4_gram9_checked : box30208_4_gram9.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box30208_4_gram9_run (by decide +kernel)

private def box30208_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram8_right.bind (run row30208Orientation.signs 7 0x82b585baa397ba87a98787937693))).map Grid.toRows)
private def box30208_4_gram10_run0 : Option (Grid 12) := box30208_4_gram10_run0Rows.map Grid.ofRows
private theorem box30208_4_gram10_run0_eq : (box30208_4_gram8_right.bind (run row30208Orientation.signs 7 0x82b585baa397ba87a98787937693)) = box30208_4_gram10_run0 := by decide +kernel

private theorem box30208_4_gram10_run : box30208_4_gram8_right.bind (run row30208Orientation.signs 7 0x82b585baa397ba87a98787937693) = box30208_4_gram10_run0 :=
  box30208_4_gram10_run0_eq

private def box30208_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram10_run0 0 0 8 9 (137162060495392) false).map Grid.toRows)
private def box30208_4_gram10_left : Option (Grid 12) := box30208_4_gram10_leftRows.map Grid.ofRows
private theorem box30208_4_gram10_left_eq : splitChild? row30208Orientation.signs box30208_4_gram10_run0 0 0 8 9 (137162060495392) false = box30208_4_gram10_left := by decide +kernel

private def box30208_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram10_run0 0 0 8 9 (137162060495392) true).map Grid.toRows)
private def box30208_4_gram10_right : Option (Grid 12) := box30208_4_gram10_rightRows.map Grid.ofRows
private theorem box30208_4_gram10_right_eq : splitChild? row30208Orientation.signs box30208_4_gram10_run0 0 0 8 9 (137162060495392) true = box30208_4_gram10_right := by decide +kernel

private def box30208_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram10_left.bind (run row30208Orientation.signs 32 0x31baa397a197a3967196319691a4a963a641612021b7319772967196a186718661a48164a6b1b6919230612021b79063603272a872963296928682a671a461a4a697a1b4b68474baa9b874b8b498b398))).map Grid.toRows)
private def box30208_4_gram11_run0 : Option (Grid 12) := box30208_4_gram11_run0Rows.map Grid.ofRows
private theorem box30208_4_gram11_run0_eq : (box30208_4_gram10_left.bind (run row30208Orientation.signs 32 0x31baa397a197a3967196319691a4a963a641612021b7319772967196a186718661a48164a6b1b6919230612021b79063603272a872963296928682a671a461a4a697a1b4b68474baa9b874b8b498b398)) = box30208_4_gram11_run0 := by decide +kernel

private def box30208_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram11_run0.bind (run row30208Orientation.signs 8 0x31baa397a197a3967196319691a4a963))).map Grid.toRows)
private def box30208_4_gram11_run32 : Option (Grid 12) := box30208_4_gram11_run32Rows.map Grid.ofRows
private theorem box30208_4_gram11_run32_eq : (box30208_4_gram11_run0.bind (run row30208Orientation.signs 8 0x31baa397a197a3967196319691a4a963)) = box30208_4_gram11_run32 := by decide +kernel

private theorem box30208_4_gram11_run : box30208_4_gram10_left.bind (run row30208Orientation.signs 40 0x31baa397a197a3967196319691a4a963a641612021b7319772967196a186718661a48164a6b1b6919230612021b79063603272a872963296928682a671a461a4a697a1b4b68474baa9b874b8b498b398) = box30208_4_gram11_run32 :=
  run_from_eq row30208Orientation.signs 32 8 0x31baa397a197a3967196319691a4a963a641612021b7319772967196a186718661a48164a6b1b6919230612021b79063603272a872963296928682a671a461a4a697a1b4b68474baa9b874b8b498b398 box30208_4_gram11_run0_eq (box30208_4_gram11_run32_eq)

def box30208_4_gram11 : Tree 12 := .close 40 0x31baa397a197a3967196319691a4a963a641612021b7319772967196a186718661a48164a6b1b6919230612021b79063603272a872963296928682a671a461a4a697a1b4b68474baa9b874b8b498b398
private theorem box30208_4_gram11_checked : box30208_4_gram11.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30208_4_gram11_run (by decide +kernel)

private def box30208_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram10_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_4_gram12_run0 : Option (Grid 12) := box30208_4_gram12_run0Rows.map Grid.ofRows
private theorem box30208_4_gram12_run0_eq : (box30208_4_gram10_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_4_gram12_run0 := by decide +kernel

private theorem box30208_4_gram12_run : box30208_4_gram10_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_4_gram12_run0 :=
  box30208_4_gram12_run0_eq

def box30208_4_gram12 : Tree 12 := .close 1 0x9083
private theorem box30208_4_gram12_checked : box30208_4_gram12.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30208_4_gram12_run (by decide +kernel)

def box30208_4_gram10 : Tree 12 := .split 7 0x82b585baa397ba87a98787937693 8 9 (137162060495392) box30208_4_gram11 box30208_4_gram12
private theorem box30208_4_gram10_checked : box30208_4_gram10.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box30208_4_gram10_run box30208_4_gram10_left_eq box30208_4_gram10_right_eq box30208_4_gram11_checked box30208_4_gram12_checked

def box30208_4_gram8 : Tree 12 := .split 0 0x0 3 9 (-104367265653100) box30208_4_gram9 box30208_4_gram10
private theorem box30208_4_gram8_checked : box30208_4_gram8.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box30208_4_gram8_run box30208_4_gram8_left_eq box30208_4_gram8_right_eq box30208_4_gram9_checked box30208_4_gram10_checked

private def box30208_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram7_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_4_gram13_run0 : Option (Grid 12) := box30208_4_gram13_run0Rows.map Grid.ofRows
private theorem box30208_4_gram13_run0_eq : (box30208_4_gram7_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_4_gram13_run0 := by decide +kernel

private theorem box30208_4_gram13_run : box30208_4_gram7_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_4_gram13_run0 :=
  box30208_4_gram13_run0_eq

def box30208_4_gram13 : Tree 12 := .close 1 0x9083
private theorem box30208_4_gram13_checked : box30208_4_gram13.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box30208_4_gram13_run (by decide +kernel)

def box30208_4_gram7 : Tree 12 := .split 0 0x0 8 9 (157410421744025) box30208_4_gram8 box30208_4_gram13
private theorem box30208_4_gram7_checked : box30208_4_gram7.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box30208_4_gram7_run box30208_4_gram7_left_eq box30208_4_gram7_right_eq box30208_4_gram8_checked box30208_4_gram13_checked

private def box30208_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram6_right.bind (run row30208Orientation.signs 5 0x76939376769393767693))).map Grid.toRows)
private def box30208_4_gram14_run0 : Option (Grid 12) := box30208_4_gram14_run0Rows.map Grid.ofRows
private theorem box30208_4_gram14_run0_eq : (box30208_4_gram6_right.bind (run row30208Orientation.signs 5 0x76939376769393767693)) = box30208_4_gram14_run0 := by decide +kernel

private theorem box30208_4_gram14_run : box30208_4_gram6_right.bind (run row30208Orientation.signs 5 0x76939376769393767693) = box30208_4_gram14_run0 :=
  box30208_4_gram14_run0_eq

private def box30208_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram14_run0 0 0 8 9 (161274380959968) false).map Grid.toRows)
private def box30208_4_gram14_left : Option (Grid 12) := box30208_4_gram14_leftRows.map Grid.ofRows
private theorem box30208_4_gram14_left_eq : splitChild? row30208Orientation.signs box30208_4_gram14_run0 0 0 8 9 (161274380959968) false = box30208_4_gram14_left := by decide +kernel

private def box30208_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram14_run0 0 0 8 9 (161274380959968) true).map Grid.toRows)
private def box30208_4_gram14_right : Option (Grid 12) := box30208_4_gram14_rightRows.map Grid.ofRows
private theorem box30208_4_gram14_right_eq : splitChild? row30208Orientation.signs box30208_4_gram14_run0 0 0 8 9 (161274380959968) true = box30208_4_gram14_right := by decide +kernel

private def box30208_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram14_left.bind (run row30208Orientation.signs 6 0x928682a6a697a9b874b8b498))).map Grid.toRows)
private def box30208_4_gram15_run0 : Option (Grid 12) := box30208_4_gram15_run0Rows.map Grid.ofRows
private theorem box30208_4_gram15_run0_eq : (box30208_4_gram14_left.bind (run row30208Orientation.signs 6 0x928682a6a697a9b874b8b498)) = box30208_4_gram15_run0 := by decide +kernel

private theorem box30208_4_gram15_run : box30208_4_gram14_left.bind (run row30208Orientation.signs 6 0x928682a6a697a9b874b8b498) = box30208_4_gram15_run0 :=
  box30208_4_gram15_run0_eq

private def box30208_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram15_run0 0 0 3 9 (-51890765574884) false).map Grid.toRows)
private def box30208_4_gram15_left : Option (Grid 12) := box30208_4_gram15_leftRows.map Grid.ofRows
private theorem box30208_4_gram15_left_eq : splitChild? row30208Orientation.signs box30208_4_gram15_run0 0 0 3 9 (-51890765574884) false = box30208_4_gram15_left := by decide +kernel

private def box30208_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram15_run0 0 0 3 9 (-51890765574884) true).map Grid.toRows)
private def box30208_4_gram15_right : Option (Grid 12) := box30208_4_gram15_rightRows.map Grid.ofRows
private theorem box30208_4_gram15_right_eq : splitChild? row30208Orientation.signs box30208_4_gram15_run0 0 0 3 9 (-51890765574884) true = box30208_4_gram15_right := by decide +kernel

private def box30208_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram15_left.bind (run row30208Orientation.signs 32 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b772963296928671a475a17491ba8782a671a461a4a1647491a681612087ba74b8b2a7a697ba87a987a387608771a461a480737491ba71725187ba75baa9b881b721b7b2a7a197ba87ba717251712071a4749172517120a19771a474917251712021b771baa1b77296928671a474917120a1b721b782a6712021b7a69772967693))).map Grid.toRows)
private def box30208_4_gram16_run0 : Option (Grid 12) := box30208_4_gram16_run0Rows.map Grid.ofRows
private theorem box30208_4_gram16_run0_eq : (box30208_4_gram15_left.bind (run row30208Orientation.signs 32 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b772963296928671a475a17491ba8782a671a461a4a1647491a681612087ba74b8b2a7a697ba87a987a387608771a461a480737491ba71725187ba75baa9b881b721b7b2a7a197ba87ba717251712071a4749172517120a19771a474917251712021b771baa1b77296928671a474917120a1b721b782a6712021b7a69772967693)) = box30208_4_gram16_run0 := by decide +kernel

private def box30208_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram16_run0.bind (run row30208Orientation.signs 32 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b772963296928671a475a17491ba8782a671a461a4a1647491a681612087ba74b8b2a7a697ba87a987a387608771a461a480737491ba71725187ba75baa9b881b7))).map Grid.toRows)
private def box30208_4_gram16_run32 : Option (Grid 12) := box30208_4_gram16_run32Rows.map Grid.ofRows
private theorem box30208_4_gram16_run32_eq : (box30208_4_gram16_run0.bind (run row30208Orientation.signs 32 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b772963296928671a475a17491ba8782a671a461a4a1647491a681612087ba74b8b2a7a697ba87a987a387608771a461a480737491ba71725187ba75baa9b881b7)) = box30208_4_gram16_run32 := by decide +kernel

private def box30208_4_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram16_run32.bind (run row30208Orientation.signs 16 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b7))).map Grid.toRows)
private def box30208_4_gram16_run64 : Option (Grid 12) := box30208_4_gram16_run64Rows.map Grid.ofRows
private theorem box30208_4_gram16_run64_eq : (box30208_4_gram16_run32.bind (run row30208Orientation.signs 16 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b7)) = box30208_4_gram16_run64 := by decide +kernel

private theorem box30208_4_gram16_run : box30208_4_gram15_left.bind (run row30208Orientation.signs 80 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b772963296928671a475a17491ba8782a671a461a4a1647491a681612087ba74b8b2a7a697ba87a987a387608771a461a480737491ba71725187ba75baa9b881b721b7b2a7a197ba87ba717251712071a4749172517120a19771a474917251712021b771baa1b77296928671a474917120a1b721b782a6712021b7a69772967693) = box30208_4_gram16_run64 :=
  run_from_eq row30208Orientation.signs 32 48 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b772963296928671a475a17491ba8782a671a461a4a1647491a681612087ba74b8b2a7a697ba87a987a387608771a461a480737491ba71725187ba75baa9b881b721b7b2a7a197ba87ba717251712071a4749172517120a19771a474917251712021b771baa1b77296928671a474917120a1b721b782a6712021b7a69772967693 box30208_4_gram16_run0_eq (run_from_eq row30208Orientation.signs 32 16 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b772963296928671a475a17491ba8782a671a461a4a1647491a681612087ba74b8b2a7a697ba87a987a387608771a461a480737491ba71725187ba75baa9b881b7 box30208_4_gram16_run32_eq (box30208_4_gram16_run64_eq))

private def box30208_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram16_run64 0 0 8 9 (139094040103363) false).map Grid.toRows)
private def box30208_4_gram16_left : Option (Grid 12) := box30208_4_gram16_leftRows.map Grid.ofRows
private theorem box30208_4_gram16_left_eq : splitChild? row30208Orientation.signs box30208_4_gram16_run64 0 0 8 9 (139094040103363) false = box30208_4_gram16_left := by decide +kernel

private def box30208_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_4_gram16_run64 0 0 8 9 (139094040103363) true).map Grid.toRows)
private def box30208_4_gram16_right : Option (Grid 12) := box30208_4_gram16_rightRows.map Grid.ofRows
private theorem box30208_4_gram16_right_eq : splitChild? row30208Orientation.signs box30208_4_gram16_run64 0 0 8 9 (139094040103363) true = box30208_4_gram16_right := by decide +kernel

private def box30208_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram16_left.bind (run row30208Orientation.signs 3 0x613031203210))).map Grid.toRows)
private def box30208_4_gram17_run0 : Option (Grid 12) := box30208_4_gram17_run0Rows.map Grid.ofRows
private theorem box30208_4_gram17_run0_eq : (box30208_4_gram16_left.bind (run row30208Orientation.signs 3 0x613031203210)) = box30208_4_gram17_run0 := by decide +kernel

private theorem box30208_4_gram17_run : box30208_4_gram16_left.bind (run row30208Orientation.signs 3 0x613031203210) = box30208_4_gram17_run0 :=
  box30208_4_gram17_run0_eq

def box30208_4_gram17 : Tree 12 := .close 3 0x613031203210
private theorem box30208_4_gram17_checked : box30208_4_gram17.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box30208_4_gram17_run (by decide +kernel)

private def box30208_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram16_right.bind (run row30208Orientation.signs 3 0x613031203210))).map Grid.toRows)
private def box30208_4_gram18_run0 : Option (Grid 12) := box30208_4_gram18_run0Rows.map Grid.ofRows
private theorem box30208_4_gram18_run0_eq : (box30208_4_gram16_right.bind (run row30208Orientation.signs 3 0x613031203210)) = box30208_4_gram18_run0 := by decide +kernel

private theorem box30208_4_gram18_run : box30208_4_gram16_right.bind (run row30208Orientation.signs 3 0x613031203210) = box30208_4_gram18_run0 :=
  box30208_4_gram18_run0_eq

def box30208_4_gram18 : Tree 12 := .close 3 0x613031203210
private theorem box30208_4_gram18_checked : box30208_4_gram18.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box30208_4_gram18_run (by decide +kernel)

def box30208_4_gram16 : Tree 12 := .split 80 0x31bab3a7ba72a37232702170721021b7b2a771a47491ba717251712074b821b772963296928671a475a17491ba8782a671a461a4a1647491a681612087ba74b8b2a7a697ba87a987a387608771a461a480737491ba71725187ba75baa9b881b721b7b2a7a197ba87ba717251712071a4749172517120a19771a474917251712021b771baa1b77296928671a474917120a1b721b782a6712021b7a69772967693 8 9 (139094040103363) box30208_4_gram17 box30208_4_gram18
private theorem box30208_4_gram16_checked : box30208_4_gram16.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box30208_4_gram16_run box30208_4_gram16_left_eq box30208_4_gram16_right_eq box30208_4_gram17_checked box30208_4_gram18_checked

private def box30208_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram15_right.bind (run row30208Orientation.signs 1 0x9763))).map Grid.toRows)
private def box30208_4_gram19_run0 : Option (Grid 12) := box30208_4_gram19_run0Rows.map Grid.ofRows
private theorem box30208_4_gram19_run0_eq : (box30208_4_gram15_right.bind (run row30208Orientation.signs 1 0x9763)) = box30208_4_gram19_run0 := by decide +kernel

private theorem box30208_4_gram19_run : box30208_4_gram15_right.bind (run row30208Orientation.signs 1 0x9763) = box30208_4_gram19_run0 :=
  box30208_4_gram19_run0_eq

def box30208_4_gram19 : Tree 12 := .close 1 0x9763
private theorem box30208_4_gram19_checked : box30208_4_gram19.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box30208_4_gram19_run (by decide +kernel)

def box30208_4_gram15 : Tree 12 := .split 6 0x928682a6a697a9b874b8b498 3 9 (-51890765574884) box30208_4_gram16 box30208_4_gram19
private theorem box30208_4_gram15_checked : box30208_4_gram15.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box30208_4_gram15_run box30208_4_gram15_left_eq box30208_4_gram15_right_eq box30208_4_gram16_checked box30208_4_gram19_checked

private def box30208_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_4_gram14_right.bind (run row30208Orientation.signs 1 0x7698))).map Grid.toRows)
private def box30208_4_gram20_run0 : Option (Grid 12) := box30208_4_gram20_run0Rows.map Grid.ofRows
private theorem box30208_4_gram20_run0_eq : (box30208_4_gram14_right.bind (run row30208Orientation.signs 1 0x7698)) = box30208_4_gram20_run0 := by decide +kernel

private theorem box30208_4_gram20_run : box30208_4_gram14_right.bind (run row30208Orientation.signs 1 0x7698) = box30208_4_gram20_run0 :=
  box30208_4_gram20_run0_eq

def box30208_4_gram20 : Tree 12 := .close 1 0x7698
private theorem box30208_4_gram20_checked : box30208_4_gram20.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box30208_4_gram20_run (by decide +kernel)

def box30208_4_gram14 : Tree 12 := .split 5 0x76939376769393767693 8 9 (161274380959968) box30208_4_gram15 box30208_4_gram20
private theorem box30208_4_gram14_checked : box30208_4_gram14.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box30208_4_gram14_run box30208_4_gram14_left_eq box30208_4_gram14_right_eq box30208_4_gram15_checked box30208_4_gram20_checked

def box30208_4_gram6 : Tree 12 := .split 1 0xa987 3 9 (-75546490411370) box30208_4_gram7 box30208_4_gram14
private theorem box30208_4_gram6_checked : box30208_4_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_4_gram6_run box30208_4_gram6_left_eq box30208_4_gram6_right_eq box30208_4_gram7_checked box30208_4_gram14_checked

def box30208_4_gram0 : Tree 12 := .split 24 0x71a593b187ba75ba85b7ba876087a1b571b5b2a582a5a683768387ba75a885b7ba8787ba75a885b7ba8787baba856194 8 9 (116913699246759) box30208_4_gram1 box30208_4_gram6
private theorem box30208_4_gram0_checked : box30208_4_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_4_start = true :=
  Tree.checkToFrom_split_eq box30208_4_gram0_run box30208_4_gram0_left_eq box30208_4_gram0_right_eq box30208_4_gram1_checked box30208_4_gram6_checked

def box30208_4 : CoherenceTree 12 := .box box30208_4_gram0

theorem box30208_4_checked : box30208_4.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30208_4_gram0)
    box30208_4_start_eq box30208_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
