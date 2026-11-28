module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30208_6_start : Option (Grid 12) := box30208_6_startRows.map Grid.ofRows
private theorem box30208_6_start_eq : (some (angleStart row30208Pattern row30208Cuts (206004498580110, 206373934487043))) = box30208_6_start := by decide +kernel

private def box30208_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_start.bind (run row30208Orientation.signs 32 0x82a571a5a6837683b07393b187ba85b7a3b7ba87a387608782b5a1b571b5b2a5807387ba85ba75ba75a8b3a885b7a3b7ba8787ba75a8b3a87698a9b785b7ba87619487b3))).map Grid.toRows)
private def box30208_6_gram0_run0 : Option (Grid 12) := box30208_6_gram0_run0Rows.map Grid.ofRows
private theorem box30208_6_gram0_run0_eq : (box30208_6_start.bind (run row30208Orientation.signs 32 0x82a571a5a6837683b07393b187ba85b7a3b7ba87a387608782b5a1b571b5b2a5807387ba85ba75ba75a8b3a885b7a3b7ba8787ba75a8b3a87698a9b785b7ba87619487b3)) = box30208_6_gram0_run0 := by decide +kernel

private def box30208_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram0_run0.bind (run row30208Orientation.signs 2 0x82a571a5))).map Grid.toRows)
private def box30208_6_gram0_run32 : Option (Grid 12) := box30208_6_gram0_run32Rows.map Grid.ofRows
private theorem box30208_6_gram0_run32_eq : (box30208_6_gram0_run0.bind (run row30208Orientation.signs 2 0x82a571a5)) = box30208_6_gram0_run32 := by decide +kernel

private theorem box30208_6_gram0_run : box30208_6_start.bind (run row30208Orientation.signs 34 0x82a571a5a6837683b07393b187ba85b7a3b7ba87a387608782b5a1b571b5b2a5807387ba85ba75ba75a8b3a885b7a3b7ba8787ba75a8b3a87698a9b785b7ba87619487b3) = box30208_6_gram0_run32 :=
  run_from_eq row30208Orientation.signs 32 2 0x82a571a5a6837683b07393b187ba85b7a3b7ba87a387608782b5a1b571b5b2a5807387ba85ba75ba75a8b3a885b7a3b7ba8787ba75a8b3a87698a9b785b7ba87619487b3 box30208_6_gram0_run0_eq (box30208_6_gram0_run32_eq)

private def box30208_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram0_run32 0 0 8 9 (119798795804408) false).map Grid.toRows)
private def box30208_6_gram0_left : Option (Grid 12) := box30208_6_gram0_leftRows.map Grid.ofRows
private theorem box30208_6_gram0_left_eq : splitChild? row30208Orientation.signs box30208_6_gram0_run32 0 0 8 9 (119798795804408) false = box30208_6_gram0_left := by decide +kernel

private def box30208_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram0_run32 0 0 8 9 (119798795804408) true).map Grid.toRows)
private def box30208_6_gram0_right : Option (Grid 12) := box30208_6_gram0_rightRows.map Grid.ofRows
private theorem box30208_6_gram0_right_eq : splitChild? row30208Orientation.signs box30208_6_gram0_run32 0 0 8 9 (119798795804408) true = box30208_6_gram0_right := by decide +kernel

private def box30208_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram0_left.bind (run row30208Orientation.signs 13 0x21bab2a892a882a6b498a198a697618498ba81b9a9b88194a984))).map Grid.toRows)
private def box30208_6_gram1_run0 : Option (Grid 12) := box30208_6_gram1_run0Rows.map Grid.ofRows
private theorem box30208_6_gram1_run0_eq : (box30208_6_gram0_left.bind (run row30208Orientation.signs 13 0x21bab2a892a882a6b498a198a697618498ba81b9a9b88194a984)) = box30208_6_gram1_run0 := by decide +kernel

private theorem box30208_6_gram1_run : box30208_6_gram0_left.bind (run row30208Orientation.signs 13 0x21bab2a892a882a6b498a198a697618498ba81b9a9b88194a984) = box30208_6_gram1_run0 :=
  box30208_6_gram1_run0_eq

private def box30208_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram1_run0 0 0 3 9 (-98198986723967) false).map Grid.toRows)
private def box30208_6_gram1_left : Option (Grid 12) := box30208_6_gram1_leftRows.map Grid.ofRows
private theorem box30208_6_gram1_left_eq : splitChild? row30208Orientation.signs box30208_6_gram1_run0 0 0 3 9 (-98198986723967) false = box30208_6_gram1_left := by decide +kernel

private def box30208_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram1_run0 0 0 3 9 (-98198986723967) true).map Grid.toRows)
private def box30208_6_gram1_right : Option (Grid 12) := box30208_6_gram1_rightRows.map Grid.ofRows
private theorem box30208_6_gram1_right_eq : splitChild? row30208Orientation.signs box30208_6_gram1_run0 0 0 3 9 (-98198986723967) true = box30208_6_gram1_right := by decide +kernel

private def box30208_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram1_left.bind (run row30208Orientation.signs 18 0x319691a461a4a164a1b3a963b3a2a6b193b1b691b3916130312032ba31baa3973296b391))).map Grid.toRows)
private def box30208_6_gram2_run0 : Option (Grid 12) := box30208_6_gram2_run0Rows.map Grid.ofRows
private theorem box30208_6_gram2_run0_eq : (box30208_6_gram1_left.bind (run row30208Orientation.signs 18 0x319691a461a4a164a1b3a963b3a2a6b193b1b691b3916130312032ba31baa3973296b391)) = box30208_6_gram2_run0 := by decide +kernel

private theorem box30208_6_gram2_run : box30208_6_gram1_left.bind (run row30208Orientation.signs 18 0x319691a461a4a164a1b3a963b3a2a6b193b1b691b3916130312032ba31baa3973296b391) = box30208_6_gram2_run0 :=
  box30208_6_gram2_run0_eq

def box30208_6_gram2 : Tree 12 := .close 18 0x319691a461a4a164a1b3a963b3a2a6b193b1b691b3916130312032ba31baa3973296b391
private theorem box30208_6_gram2_checked : box30208_6_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_6_gram2_run (by decide +kernel)

private def box30208_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram1_right.bind (run row30208Orientation.signs 28 0xa697a9867691a641612060a821b7a0b761a4b072a681a041612081b7a197619740b1b071712071baa1b721b7712072a8a697608772967693))).map Grid.toRows)
private def box30208_6_gram3_run0 : Option (Grid 12) := box30208_6_gram3_run0Rows.map Grid.ofRows
private theorem box30208_6_gram3_run0_eq : (box30208_6_gram1_right.bind (run row30208Orientation.signs 28 0xa697a9867691a641612060a821b7a0b761a4b072a681a041612081b7a197619740b1b071712071baa1b721b7712072a8a697608772967693)) = box30208_6_gram3_run0 := by decide +kernel

private theorem box30208_6_gram3_run : box30208_6_gram1_right.bind (run row30208Orientation.signs 28 0xa697a9867691a641612060a821b7a0b761a4b072a681a041612081b7a197619740b1b071712071baa1b721b7712072a8a697608772967693) = box30208_6_gram3_run0 :=
  box30208_6_gram3_run0_eq

def box30208_6_gram3 : Tree 12 := .close 28 0xa697a9867691a641612060a821b7a0b761a4b072a681a041612081b7a197619740b1b071712071baa1b721b7712072a8a697608772967693
private theorem box30208_6_gram3_checked : box30208_6_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30208_6_gram3_run (by decide +kernel)

def box30208_6_gram1 : Tree 12 := .split 13 0x21bab2a892a882a6b498a198a697618498ba81b9a9b88194a984 3 9 (-98198986723967) box30208_6_gram2 box30208_6_gram3
private theorem box30208_6_gram1_checked : box30208_6_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_6_gram1_run box30208_6_gram1_left_eq box30208_6_gram1_right_eq box30208_6_gram2_checked box30208_6_gram3_checked

private def box30208_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram0_right.bind (run row30208Orientation.signs 4 0xa6877698a697a987))).map Grid.toRows)
private def box30208_6_gram4_run0 : Option (Grid 12) := box30208_6_gram4_run0Rows.map Grid.ofRows
private theorem box30208_6_gram4_run0_eq : (box30208_6_gram0_right.bind (run row30208Orientation.signs 4 0xa6877698a697a987)) = box30208_6_gram4_run0 := by decide +kernel

private theorem box30208_6_gram4_run : box30208_6_gram0_right.bind (run row30208Orientation.signs 4 0xa6877698a697a987) = box30208_6_gram4_run0 :=
  box30208_6_gram4_run0_eq

private def box30208_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram4_run0 0 0 3 9 (-74939741245050) false).map Grid.toRows)
private def box30208_6_gram4_left : Option (Grid 12) := box30208_6_gram4_leftRows.map Grid.ofRows
private theorem box30208_6_gram4_left_eq : splitChild? row30208Orientation.signs box30208_6_gram4_run0 0 0 3 9 (-74939741245050) false = box30208_6_gram4_left := by decide +kernel

private def box30208_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram4_run0 0 0 3 9 (-74939741245050) true).map Grid.toRows)
private def box30208_6_gram4_right : Option (Grid 12) := box30208_6_gram4_rightRows.map Grid.ofRows
private theorem box30208_6_gram4_right_eq : splitChild? row30208Orientation.signs box30208_6_gram4_run0 0 0 3 9 (-74939741245050) true = box30208_6_gram4_right := by decide +kernel

private def box30208_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram4_left.bind (run row30208Orientation.signs 1 0xa397))).map Grid.toRows)
private def box30208_6_gram5_run0 : Option (Grid 12) := box30208_6_gram5_run0Rows.map Grid.ofRows
private theorem box30208_6_gram5_run0_eq : (box30208_6_gram4_left.bind (run row30208Orientation.signs 1 0xa397)) = box30208_6_gram5_run0 := by decide +kernel

private theorem box30208_6_gram5_run : box30208_6_gram4_left.bind (run row30208Orientation.signs 1 0xa397) = box30208_6_gram5_run0 :=
  box30208_6_gram5_run0_eq

private def box30208_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram5_run0 0 0 8 9 (158894239440337) false).map Grid.toRows)
private def box30208_6_gram5_left : Option (Grid 12) := box30208_6_gram5_leftRows.map Grid.ofRows
private theorem box30208_6_gram5_left_eq : splitChild? row30208Orientation.signs box30208_6_gram5_run0 0 0 8 9 (158894239440337) false = box30208_6_gram5_left := by decide +kernel

private def box30208_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram5_run0 0 0 8 9 (158894239440337) true).map Grid.toRows)
private def box30208_6_gram5_right : Option (Grid 12) := box30208_6_gram5_rightRows.map Grid.ofRows
private theorem box30208_6_gram5_right_eq : splitChild? row30208Orientation.signs box30208_6_gram5_run0 0 0 8 9 (158894239440337) true = box30208_6_gram5_right := by decide +kernel

private def box30208_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram5_left.bind (run row30208Orientation.signs 1 0xa9b8))).map Grid.toRows)
private def box30208_6_gram6_run0 : Option (Grid 12) := box30208_6_gram6_run0Rows.map Grid.ofRows
private theorem box30208_6_gram6_run0_eq : (box30208_6_gram5_left.bind (run row30208Orientation.signs 1 0xa9b8)) = box30208_6_gram6_run0 := by decide +kernel

private theorem box30208_6_gram6_run : box30208_6_gram5_left.bind (run row30208Orientation.signs 1 0xa9b8) = box30208_6_gram6_run0 :=
  box30208_6_gram6_run0_eq

private def box30208_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram6_run0 0 0 3 9 (-102377557824586) false).map Grid.toRows)
private def box30208_6_gram6_left : Option (Grid 12) := box30208_6_gram6_leftRows.map Grid.ofRows
private theorem box30208_6_gram6_left_eq : splitChild? row30208Orientation.signs box30208_6_gram6_run0 0 0 3 9 (-102377557824586) false = box30208_6_gram6_left := by decide +kernel

private def box30208_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_6_gram6_run0 0 0 3 9 (-102377557824586) true).map Grid.toRows)
private def box30208_6_gram6_right : Option (Grid 12) := box30208_6_gram6_rightRows.map Grid.ofRows
private theorem box30208_6_gram6_right_eq : splitChild? row30208Orientation.signs box30208_6_gram6_run0 0 0 3 9 (-102377557824586) true = box30208_6_gram6_right := by decide +kernel

private def box30208_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram6_left.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_6_gram7_run0 : Option (Grid 12) := box30208_6_gram7_run0Rows.map Grid.ofRows
private theorem box30208_6_gram7_run0_eq : (box30208_6_gram6_left.bind (run row30208Orientation.signs 1 0x9083)) = box30208_6_gram7_run0 := by decide +kernel

private theorem box30208_6_gram7_run : box30208_6_gram6_left.bind (run row30208Orientation.signs 1 0x9083) = box30208_6_gram7_run0 :=
  box30208_6_gram7_run0_eq

def box30208_6_gram7 : Tree 12 := .close 1 0x9083
private theorem box30208_6_gram7_checked : box30208_6_gram7.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box30208_6_gram7_run (by decide +kernel)

private def box30208_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram6_right.bind (run row30208Orientation.signs 32 0x31a881a7a397a197319787a67196319691a461a4a8948164a963a641612031b721b7a19761a4a6b1b6917120612071baa1b721b76032712072a872963296928621ba82a661a4a6977693))).map Grid.toRows)
private def box30208_6_gram8_run0 : Option (Grid 12) := box30208_6_gram8_run0Rows.map Grid.ofRows
private theorem box30208_6_gram8_run0_eq : (box30208_6_gram6_right.bind (run row30208Orientation.signs 32 0x31a881a7a397a197319787a67196319691a461a4a8948164a963a641612031b721b7a19761a4a6b1b6917120612071baa1b721b76032712072a872963296928621ba82a661a4a6977693)) = box30208_6_gram8_run0 := by decide +kernel

private def box30208_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram8_run0.bind (run row30208Orientation.signs 5 0x31a881a7a397a1973197))).map Grid.toRows)
private def box30208_6_gram8_run32 : Option (Grid 12) := box30208_6_gram8_run32Rows.map Grid.ofRows
private theorem box30208_6_gram8_run32_eq : (box30208_6_gram8_run0.bind (run row30208Orientation.signs 5 0x31a881a7a397a1973197)) = box30208_6_gram8_run32 := by decide +kernel

private theorem box30208_6_gram8_run : box30208_6_gram6_right.bind (run row30208Orientation.signs 37 0x31a881a7a397a197319787a67196319691a461a4a8948164a963a641612031b721b7a19761a4a6b1b6917120612071baa1b721b76032712072a872963296928621ba82a661a4a6977693) = box30208_6_gram8_run32 :=
  run_from_eq row30208Orientation.signs 32 5 0x31a881a7a397a197319787a67196319691a461a4a8948164a963a641612031b721b7a19761a4a6b1b6917120612071baa1b721b76032712072a872963296928621ba82a661a4a6977693 box30208_6_gram8_run0_eq (box30208_6_gram8_run32_eq)

def box30208_6_gram8 : Tree 12 := .close 37 0x31a881a7a397a197319787a67196319691a461a4a8948164a963a641612031b721b7a19761a4a6b1b6917120612071baa1b721b76032712072a872963296928621ba82a661a4a6977693
private theorem box30208_6_gram8_checked : box30208_6_gram8.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box30208_6_gram8_run (by decide +kernel)

def box30208_6_gram6 : Tree 12 := .split 1 0xa9b8 3 9 (-102377557824586) box30208_6_gram7 box30208_6_gram8
private theorem box30208_6_gram6_checked : box30208_6_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box30208_6_gram6_run box30208_6_gram6_left_eq box30208_6_gram6_right_eq box30208_6_gram7_checked box30208_6_gram8_checked

private def box30208_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram5_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_6_gram9_run0 : Option (Grid 12) := box30208_6_gram9_run0Rows.map Grid.ofRows
private theorem box30208_6_gram9_run0_eq : (box30208_6_gram5_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_6_gram9_run0 := by decide +kernel

private theorem box30208_6_gram9_run : box30208_6_gram5_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_6_gram9_run0 :=
  box30208_6_gram9_run0_eq

def box30208_6_gram9 : Tree 12 := .close 1 0x9083
private theorem box30208_6_gram9_checked : box30208_6_gram9.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30208_6_gram9_run (by decide +kernel)

def box30208_6_gram5 : Tree 12 := .split 1 0xa397 8 9 (158894239440337) box30208_6_gram6 box30208_6_gram9
private theorem box30208_6_gram5_checked : box30208_6_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box30208_6_gram5_run box30208_6_gram5_left_eq box30208_6_gram5_right_eq box30208_6_gram6_checked box30208_6_gram9_checked

private def box30208_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram4_right.bind (run row30208Orientation.signs 32 0x70a2a0627062a052507160215021217071206120721071baa0b7a197ba87a98760877296928661a475a1ba71b07187ba71baa9b7a19782a6a681ba71a0717251712071ba81b721b7a697a197729692867693b07272517120612071baa1b721b7608782a672969286937661a47120b2a821b7a69782a6729692867693a69782a69376a6937693))).map Grid.toRows)
private def box30208_6_gram10_run0 : Option (Grid 12) := box30208_6_gram10_run0Rows.map Grid.ofRows
private theorem box30208_6_gram10_run0_eq : (box30208_6_gram4_right.bind (run row30208Orientation.signs 32 0x70a2a0627062a052507160215021217071206120721071baa0b7a197ba87a98760877296928661a475a1ba71b07187ba71baa9b7a19782a6a681ba71a0717251712071ba81b721b7a697a197729692867693b07272517120612071baa1b721b7608782a672969286937661a47120b2a821b7a69782a6729692867693a69782a69376a6937693)) = box30208_6_gram10_run0 := by decide +kernel

private def box30208_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram10_run0.bind (run row30208Orientation.signs 32 0x70a2a0627062a052507160215021217071206120721071baa0b7a197ba87a98760877296928661a475a1ba71b07187ba71baa9b7a19782a6a681ba71a0717251712071ba81b7))).map Grid.toRows)
private def box30208_6_gram10_run32 : Option (Grid 12) := box30208_6_gram10_run32Rows.map Grid.ofRows
private theorem box30208_6_gram10_run32_eq : (box30208_6_gram10_run0.bind (run row30208Orientation.signs 32 0x70a2a0627062a052507160215021217071206120721071baa0b7a197ba87a98760877296928661a475a1ba71b07187ba71baa9b7a19782a6a681ba71a0717251712071ba81b7)) = box30208_6_gram10_run32 := by decide +kernel

private def box30208_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_6_gram10_run32.bind (run row30208Orientation.signs 3 0x70a2a0627062))).map Grid.toRows)
private def box30208_6_gram10_run64 : Option (Grid 12) := box30208_6_gram10_run64Rows.map Grid.ofRows
private theorem box30208_6_gram10_run64_eq : (box30208_6_gram10_run32.bind (run row30208Orientation.signs 3 0x70a2a0627062)) = box30208_6_gram10_run64 := by decide +kernel

private theorem box30208_6_gram10_run : box30208_6_gram4_right.bind (run row30208Orientation.signs 67 0x70a2a0627062a052507160215021217071206120721071baa0b7a197ba87a98760877296928661a475a1ba71b07187ba71baa9b7a19782a6a681ba71a0717251712071ba81b721b7a697a197729692867693b07272517120612071baa1b721b7608782a672969286937661a47120b2a821b7a69782a6729692867693a69782a69376a6937693) = box30208_6_gram10_run64 :=
  run_from_eq row30208Orientation.signs 32 35 0x70a2a0627062a052507160215021217071206120721071baa0b7a197ba87a98760877296928661a475a1ba71b07187ba71baa9b7a19782a6a681ba71a0717251712071ba81b721b7a697a197729692867693b07272517120612071baa1b721b7608782a672969286937661a47120b2a821b7a69782a6729692867693a69782a69376a6937693 box30208_6_gram10_run0_eq (run_from_eq row30208Orientation.signs 32 3 0x70a2a0627062a052507160215021217071206120721071baa0b7a197ba87a98760877296928661a475a1ba71b07187ba71baa9b7a19782a6a681ba71a0717251712071ba81b7 box30208_6_gram10_run32_eq (box30208_6_gram10_run64_eq))

def box30208_6_gram10 : Tree 12 := .close 67 0x70a2a0627062a052507160215021217071206120721071baa0b7a197ba87a98760877296928661a475a1ba71b07187ba71baa9b7a19782a6a681ba71a0717251712071ba81b721b7a697a197729692867693b07272517120612071baa1b721b7608782a672969286937661a47120b2a821b7a69782a6729692867693a69782a69376a6937693
private theorem box30208_6_gram10_checked : box30208_6_gram10.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30208_6_gram10_run (by decide +kernel)

def box30208_6_gram4 : Tree 12 := .split 4 0xa6877698a697a987 3 9 (-74939741245050) box30208_6_gram5 box30208_6_gram10
private theorem box30208_6_gram4_checked : box30208_6_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_6_gram4_run box30208_6_gram4_left_eq box30208_6_gram4_right_eq box30208_6_gram5_checked box30208_6_gram10_checked

def box30208_6_gram0 : Tree 12 := .split 34 0x82a571a5a6837683b07393b187ba85b7a3b7ba87a387608782b5a1b571b5b2a5807387ba85ba75ba75a8b3a885b7a3b7ba8787ba75a8b3a87698a9b785b7ba87619487b3 8 9 (119798795804408) box30208_6_gram1 box30208_6_gram4
private theorem box30208_6_gram0_checked : box30208_6_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_6_start = true :=
  Tree.checkToFrom_split_eq box30208_6_gram0_run box30208_6_gram0_left_eq box30208_6_gram0_right_eq box30208_6_gram1_checked box30208_6_gram4_checked

def box30208_6 : CoherenceTree 12 := .box box30208_6_gram0

theorem box30208_6_checked : box30208_6.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30208_6_gram0)
    box30208_6_start_eq box30208_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
