module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30208_5_start : Option (Grid 12) := box30208_5_startRows.map Grid.ofRows
private theorem box30208_5_start_eq : (some (angleStart row30208Pattern row30208Cuts (205635062673177, 206004498580110))) = box30208_5_start := by decide +kernel

private def box30208_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_start.bind (run row30208Orientation.signs 31 0x93b187ba85baba87608771b5b2a582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a885b7ba8787ba75a885b7ba87619487b3))).map Grid.toRows)
private def box30208_5_gram0_run0 : Option (Grid 12) := box30208_5_gram0_run0Rows.map Grid.ofRows
private theorem box30208_5_gram0_run0_eq : (box30208_5_start.bind (run row30208Orientation.signs 31 0x93b187ba85baba87608771b5b2a582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a885b7ba8787ba75a885b7ba87619487b3)) = box30208_5_gram0_run0 := by decide +kernel

private theorem box30208_5_gram0_run : box30208_5_start.bind (run row30208Orientation.signs 31 0x93b187ba85baba87608771b5b2a582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a885b7ba8787ba75a885b7ba87619487b3) = box30208_5_gram0_run0 :=
  box30208_5_gram0_run0_eq

private def box30208_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram0_run0 0 0 8 9 (118322885319160) false).map Grid.toRows)
private def box30208_5_gram0_left : Option (Grid 12) := box30208_5_gram0_leftRows.map Grid.ofRows
private theorem box30208_5_gram0_left_eq : splitChild? row30208Orientation.signs box30208_5_gram0_run0 0 0 8 9 (118322885319160) false = box30208_5_gram0_left := by decide +kernel

private def box30208_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram0_run0 0 0 8 9 (118322885319160) true).map Grid.toRows)
private def box30208_5_gram0_right : Option (Grid 12) := box30208_5_gram0_rightRows.map Grid.ofRows
private theorem box30208_5_gram0_right_eq : splitChild? row30208Orientation.signs box30208_5_gram0_run0 0 0 8 9 (118322885319160) true = box30208_5_gram0_right := by decide +kernel

private def box30208_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram0_left.bind (run row30208Orientation.signs 17 0x82b5b2a892a882b582a671a474ba21bab498a198a697618498ba81b9a9b88194a984))).map Grid.toRows)
private def box30208_5_gram1_run0 : Option (Grid 12) := box30208_5_gram1_run0Rows.map Grid.ofRows
private theorem box30208_5_gram1_run0_eq : (box30208_5_gram0_left.bind (run row30208Orientation.signs 17 0x82b5b2a892a882b582a671a474ba21bab498a198a697618498ba81b9a9b88194a984)) = box30208_5_gram1_run0 := by decide +kernel

private theorem box30208_5_gram1_run : box30208_5_gram0_left.bind (run row30208Orientation.signs 17 0x82b5b2a892a882b582a671a474ba21bab498a198a697618498ba81b9a9b88194a984) = box30208_5_gram1_run0 :=
  box30208_5_gram1_run0_eq

private def box30208_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram1_run0 0 0 3 9 (-99140819683666) false).map Grid.toRows)
private def box30208_5_gram1_left : Option (Grid 12) := box30208_5_gram1_leftRows.map Grid.ofRows
private theorem box30208_5_gram1_left_eq : splitChild? row30208Orientation.signs box30208_5_gram1_run0 0 0 3 9 (-99140819683666) false = box30208_5_gram1_left := by decide +kernel

private def box30208_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram1_run0 0 0 3 9 (-99140819683666) true).map Grid.toRows)
private def box30208_5_gram1_right : Option (Grid 12) := box30208_5_gram1_rightRows.map Grid.ofRows
private theorem box30208_5_gram1_right_eq : splitChild? row30208Orientation.signs box30208_5_gram1_run0 0 0 3 9 (-99140819683666) true = box30208_5_gram1_right := by decide +kernel

private def box30208_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram1_left.bind (run row30208Orientation.signs 24 0x613031b961a8a697619771963196a1867186816487b3b3a2603276b193b1b691b3916130312032ba31baa3973296b391))).map Grid.toRows)
private def box30208_5_gram2_run0 : Option (Grid 12) := box30208_5_gram2_run0Rows.map Grid.ofRows
private theorem box30208_5_gram2_run0_eq : (box30208_5_gram1_left.bind (run row30208Orientation.signs 24 0x613031b961a8a697619771963196a1867186816487b3b3a2603276b193b1b691b3916130312032ba31baa3973296b391)) = box30208_5_gram2_run0 := by decide +kernel

private theorem box30208_5_gram2_run : box30208_5_gram1_left.bind (run row30208Orientation.signs 24 0x613031b961a8a697619771963196a1867186816487b3b3a2603276b193b1b691b3916130312032ba31baa3973296b391) = box30208_5_gram2_run0 :=
  box30208_5_gram2_run0_eq

def box30208_5_gram2 : Tree 12 := .close 24 0x613031b961a8a697619771963196a1867186816487b3b3a2603276b193b1b691b3916130312032ba31baa3973296b391
private theorem box30208_5_gram2_checked : box30208_5_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_5_gram2_run (by decide +kernel)

private def box30208_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram1_right.bind (run row30208Orientation.signs 32 0xa19791a67196a98691a461a49184a864a1648164a9629861a641612060a881b7a0b761a4a681a04192a8a6b140b1b071712071ba81b7a1976197b07272517120612071ba21b7a19771baa197712021b7712021b7729682b5b2a892a882a672a8a697608772967693))).map Grid.toRows)
private def box30208_5_gram3_run0 : Option (Grid 12) := box30208_5_gram3_run0Rows.map Grid.ofRows
private theorem box30208_5_gram3_run0_eq : (box30208_5_gram1_right.bind (run row30208Orientation.signs 32 0xa19791a67196a98691a461a49184a864a1648164a9629861a641612060a881b7a0b761a4a681a04192a8a6b140b1b071712071ba81b7a1976197b07272517120612071ba21b7a19771baa197712021b7712021b7729682b5b2a892a882a672a8a697608772967693)) = box30208_5_gram3_run0 := by decide +kernel

private def box30208_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram3_run0.bind (run row30208Orientation.signs 20 0xa19791a67196a98691a461a49184a864a1648164a9629861a641612060a881b7a0b761a4a681a041))).map Grid.toRows)
private def box30208_5_gram3_run32 : Option (Grid 12) := box30208_5_gram3_run32Rows.map Grid.ofRows
private theorem box30208_5_gram3_run32_eq : (box30208_5_gram3_run0.bind (run row30208Orientation.signs 20 0xa19791a67196a98691a461a49184a864a1648164a9629861a641612060a881b7a0b761a4a681a041)) = box30208_5_gram3_run32 := by decide +kernel

private theorem box30208_5_gram3_run : box30208_5_gram1_right.bind (run row30208Orientation.signs 52 0xa19791a67196a98691a461a49184a864a1648164a9629861a641612060a881b7a0b761a4a681a04192a8a6b140b1b071712071ba81b7a1976197b07272517120612071ba21b7a19771baa197712021b7712021b7729682b5b2a892a882a672a8a697608772967693) = box30208_5_gram3_run32 :=
  run_from_eq row30208Orientation.signs 32 20 0xa19791a67196a98691a461a49184a864a1648164a9629861a641612060a881b7a0b761a4a681a04192a8a6b140b1b071712071ba81b7a1976197b07272517120612071ba21b7a19771baa197712021b7712021b7729682b5b2a892a882a672a8a697608772967693 box30208_5_gram3_run0_eq (box30208_5_gram3_run32_eq)

def box30208_5_gram3 : Tree 12 := .close 52 0xa19791a67196a98691a461a49184a864a1648164a9629861a641612060a881b7a0b761a4a681a04192a8a6b140b1b071712071ba81b7a1976197b07272517120612071ba21b7a19771baa197712021b7712021b7729682b5b2a892a882a672a8a697608772967693
private theorem box30208_5_gram3_checked : box30208_5_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30208_5_gram3_run (by decide +kernel)

def box30208_5_gram1 : Tree 12 := .split 17 0x82b5b2a892a882b582a671a474ba21bab498a198a697618498ba81b9a9b88194a984 3 9 (-99140819683666) box30208_5_gram2 box30208_5_gram3
private theorem box30208_5_gram1_checked : box30208_5_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_5_gram1_run box30208_5_gram1_left_eq box30208_5_gram1_right_eq box30208_5_gram2_checked box30208_5_gram3_checked

private def box30208_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram0_right.bind (run row30208Orientation.signs 1 0xa987))).map Grid.toRows)
private def box30208_5_gram4_run0 : Option (Grid 12) := box30208_5_gram4_run0Rows.map Grid.ofRows
private theorem box30208_5_gram4_run0_eq : (box30208_5_gram0_right.bind (run row30208Orientation.signs 1 0xa987)) = box30208_5_gram4_run0 := by decide +kernel

private theorem box30208_5_gram4_run : box30208_5_gram0_right.bind (run row30208Orientation.signs 1 0xa987) = box30208_5_gram4_run0 :=
  box30208_5_gram4_run0_eq

private def box30208_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram4_run0 0 0 3 9 (-75266677773763) false).map Grid.toRows)
private def box30208_5_gram4_left : Option (Grid 12) := box30208_5_gram4_leftRows.map Grid.ofRows
private theorem box30208_5_gram4_left_eq : splitChild? row30208Orientation.signs box30208_5_gram4_run0 0 0 3 9 (-75266677773763) false = box30208_5_gram4_left := by decide +kernel

private def box30208_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram4_run0 0 0 3 9 (-75266677773763) true).map Grid.toRows)
private def box30208_5_gram4_right : Option (Grid 12) := box30208_5_gram4_rightRows.map Grid.ofRows
private theorem box30208_5_gram4_right_eq : splitChild? row30208Orientation.signs box30208_5_gram4_run0 0 0 3 9 (-75266677773763) true = box30208_5_gram4_right := by decide +kernel

private theorem box30208_5_gram5_run : box30208_5_gram4_left.bind (run row30208Orientation.signs 0 0x0) = box30208_5_gram4_left :=
  run_from_zero row30208Orientation.signs 0 box30208_5_gram4_left

private def box30208_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram4_left 0 0 8 9 (158129232968205) false).map Grid.toRows)
private def box30208_5_gram5_left : Option (Grid 12) := box30208_5_gram5_leftRows.map Grid.ofRows
private theorem box30208_5_gram5_left_eq : splitChild? row30208Orientation.signs box30208_5_gram4_left 0 0 8 9 (158129232968205) false = box30208_5_gram5_left := by decide +kernel

private def box30208_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram4_left 0 0 8 9 (158129232968205) true).map Grid.toRows)
private def box30208_5_gram5_right : Option (Grid 12) := box30208_5_gram5_rightRows.map Grid.ofRows
private theorem box30208_5_gram5_right_eq : splitChild? row30208Orientation.signs box30208_5_gram4_left 0 0 8 9 (158129232968205) true = box30208_5_gram5_right := by decide +kernel

private def box30208_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram5_left.bind (run row30208Orientation.signs 2 0x81b9a9b8))).map Grid.toRows)
private def box30208_5_gram6_run0 : Option (Grid 12) := box30208_5_gram6_run0Rows.map Grid.ofRows
private theorem box30208_5_gram6_run0_eq : (box30208_5_gram5_left.bind (run row30208Orientation.signs 2 0x81b9a9b8)) = box30208_5_gram6_run0 := by decide +kernel

private theorem box30208_5_gram6_run : box30208_5_gram5_left.bind (run row30208Orientation.signs 2 0x81b9a9b8) = box30208_5_gram6_run0 :=
  box30208_5_gram6_run0_eq

private def box30208_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram6_run0 0 0 3 9 (-103408239541802) false).map Grid.toRows)
private def box30208_5_gram6_left : Option (Grid 12) := box30208_5_gram6_leftRows.map Grid.ofRows
private theorem box30208_5_gram6_left_eq : splitChild? row30208Orientation.signs box30208_5_gram6_run0 0 0 3 9 (-103408239541802) false = box30208_5_gram6_left := by decide +kernel

private def box30208_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram6_run0 0 0 3 9 (-103408239541802) true).map Grid.toRows)
private def box30208_5_gram6_right : Option (Grid 12) := box30208_5_gram6_rightRows.map Grid.ofRows
private theorem box30208_5_gram6_right_eq : splitChild? row30208Orientation.signs box30208_5_gram6_run0 0 0 3 9 (-103408239541802) true = box30208_5_gram6_right := by decide +kernel

private def box30208_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram6_left.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_5_gram7_run0 : Option (Grid 12) := box30208_5_gram7_run0Rows.map Grid.ofRows
private theorem box30208_5_gram7_run0_eq : (box30208_5_gram6_left.bind (run row30208Orientation.signs 1 0x9083)) = box30208_5_gram7_run0 := by decide +kernel

private theorem box30208_5_gram7_run : box30208_5_gram6_left.bind (run row30208Orientation.signs 1 0x9083) = box30208_5_gram7_run0 :=
  box30208_5_gram7_run0_eq

def box30208_5_gram7 : Tree 12 := .close 1 0x9083
private theorem box30208_5_gram7_checked : box30208_5_gram7.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box30208_5_gram7_run (by decide +kernel)

private def box30208_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram6_right.bind (run row30208Orientation.signs 22 0xb2a821b78270b2a872a880939063603272963296928682b571a561a482a6a1b5a697a397ba87a98787937693))).map Grid.toRows)
private def box30208_5_gram8_run0 : Option (Grid 12) := box30208_5_gram8_run0Rows.map Grid.ofRows
private theorem box30208_5_gram8_run0_eq : (box30208_5_gram6_right.bind (run row30208Orientation.signs 22 0xb2a821b78270b2a872a880939063603272963296928682b571a561a482a6a1b5a697a397ba87a98787937693)) = box30208_5_gram8_run0 := by decide +kernel

private theorem box30208_5_gram8_run : box30208_5_gram6_right.bind (run row30208Orientation.signs 22 0xb2a821b78270b2a872a880939063603272963296928682b571a561a482a6a1b5a697a397ba87a98787937693) = box30208_5_gram8_run0 :=
  box30208_5_gram8_run0_eq

private def box30208_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram8_run0 0 0 8 9 (138226059143682) false).map Grid.toRows)
private def box30208_5_gram8_left : Option (Grid 12) := box30208_5_gram8_leftRows.map Grid.ofRows
private theorem box30208_5_gram8_left_eq : splitChild? row30208Orientation.signs box30208_5_gram8_run0 0 0 8 9 (138226059143682) false = box30208_5_gram8_left := by decide +kernel

private def box30208_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram8_run0 0 0 8 9 (138226059143682) true).map Grid.toRows)
private def box30208_5_gram8_right : Option (Grid 12) := box30208_5_gram8_rightRows.map Grid.ofRows
private theorem box30208_5_gram8_right_eq : splitChild? row30208Orientation.signs box30208_5_gram8_run0 0 0 8 9 (138226059143682) true = box30208_5_gram8_right := by decide +kernel

private def box30208_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram8_left.bind (run row30208Orientation.signs 32 0x31a881a7a397a3967196319691a4a894a963a641612031b721b7719661a4a1648164a6b1b6917691612071ba21b7a697a186718671a461a48164612074ba81b9a9b874b8b49821b7a18681946120))).map Grid.toRows)
private def box30208_5_gram9_run0 : Option (Grid 12) := box30208_5_gram9_run0Rows.map Grid.ofRows
private theorem box30208_5_gram9_run0_eq : (box30208_5_gram8_left.bind (run row30208Orientation.signs 32 0x31a881a7a397a3967196319691a4a894a963a641612031b721b7719661a4a1648164a6b1b6917691612071ba21b7a697a186718671a461a48164612074ba81b9a9b874b8b49821b7a18681946120)) = box30208_5_gram9_run0 := by decide +kernel

private def box30208_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram9_run0.bind (run row30208Orientation.signs 7 0x31a881a7a397a3967196319691a4))).map Grid.toRows)
private def box30208_5_gram9_run32 : Option (Grid 12) := box30208_5_gram9_run32Rows.map Grid.ofRows
private theorem box30208_5_gram9_run32_eq : (box30208_5_gram9_run0.bind (run row30208Orientation.signs 7 0x31a881a7a397a3967196319691a4)) = box30208_5_gram9_run32 := by decide +kernel

private theorem box30208_5_gram9_run : box30208_5_gram8_left.bind (run row30208Orientation.signs 39 0x31a881a7a397a3967196319691a4a894a963a641612031b721b7719661a4a1648164a6b1b6917691612071ba21b7a697a186718671a461a48164612074ba81b9a9b874b8b49821b7a18681946120) = box30208_5_gram9_run32 :=
  run_from_eq row30208Orientation.signs 32 7 0x31a881a7a397a3967196319691a4a894a963a641612031b721b7719661a4a1648164a6b1b6917691612071ba21b7a697a186718671a461a48164612074ba81b9a9b874b8b49821b7a18681946120 box30208_5_gram9_run0_eq (box30208_5_gram9_run32_eq)

def box30208_5_gram9 : Tree 12 := .close 39 0x31a881a7a397a3967196319691a4a894a963a641612031b721b7719661a4a1648164a6b1b6917691612071ba21b7a697a186718671a461a48164612074ba81b9a9b874b8b49821b7a18681946120
private theorem box30208_5_gram9_checked : box30208_5_gram9.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box30208_5_gram9_run (by decide +kernel)

private def box30208_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram8_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_5_gram10_run0 : Option (Grid 12) := box30208_5_gram10_run0Rows.map Grid.ofRows
private theorem box30208_5_gram10_run0_eq : (box30208_5_gram8_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_5_gram10_run0 := by decide +kernel

private theorem box30208_5_gram10_run : box30208_5_gram8_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_5_gram10_run0 :=
  box30208_5_gram10_run0_eq

def box30208_5_gram10 : Tree 12 := .close 1 0x9083
private theorem box30208_5_gram10_checked : box30208_5_gram10.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box30208_5_gram10_run (by decide +kernel)

def box30208_5_gram8 : Tree 12 := .split 22 0xb2a821b78270b2a872a880939063603272963296928682b571a561a482a6a1b5a697a397ba87a98787937693 8 9 (138226059143682) box30208_5_gram9 box30208_5_gram10
private theorem box30208_5_gram8_checked : box30208_5_gram8.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box30208_5_gram8_run box30208_5_gram8_left_eq box30208_5_gram8_right_eq box30208_5_gram9_checked box30208_5_gram10_checked

def box30208_5_gram6 : Tree 12 := .split 2 0x81b9a9b8 3 9 (-103408239541802) box30208_5_gram7 box30208_5_gram8
private theorem box30208_5_gram6_checked : box30208_5_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box30208_5_gram6_run box30208_5_gram6_left_eq box30208_5_gram6_right_eq box30208_5_gram7_checked box30208_5_gram8_checked

private def box30208_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram5_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_5_gram11_run0 : Option (Grid 12) := box30208_5_gram11_run0Rows.map Grid.ofRows
private theorem box30208_5_gram11_run0_eq : (box30208_5_gram5_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_5_gram11_run0 := by decide +kernel

private theorem box30208_5_gram11_run : box30208_5_gram5_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_5_gram11_run0 :=
  box30208_5_gram11_run0_eq

def box30208_5_gram11 : Tree 12 := .close 1 0x9083
private theorem box30208_5_gram11_checked : box30208_5_gram11.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30208_5_gram11_run (by decide +kernel)

def box30208_5_gram5 : Tree 12 := .split 0 0x0 8 9 (158129232968205) box30208_5_gram6 box30208_5_gram11
private theorem box30208_5_gram5_checked : box30208_5_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box30208_5_gram5_run box30208_5_gram5_left_eq box30208_5_gram5_right_eq box30208_5_gram6_checked box30208_5_gram11_checked

private def box30208_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram4_right.bind (run row30208Orientation.signs 32 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7a697ba87a987a387608761a4a1648073a681ba71612087ba81ba71baa9b7a3b7a697ba87a987608761a476938073ba7187ba71bab3a8a9b781b721b7a164a681ba717120612071ba81b7a697a19772969286937676937251712021b771baa1b79376712021b782a6729692867693a697608782a6937661a47693a69793767693))).map Grid.toRows)
private def box30208_5_gram12_run0 : Option (Grid 12) := box30208_5_gram12_run0Rows.map Grid.ofRows
private theorem box30208_5_gram12_run0_eq : (box30208_5_gram4_right.bind (run row30208Orientation.signs 32 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7a697ba87a987a387608761a4a1648073a681ba71612087ba81ba71baa9b7a3b7a697ba87a987608761a476938073ba7187ba71bab3a8a9b781b721b7a164a681ba717120612071ba81b7a697a19772969286937676937251712021b771baa1b79376712021b782a6729692867693a697608782a6937661a47693a69793767693)) = box30208_5_gram12_run0 := by decide +kernel

private def box30208_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram12_run0.bind (run row30208Orientation.signs 32 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7a697ba87a987a387608761a4a1648073a681ba71612087ba81ba71baa9b7a3b7a697ba87a987608761a476938073ba7187ba71bab3a8a9b781b721b7a164a681))).map Grid.toRows)
private def box30208_5_gram12_run32 : Option (Grid 12) := box30208_5_gram12_run32Rows.map Grid.ofRows
private theorem box30208_5_gram12_run32_eq : (box30208_5_gram12_run0.bind (run row30208Orientation.signs 32 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7a697ba87a987a387608761a4a1648073a681ba71612087ba81ba71baa9b7a3b7a697ba87a987608761a476938073ba7187ba71bab3a8a9b781b721b7a164a681)) = box30208_5_gram12_run32 := by decide +kernel

private def box30208_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram12_run32.bind (run row30208Orientation.signs 19 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7))).map Grid.toRows)
private def box30208_5_gram12_run64 : Option (Grid 12) := box30208_5_gram12_run64Rows.map Grid.ofRows
private theorem box30208_5_gram12_run64_eq : (box30208_5_gram12_run32.bind (run row30208Orientation.signs 19 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7)) = box30208_5_gram12_run64 := by decide +kernel

private theorem box30208_5_gram12_run : box30208_5_gram4_right.bind (run row30208Orientation.signs 83 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7a697ba87a987a387608761a4a1648073a681ba71612087ba81ba71baa9b7a3b7a697ba87a987608761a476938073ba7187ba71bab3a8a9b781b721b7a164a681ba717120612071ba81b7a697a19772969286937676937251712021b771baa1b79376712021b782a6729692867693a697608782a6937661a47693a69793767693) = box30208_5_gram12_run64 :=
  run_from_eq row30208Orientation.signs 32 51 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7a697ba87a987a387608761a4a1648073a681ba71612087ba81ba71baa9b7a3b7a697ba87a987608761a476938073ba7187ba71bab3a8a9b781b721b7a164a681ba717120612071ba81b7a697a19772969286937676937251712021b771baa1b79376712021b782a6729692867693a697608782a6937661a47693a69793767693 box30208_5_gram12_run0_eq (run_from_eq row30208Orientation.signs 32 19 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7a697ba87a987a387608761a4a1648073a681ba71612087ba81ba71baa9b7a3b7a697ba87a987608761a476938073ba7187ba71bab3a8a9b781b721b7a164a681 box30208_5_gram12_run32_eq (box30208_5_gram12_run64_eq))

private def box30208_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram12_run64 0 0 8 9 (162163691949635) false).map Grid.toRows)
private def box30208_5_gram12_left : Option (Grid 12) := box30208_5_gram12_leftRows.map Grid.ofRows
private theorem box30208_5_gram12_left_eq : splitChild? row30208Orientation.signs box30208_5_gram12_run64 0 0 8 9 (162163691949635) false = box30208_5_gram12_left := by decide +kernel

private def box30208_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_5_gram12_run64 0 0 8 9 (162163691949635) true).map Grid.toRows)
private def box30208_5_gram12_right : Option (Grid 12) := box30208_5_gram12_rightRows.map Grid.ofRows
private theorem box30208_5_gram12_right_eq : splitChild? row30208Orientation.signs box30208_5_gram12_run64 0 0 8 9 (162163691949635) true = box30208_5_gram12_right := by decide +kernel

private def box30208_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram12_left.bind (run row30208Orientation.signs 4 0x2061602121706120))).map Grid.toRows)
private def box30208_5_gram13_run0 : Option (Grid 12) := box30208_5_gram13_run0Rows.map Grid.ofRows
private theorem box30208_5_gram13_run0_eq : (box30208_5_gram12_left.bind (run row30208Orientation.signs 4 0x2061602121706120)) = box30208_5_gram13_run0 := by decide +kernel

private theorem box30208_5_gram13_run : box30208_5_gram12_left.bind (run row30208Orientation.signs 4 0x2061602121706120) = box30208_5_gram13_run0 :=
  box30208_5_gram13_run0_eq

def box30208_5_gram13 : Tree 12 := .close 4 0x2061602121706120
private theorem box30208_5_gram13_checked : box30208_5_gram13.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box30208_5_gram13_run (by decide +kernel)

private def box30208_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_5_gram12_right.bind (run row30208Orientation.signs 4 0x2061602121706120))).map Grid.toRows)
private def box30208_5_gram14_run0 : Option (Grid 12) := box30208_5_gram14_run0Rows.map Grid.ofRows
private theorem box30208_5_gram14_run0_eq : (box30208_5_gram12_right.bind (run row30208Orientation.signs 4 0x2061602121706120)) = box30208_5_gram14_run0 := by decide +kernel

private theorem box30208_5_gram14_run : box30208_5_gram12_right.bind (run row30208Orientation.signs 4 0x2061602121706120) = box30208_5_gram14_run0 :=
  box30208_5_gram14_run0_eq

def box30208_5_gram14 : Tree 12 := .close 4 0x2061602121706120
private theorem box30208_5_gram14_checked : box30208_5_gram14.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box30208_5_gram14_run (by decide +kernel)

def box30208_5_gram12 : Tree 12 := .split 83 0x71ba60a880a7ba72a05150212170721050a2725161a4a06375a1a641a041612087ba71bab2a7a697ba87a987a387608761a4a1648073a681ba71612087ba81ba71baa9b7a3b7a697ba87a987608761a476938073ba7187ba71bab3a8a9b781b721b7a164a681ba717120612071ba81b7a697a19772969286937676937251712021b771baa1b79376712021b782a6729692867693a697608782a6937661a47693a69793767693 8 9 (162163691949635) box30208_5_gram13 box30208_5_gram14
private theorem box30208_5_gram12_checked : box30208_5_gram12.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30208_5_gram12_run box30208_5_gram12_left_eq box30208_5_gram12_right_eq box30208_5_gram13_checked box30208_5_gram14_checked

def box30208_5_gram4 : Tree 12 := .split 1 0xa987 3 9 (-75266677773763) box30208_5_gram5 box30208_5_gram12
private theorem box30208_5_gram4_checked : box30208_5_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_5_gram4_run box30208_5_gram4_left_eq box30208_5_gram4_right_eq box30208_5_gram5_checked box30208_5_gram12_checked

def box30208_5_gram0 : Tree 12 := .split 31 0x93b187ba85baba87608771b5b2a582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a885b7ba8787ba75a885b7ba87619487b3 8 9 (118322885319160) box30208_5_gram1 box30208_5_gram4
private theorem box30208_5_gram0_checked : box30208_5_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_5_start = true :=
  Tree.checkToFrom_split_eq box30208_5_gram0_run box30208_5_gram0_left_eq box30208_5_gram0_right_eq box30208_5_gram1_checked box30208_5_gram4_checked

def box30208_5 : CoherenceTree 12 := .box box30208_5_gram0

theorem box30208_5_checked : box30208_5.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30208_5_gram0)
    box30208_5_start_eq box30208_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
