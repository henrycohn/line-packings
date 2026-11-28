module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27688_6_start : Option (Grid 12) := box27688_6_startRows.map Grid.ofRows
private theorem box27688_6_start_eq : (some (angleStart row27688Pattern row27688Cuts (206004498580110, 206373934487043))) = box27688_6_start := by decide +kernel

private def box27688_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_start.bind (run row27688Orientation.signs 8 0x76b273a8b276438597b4508476b25481))).map Grid.toRows)
private def box27688_6_gram0_run0 : Option (Grid 12) := box27688_6_gram0_run0Rows.map Grid.ofRows
private theorem box27688_6_gram0_run0_eq : (box27688_6_start.bind (run row27688Orientation.signs 8 0x76b273a8b276438597b4508476b25481)) = box27688_6_gram0_run0 := by decide +kernel

private theorem box27688_6_gram0_run : box27688_6_start.bind (run row27688Orientation.signs 8 0x76b273a8b276438597b4508476b25481) = box27688_6_gram0_run0 :=
  box27688_6_gram0_run0_eq

private def box27688_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram0_run0 0 0 1 7 (-113219021286511) false).map Grid.toRows)
private def box27688_6_gram0_left : Option (Grid 12) := box27688_6_gram0_leftRows.map Grid.ofRows
private theorem box27688_6_gram0_left_eq : splitChild? row27688Orientation.signs box27688_6_gram0_run0 0 0 1 7 (-113219021286511) false = box27688_6_gram0_left := by decide +kernel

private def box27688_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram0_run0 0 0 1 7 (-113219021286511) true).map Grid.toRows)
private def box27688_6_gram0_right : Option (Grid 12) := box27688_6_gram0_rightRows.map Grid.ofRows
private theorem box27688_6_gram0_right_eq : splitChild? row27688Orientation.signs box27688_6_gram0_run0 0 0 1 7 (-113219021286511) true = box27688_6_gram0_right := by decide +kernel

private def box27688_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram0_left.bind (run row27688Orientation.signs 9 0x805150838051508380515083805173417041))).map Grid.toRows)
private def box27688_6_gram1_run0 : Option (Grid 12) := box27688_6_gram1_run0Rows.map Grid.ofRows
private theorem box27688_6_gram1_run0_eq : (box27688_6_gram0_left.bind (run row27688Orientation.signs 9 0x805150838051508380515083805173417041)) = box27688_6_gram1_run0 := by decide +kernel

private theorem box27688_6_gram1_run : box27688_6_gram0_left.bind (run row27688Orientation.signs 9 0x805150838051508380515083805173417041) = box27688_6_gram1_run0 :=
  box27688_6_gram1_run0_eq

private def box27688_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram1_run0 0 0 3 7 (72753127826739) false).map Grid.toRows)
private def box27688_6_gram1_left : Option (Grid 12) := box27688_6_gram1_leftRows.map Grid.ofRows
private theorem box27688_6_gram1_left_eq : splitChild? row27688Orientation.signs box27688_6_gram1_run0 0 0 3 7 (72753127826739) false = box27688_6_gram1_left := by decide +kernel

private def box27688_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram1_run0 0 0 3 7 (72753127826739) true).map Grid.toRows)
private def box27688_6_gram1_right : Option (Grid 12) := box27688_6_gram1_rightRows.map Grid.ofRows
private theorem box27688_6_gram1_right_eq : splitChild? row27688Orientation.signs box27688_6_gram1_run0 0 0 3 7 (72753127826739) true = box27688_6_gram1_right := by decide +kernel

private theorem box27688_6_gram2_run : box27688_6_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_6_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_6_gram1_left

private def box27688_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram1_left 0 0 1 7 (-153990245414438) false).map Grid.toRows)
private def box27688_6_gram2_left : Option (Grid 12) := box27688_6_gram2_leftRows.map Grid.ofRows
private theorem box27688_6_gram2_left_eq : splitChild? row27688Orientation.signs box27688_6_gram1_left 0 0 1 7 (-153990245414438) false = box27688_6_gram2_left := by decide +kernel

private def box27688_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram1_left 0 0 1 7 (-153990245414438) true).map Grid.toRows)
private def box27688_6_gram2_right : Option (Grid 12) := box27688_6_gram2_rightRows.map Grid.ofRows
private theorem box27688_6_gram2_right_eq : splitChild? row27688Orientation.signs box27688_6_gram1_left 0 0 1 7 (-153990245414438) true = box27688_6_gram2_right := by decide +kernel

private def box27688_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271))).map Grid.toRows)
private def box27688_6_gram3_run0 : Option (Grid 12) := box27688_6_gram3_run0Rows.map Grid.ofRows
private theorem box27688_6_gram3_run0_eq : (box27688_6_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271)) = box27688_6_gram3_run0 := by decide +kernel

private theorem box27688_6_gram3_run : box27688_6_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271) = box27688_6_gram3_run0 :=
  box27688_6_gram3_run0_eq

def box27688_6_gram3 : Tree 12 := .close 6 0x321021a7a287a18782713271
private theorem box27688_6_gram3_checked : box27688_6_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram3_run (by decide +kernel)

private theorem box27688_6_gram4_run : box27688_6_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_6_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_6_gram2_right

private def box27688_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram2_right 0 0 3 7 (46408617956358) false).map Grid.toRows)
private def box27688_6_gram4_left : Option (Grid 12) := box27688_6_gram4_leftRows.map Grid.ofRows
private theorem box27688_6_gram4_left_eq : splitChild? row27688Orientation.signs box27688_6_gram2_right 0 0 3 7 (46408617956358) false = box27688_6_gram4_left := by decide +kernel

private def box27688_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram2_right 0 0 3 7 (46408617956358) true).map Grid.toRows)
private def box27688_6_gram4_right : Option (Grid 12) := box27688_6_gram4_rightRows.map Grid.ofRows
private theorem box27688_6_gram4_right_eq : splitChild? row27688Orientation.signs box27688_6_gram2_right 0 0 3 7 (46408617956358) true = box27688_6_gram4_right := by decide +kernel

private theorem box27688_6_gram5_run : box27688_6_gram4_left.bind (run row27688Orientation.signs 0 0x0) = box27688_6_gram4_left :=
  run_from_zero row27688Orientation.signs 0 box27688_6_gram4_left

private def box27688_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram4_left 0 0 1 7 (-133604633350475) false).map Grid.toRows)
private def box27688_6_gram5_left : Option (Grid 12) := box27688_6_gram5_leftRows.map Grid.ofRows
private theorem box27688_6_gram5_left_eq : splitChild? row27688Orientation.signs box27688_6_gram4_left 0 0 1 7 (-133604633350475) false = box27688_6_gram5_left := by decide +kernel

private def box27688_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram4_left 0 0 1 7 (-133604633350475) true).map Grid.toRows)
private def box27688_6_gram5_right : Option (Grid 12) := box27688_6_gram5_rightRows.map Grid.ofRows
private theorem box27688_6_gram5_right_eq : splitChild? row27688Orientation.signs box27688_6_gram4_left 0 0 1 7 (-133604633350475) true = box27688_6_gram5_right := by decide +kernel

private def box27688_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram5_left.bind (run row27688Orientation.signs 32 0x63b9b27676b2b0626021b37032109673b2736173b062b370213063203210b276b27376b2a172b0625281602121303210b27361739740213063203210b27621303210b39790736321602197402130321090739670974021303210a287a1872173b07282713271753170313210))).map Grid.toRows)
private def box27688_6_gram6_run0 : Option (Grid 12) := box27688_6_gram6_run0Rows.map Grid.ofRows
private theorem box27688_6_gram6_run0_eq : (box27688_6_gram5_left.bind (run row27688Orientation.signs 32 0x63b9b27676b2b0626021b37032109673b2736173b062b370213063203210b276b27376b2a172b0625281602121303210b27361739740213063203210b27621303210b39790736321602197402130321090739670974021303210a287a1872173b07282713271753170313210)) = box27688_6_gram6_run0 := by decide +kernel

private def box27688_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram6_run0.bind (run row27688Orientation.signs 22 0x63b9b27676b2b0626021b37032109673b2736173b062b370213063203210b276b27376b2a172b06252816021))).map Grid.toRows)
private def box27688_6_gram6_run32 : Option (Grid 12) := box27688_6_gram6_run32Rows.map Grid.ofRows
private theorem box27688_6_gram6_run32_eq : (box27688_6_gram6_run0.bind (run row27688Orientation.signs 22 0x63b9b27676b2b0626021b37032109673b2736173b062b370213063203210b276b27376b2a172b06252816021)) = box27688_6_gram6_run32 := by decide +kernel

private theorem box27688_6_gram6_run : box27688_6_gram5_left.bind (run row27688Orientation.signs 54 0x63b9b27676b2b0626021b37032109673b2736173b062b370213063203210b276b27376b2a172b0625281602121303210b27361739740213063203210b27621303210b39790736321602197402130321090739670974021303210a287a1872173b07282713271753170313210) = box27688_6_gram6_run32 :=
  run_from_eq row27688Orientation.signs 32 22 0x63b9b27676b2b0626021b37032109673b2736173b062b370213063203210b276b27376b2a172b0625281602121303210b27361739740213063203210b27621303210b39790736321602197402130321090739670974021303210a287a1872173b07282713271753170313210 box27688_6_gram6_run0_eq (box27688_6_gram6_run32_eq)

private def box27688_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram6_run32 0 0 3 7 (33236363021168) false).map Grid.toRows)
private def box27688_6_gram6_left : Option (Grid 12) := box27688_6_gram6_leftRows.map Grid.ofRows
private theorem box27688_6_gram6_left_eq : splitChild? row27688Orientation.signs box27688_6_gram6_run32 0 0 3 7 (33236363021168) false = box27688_6_gram6_left := by decide +kernel

private def box27688_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram6_run32 0 0 3 7 (33236363021168) true).map Grid.toRows)
private def box27688_6_gram6_right : Option (Grid 12) := box27688_6_gram6_rightRows.map Grid.ofRows
private theorem box27688_6_gram6_right_eq : splitChild? row27688Orientation.signs box27688_6_gram6_run32 0 0 3 7 (33236363021168) true = box27688_6_gram6_right := by decide +kernel

private def box27688_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram6_left.bind (run row27688Orientation.signs 28 0xa15353a25372a352a152a2515321528752b6b5a375a3b573b2737563a152b37053ba63b9b397a38752b69673b573b2737563b0627031b370))).map Grid.toRows)
private def box27688_6_gram7_run0 : Option (Grid 12) := box27688_6_gram7_run0Rows.map Grid.ofRows
private theorem box27688_6_gram7_run0_eq : (box27688_6_gram6_left.bind (run row27688Orientation.signs 28 0xa15353a25372a352a152a2515321528752b6b5a375a3b573b2737563a152b37053ba63b9b397a38752b69673b573b2737563b0627031b370)) = box27688_6_gram7_run0 := by decide +kernel

private theorem box27688_6_gram7_run : box27688_6_gram6_left.bind (run row27688Orientation.signs 28 0xa15353a25372a352a152a2515321528752b6b5a375a3b573b2737563a152b37053ba63b9b397a38752b69673b573b2737563b0627031b370) = box27688_6_gram7_run0 :=
  box27688_6_gram7_run0_eq

def box27688_6_gram7 : Tree 12 := .close 28 0xa15353a25372a352a152a2515321528752b6b5a375a3b573b2737563a152b37053ba63b9b397a38752b69673b573b2737563b0627031b370
private theorem box27688_6_gram7_checked : box27688_6_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram7_run (by decide +kernel)

private def box27688_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387))).map Grid.toRows)
private def box27688_6_gram8_run0 : Option (Grid 12) := box27688_6_gram8_run0Rows.map Grid.ofRows
private theorem box27688_6_gram8_run0_eq : (box27688_6_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387)) = box27688_6_gram8_run0 := by decide +kernel

private theorem box27688_6_gram8_run : box27688_6_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387) = box27688_6_gram8_run0 :=
  box27688_6_gram8_run0_eq

def box27688_6_gram8 : Tree 12 := .close 2 0x53a7a387
private theorem box27688_6_gram8_checked : box27688_6_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram8_run (by decide +kernel)

def box27688_6_gram6 : Tree 12 := .split 54 0x63b9b27676b2b0626021b37032109673b2736173b062b370213063203210b276b27376b2a172b0625281602121303210b27361739740213063203210b27621303210b39790736321602197402130321090739670974021303210a287a1872173b07282713271753170313210 3 7 (33236363021168) box27688_6_gram7 box27688_6_gram8
private theorem box27688_6_gram6_checked : box27688_6_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram6_run box27688_6_gram6_left_eq box27688_6_gram6_right_eq box27688_6_gram7_checked box27688_6_gram8_checked

private def box27688_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram5_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_6_gram9_run0 : Option (Grid 12) := box27688_6_gram9_run0Rows.map Grid.ofRows
private theorem box27688_6_gram9_run0_eq : (box27688_6_gram5_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_6_gram9_run0 := by decide +kernel

private theorem box27688_6_gram9_run : box27688_6_gram5_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_6_gram9_run0 :=
  box27688_6_gram9_run0_eq

private def box27688_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram9_run0 0 0 3 7 (33236363021168) false).map Grid.toRows)
private def box27688_6_gram9_left : Option (Grid 12) := box27688_6_gram9_leftRows.map Grid.ofRows
private theorem box27688_6_gram9_left_eq : splitChild? row27688Orientation.signs box27688_6_gram9_run0 0 0 3 7 (33236363021168) false = box27688_6_gram9_left := by decide +kernel

private def box27688_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram9_run0 0 0 3 7 (33236363021168) true).map Grid.toRows)
private def box27688_6_gram9_right : Option (Grid 12) := box27688_6_gram9_rightRows.map Grid.ofRows
private theorem box27688_6_gram9_right_eq : splitChild? row27688Orientation.signs box27688_6_gram9_run0 0 0 3 7 (33236363021168) true = box27688_6_gram9_right := by decide +kernel

private def box27688_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram9_left.bind (run row27688Orientation.signs 14 0xb397b1939173217397403210b397907340319740a387b07243717031))).map Grid.toRows)
private def box27688_6_gram10_run0 : Option (Grid 12) := box27688_6_gram10_run0Rows.map Grid.ofRows
private theorem box27688_6_gram10_run0_eq : (box27688_6_gram9_left.bind (run row27688Orientation.signs 14 0xb397b1939173217397403210b397907340319740a387b07243717031)) = box27688_6_gram10_run0 := by decide +kernel

private theorem box27688_6_gram10_run : box27688_6_gram9_left.bind (run row27688Orientation.signs 14 0xb397b1939173217397403210b397907340319740a387b07243717031) = box27688_6_gram10_run0 :=
  box27688_6_gram10_run0_eq

private def box27688_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram10_run0 0 0 1 7 (-123411827318493) false).map Grid.toRows)
private def box27688_6_gram10_left : Option (Grid 12) := box27688_6_gram10_leftRows.map Grid.ofRows
private theorem box27688_6_gram10_left_eq : splitChild? row27688Orientation.signs box27688_6_gram10_run0 0 0 1 7 (-123411827318493) false = box27688_6_gram10_left := by decide +kernel

private def box27688_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram10_run0 0 0 1 7 (-123411827318493) true).map Grid.toRows)
private def box27688_6_gram10_right : Option (Grid 12) := box27688_6_gram10_rightRows.map Grid.ofRows
private theorem box27688_6_gram10_right_eq : splitChild? row27688Orientation.signs box27688_6_gram10_run0 0 0 1 7 (-123411827318493) true = box27688_6_gram10_right := by decide +kernel

private def box27688_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram10_left.bind (run row27688Orientation.signs 32 0xb741b731b49071b991b7b397b1a5a17575b3b5a375a3b493b573b1739173b0739073b062b37175415431974053bab3976097b1a5b2739073b3714031967032709740a187b1a5b573b173a1739073a17243717031))).map Grid.toRows)
private def box27688_6_gram11_run0 : Option (Grid 12) := box27688_6_gram11_run0Rows.map Grid.ofRows
private theorem box27688_6_gram11_run0_eq : (box27688_6_gram10_left.bind (run row27688Orientation.signs 32 0xb741b731b49071b991b7b397b1a5a17575b3b5a375a3b493b573b1739173b0739073b062b37175415431974053bab3976097b1a5b2739073b3714031967032709740a187b1a5b573b173a1739073a17243717031)) = box27688_6_gram11_run0 := by decide +kernel

private def box27688_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram11_run0.bind (run row27688Orientation.signs 10 0xb741b731b49071b991b7b397b1a5a17575b3b5a3))).map Grid.toRows)
private def box27688_6_gram11_run32 : Option (Grid 12) := box27688_6_gram11_run32Rows.map Grid.ofRows
private theorem box27688_6_gram11_run32_eq : (box27688_6_gram11_run0.bind (run row27688Orientation.signs 10 0xb741b731b49071b991b7b397b1a5a17575b3b5a3)) = box27688_6_gram11_run32 := by decide +kernel

private theorem box27688_6_gram11_run : box27688_6_gram10_left.bind (run row27688Orientation.signs 42 0xb741b731b49071b991b7b397b1a5a17575b3b5a375a3b493b573b1739173b0739073b062b37175415431974053bab3976097b1a5b2739073b3714031967032709740a187b1a5b573b173a1739073a17243717031) = box27688_6_gram11_run32 :=
  run_from_eq row27688Orientation.signs 32 10 0xb741b731b49071b991b7b397b1a5a17575b3b5a375a3b493b573b1739173b0739073b062b37175415431974053bab3976097b1a5b2739073b3714031967032709740a187b1a5b573b173a1739073a17243717031 box27688_6_gram11_run0_eq (box27688_6_gram11_run32_eq)

def box27688_6_gram11 : Tree 12 := .close 42 0xb741b731b49071b991b7b397b1a5a17575b3b5a375a3b493b573b1739173b0739073b062b37175415431974053bab3976097b1a5b2739073b3714031967032709740a187b1a5b573b173a1739073a17243717031
private theorem box27688_6_gram11_checked : box27688_6_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram11_run (by decide +kernel)

private def box27688_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram10_right.bind (run row27688Orientation.signs 11 0xa15252b6b573b273527321733270a18775a375417031))).map Grid.toRows)
private def box27688_6_gram12_run0 : Option (Grid 12) := box27688_6_gram12_run0Rows.map Grid.ofRows
private theorem box27688_6_gram12_run0_eq : (box27688_6_gram10_right.bind (run row27688Orientation.signs 11 0xa15252b6b573b273527321733270a18775a375417031)) = box27688_6_gram12_run0 := by decide +kernel

private theorem box27688_6_gram12_run : box27688_6_gram10_right.bind (run row27688Orientation.signs 11 0xa15252b6b573b273527321733270a18775a375417031) = box27688_6_gram12_run0 :=
  box27688_6_gram12_run0_eq

def box27688_6_gram12 : Tree 12 := .close 11 0xa15252b6b573b273527321733270a18775a375417031
private theorem box27688_6_gram12_checked : box27688_6_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram12_run (by decide +kernel)

def box27688_6_gram10 : Tree 12 := .split 14 0xb397b1939173217397403210b397907340319740a387b07243717031 1 7 (-123411827318493) box27688_6_gram11 box27688_6_gram12
private theorem box27688_6_gram10_checked : box27688_6_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram10_run box27688_6_gram10_left_eq box27688_6_gram10_right_eq box27688_6_gram11_checked box27688_6_gram12_checked

private def box27688_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram9_right.bind (run row27688Orientation.signs 7 0xa38773a5a37575a353a7a3877531))).map Grid.toRows)
private def box27688_6_gram13_run0 : Option (Grid 12) := box27688_6_gram13_run0Rows.map Grid.ofRows
private theorem box27688_6_gram13_run0_eq : (box27688_6_gram9_right.bind (run row27688Orientation.signs 7 0xa38773a5a37575a353a7a3877531)) = box27688_6_gram13_run0 := by decide +kernel

private theorem box27688_6_gram13_run : box27688_6_gram9_right.bind (run row27688Orientation.signs 7 0xa38773a5a37575a353a7a3877531) = box27688_6_gram13_run0 :=
  box27688_6_gram13_run0_eq

def box27688_6_gram13 : Tree 12 := .close 7 0xa38773a5a37575a353a7a3877531
private theorem box27688_6_gram13_checked : box27688_6_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram13_run (by decide +kernel)

def box27688_6_gram9 : Tree 12 := .split 2 0x40314371 3 7 (33236363021168) box27688_6_gram10 box27688_6_gram13
private theorem box27688_6_gram9_checked : box27688_6_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram9_run box27688_6_gram9_left_eq box27688_6_gram9_right_eq box27688_6_gram10_checked box27688_6_gram13_checked

def box27688_6_gram5 : Tree 12 := .split 0 0x0 1 7 (-133604633350475) box27688_6_gram6 box27688_6_gram9
private theorem box27688_6_gram5_checked : box27688_6_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram5_run box27688_6_gram5_left_eq box27688_6_gram5_right_eq box27688_6_gram6_checked box27688_6_gram9_checked

private def box27688_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531))).map Grid.toRows)
private def box27688_6_gram14_run0 : Option (Grid 12) := box27688_6_gram14_run0Rows.map Grid.ofRows
private theorem box27688_6_gram14_run0_eq : (box27688_6_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531)) = box27688_6_gram14_run0 := by decide +kernel

private theorem box27688_6_gram14_run : box27688_6_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531) = box27688_6_gram14_run0 :=
  box27688_6_gram14_run0_eq

def box27688_6_gram14 : Tree 12 := .close 4 0x53a7a38775837531
private theorem box27688_6_gram14_checked : box27688_6_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram14_run (by decide +kernel)

def box27688_6_gram4 : Tree 12 := .split 0 0x0 3 7 (46408617956358) box27688_6_gram5 box27688_6_gram14
private theorem box27688_6_gram4_checked : box27688_6_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram4_run box27688_6_gram4_left_eq box27688_6_gram4_right_eq box27688_6_gram5_checked box27688_6_gram14_checked

def box27688_6_gram2 : Tree 12 := .split 0 0x0 1 7 (-153990245414438) box27688_6_gram3 box27688_6_gram4
private theorem box27688_6_gram2_checked : box27688_6_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram2_run box27688_6_gram2_left_eq box27688_6_gram2_right_eq box27688_6_gram3_checked box27688_6_gram4_checked

private def box27688_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram1_right.bind (run row27688Orientation.signs 4 0x7310708370317130))).map Grid.toRows)
private def box27688_6_gram15_run0 : Option (Grid 12) := box27688_6_gram15_run0Rows.map Grid.ofRows
private theorem box27688_6_gram15_run0_eq : (box27688_6_gram1_right.bind (run row27688Orientation.signs 4 0x7310708370317130)) = box27688_6_gram15_run0 := by decide +kernel

private theorem box27688_6_gram15_run : box27688_6_gram1_right.bind (run row27688Orientation.signs 4 0x7310708370317130) = box27688_6_gram15_run0 :=
  box27688_6_gram15_run0_eq

def box27688_6_gram15 : Tree 12 := .close 4 0x7310708370317130
private theorem box27688_6_gram15_checked : box27688_6_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram15_run (by decide +kernel)

def box27688_6_gram1 : Tree 12 := .split 9 0x805150838051508380515083805173417041 3 7 (72753127826739) box27688_6_gram2 box27688_6_gram15
private theorem box27688_6_gram1_checked : box27688_6_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram1_run box27688_6_gram1_left_eq box27688_6_gram1_right_eq box27688_6_gram2_checked box27688_6_gram15_checked

private def box27688_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram0_right.bind (run row27688Orientation.signs 6 0x805150838051508380517541))).map Grid.toRows)
private def box27688_6_gram16_run0 : Option (Grid 12) := box27688_6_gram16_run0Rows.map Grid.ofRows
private theorem box27688_6_gram16_run0_eq : (box27688_6_gram0_right.bind (run row27688Orientation.signs 6 0x805150838051508380517541)) = box27688_6_gram16_run0 := by decide +kernel

private theorem box27688_6_gram16_run : box27688_6_gram0_right.bind (run row27688Orientation.signs 6 0x805150838051508380517541) = box27688_6_gram16_run0 :=
  box27688_6_gram16_run0_eq

private def box27688_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram16_run0 0 0 3 7 (97564173193809) false).map Grid.toRows)
private def box27688_6_gram16_left : Option (Grid 12) := box27688_6_gram16_leftRows.map Grid.ofRows
private theorem box27688_6_gram16_left_eq : splitChild? row27688Orientation.signs box27688_6_gram16_run0 0 0 3 7 (97564173193809) false = box27688_6_gram16_left := by decide +kernel

private def box27688_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram16_run0 0 0 3 7 (97564173193809) true).map Grid.toRows)
private def box27688_6_gram16_right : Option (Grid 12) := box27688_6_gram16_rightRows.map Grid.ofRows
private theorem box27688_6_gram16_right_eq : splitChild? row27688Orientation.signs box27688_6_gram16_run0 0 0 3 7 (97564173193809) true = box27688_6_gram16_right := by decide +kernel

private theorem box27688_6_gram17_run : box27688_6_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_6_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_6_gram16_left

private def box27688_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram16_left 0 0 1 7 (-66641564686245) false).map Grid.toRows)
private def box27688_6_gram17_left : Option (Grid 12) := box27688_6_gram17_leftRows.map Grid.ofRows
private theorem box27688_6_gram17_left_eq : splitChild? row27688Orientation.signs box27688_6_gram16_left 0 0 1 7 (-66641564686245) false = box27688_6_gram17_left := by decide +kernel

private def box27688_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram16_left 0 0 1 7 (-66641564686245) true).map Grid.toRows)
private def box27688_6_gram17_right : Option (Grid 12) := box27688_6_gram17_rightRows.map Grid.ofRows
private theorem box27688_6_gram17_right_eq : splitChild? row27688Orientation.signs box27688_6_gram16_left 0 0 1 7 (-66641564686245) true = box27688_6_gram17_right := by decide +kernel

private theorem box27688_6_gram18_run : box27688_6_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_6_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_6_gram17_left

private def box27688_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram17_left 0 0 3 7 (58814140639893) false).map Grid.toRows)
private def box27688_6_gram18_left : Option (Grid 12) := box27688_6_gram18_leftRows.map Grid.ofRows
private theorem box27688_6_gram18_left_eq : splitChild? row27688Orientation.signs box27688_6_gram17_left 0 0 3 7 (58814140639893) false = box27688_6_gram18_left := by decide +kernel

private def box27688_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram17_left 0 0 3 7 (58814140639893) true).map Grid.toRows)
private def box27688_6_gram18_right : Option (Grid 12) := box27688_6_gram18_rightRows.map Grid.ofRows
private theorem box27688_6_gram18_right_eq : splitChild? row27688Orientation.signs box27688_6_gram17_left 0 0 3 7 (58814140639893) true = box27688_6_gram18_right := by decide +kernel

private theorem box27688_6_gram19_run : box27688_6_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_6_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_6_gram18_left

private def box27688_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram18_left 0 0 1 7 (-89930292986378) false).map Grid.toRows)
private def box27688_6_gram19_left : Option (Grid 12) := box27688_6_gram19_leftRows.map Grid.ofRows
private theorem box27688_6_gram19_left_eq : splitChild? row27688Orientation.signs box27688_6_gram18_left 0 0 1 7 (-89930292986378) false = box27688_6_gram19_left := by decide +kernel

private def box27688_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram18_left 0 0 1 7 (-89930292986378) true).map Grid.toRows)
private def box27688_6_gram19_right : Option (Grid 12) := box27688_6_gram19_rightRows.map Grid.ofRows
private theorem box27688_6_gram19_right_eq : splitChild? row27688Orientation.signs box27688_6_gram18_left 0 0 1 7 (-89930292986378) true = box27688_6_gram19_right := by decide +kernel

private theorem box27688_6_gram20_run : box27688_6_gram19_left.bind (run row27688Orientation.signs 0 0x0) = box27688_6_gram19_left :=
  run_from_zero row27688Orientation.signs 0 box27688_6_gram19_left

private def box27688_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram19_left 0 0 3 7 (39439124362935) false).map Grid.toRows)
private def box27688_6_gram20_left : Option (Grid 12) := box27688_6_gram20_leftRows.map Grid.ofRows
private theorem box27688_6_gram20_left_eq : splitChild? row27688Orientation.signs box27688_6_gram19_left 0 0 3 7 (39439124362935) false = box27688_6_gram20_left := by decide +kernel

private def box27688_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram19_left 0 0 3 7 (39439124362935) true).map Grid.toRows)
private def box27688_6_gram20_right : Option (Grid 12) := box27688_6_gram20_rightRows.map Grid.ofRows
private theorem box27688_6_gram20_right_eq : splitChild? row27688Orientation.signs box27688_6_gram19_left 0 0 3 7 (39439124362935) true = box27688_6_gram20_right := by decide +kernel

private def box27688_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram20_left.bind (run row27688Orientation.signs 3 0xb37575a3a387))).map Grid.toRows)
private def box27688_6_gram21_run0 : Option (Grid 12) := box27688_6_gram21_run0Rows.map Grid.ofRows
private theorem box27688_6_gram21_run0_eq : (box27688_6_gram20_left.bind (run row27688Orientation.signs 3 0xb37575a3a387)) = box27688_6_gram21_run0 := by decide +kernel

private theorem box27688_6_gram21_run : box27688_6_gram20_left.bind (run row27688Orientation.signs 3 0xb37575a3a387) = box27688_6_gram21_run0 :=
  box27688_6_gram21_run0_eq

private def box27688_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram21_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27688_6_gram21_left : Option (Grid 12) := box27688_6_gram21_leftRows.map Grid.ofRows
private theorem box27688_6_gram21_left_eq : splitChild? row27688Orientation.signs box27688_6_gram21_run0 0 0 1 7 (-101574657136445) false = box27688_6_gram21_left := by decide +kernel

private def box27688_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram21_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27688_6_gram21_right : Option (Grid 12) := box27688_6_gram21_rightRows.map Grid.ofRows
private theorem box27688_6_gram21_right_eq : splitChild? row27688Orientation.signs box27688_6_gram21_run0 0 0 1 7 (-101574657136445) true = box27688_6_gram21_right := by decide +kernel

private def box27688_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram21_left.bind (run row27688Orientation.signs 13 0x21a552b6b573b273b39797405273217340313270a18743717031))).map Grid.toRows)
private def box27688_6_gram22_run0 : Option (Grid 12) := box27688_6_gram22_run0Rows.map Grid.ofRows
private theorem box27688_6_gram22_run0_eq : (box27688_6_gram21_left.bind (run row27688Orientation.signs 13 0x21a552b6b573b273b39797405273217340313270a18743717031)) = box27688_6_gram22_run0 := by decide +kernel

private theorem box27688_6_gram22_run : box27688_6_gram21_left.bind (run row27688Orientation.signs 13 0x21a552b6b573b273b39797405273217340313270a18743717031) = box27688_6_gram22_run0 :=
  box27688_6_gram22_run0_eq

def box27688_6_gram22 : Tree 12 := .close 13 0x21a552b6b573b273b39797405273217340313270a18743717031
private theorem box27688_6_gram22_checked : box27688_6_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram22_run (by decide +kernel)

private def box27688_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram21_right.bind (run row27688Orientation.signs 6 0xb1a5b5734031a18775814371))).map Grid.toRows)
private def box27688_6_gram23_run0 : Option (Grid 12) := box27688_6_gram23_run0Rows.map Grid.ofRows
private theorem box27688_6_gram23_run0_eq : (box27688_6_gram21_right.bind (run row27688Orientation.signs 6 0xb1a5b5734031a18775814371)) = box27688_6_gram23_run0 := by decide +kernel

private theorem box27688_6_gram23_run : box27688_6_gram21_right.bind (run row27688Orientation.signs 6 0xb1a5b5734031a18775814371) = box27688_6_gram23_run0 :=
  box27688_6_gram23_run0_eq

private def box27688_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram23_run0 0 0 3 7 (29751616224456) false).map Grid.toRows)
private def box27688_6_gram23_left : Option (Grid 12) := box27688_6_gram23_leftRows.map Grid.ofRows
private theorem box27688_6_gram23_left_eq : splitChild? row27688Orientation.signs box27688_6_gram23_run0 0 0 3 7 (29751616224456) false = box27688_6_gram23_left := by decide +kernel

private def box27688_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram23_run0 0 0 3 7 (29751616224456) true).map Grid.toRows)
private def box27688_6_gram23_right : Option (Grid 12) := box27688_6_gram23_rightRows.map Grid.ofRows
private theorem box27688_6_gram23_right_eq : splitChild? row27688Orientation.signs box27688_6_gram23_run0 0 0 3 7 (29751616224456) true = box27688_6_gram23_right := by decide +kernel

private def box27688_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram23_left.bind (run row27688Orientation.signs 21 0x52b6b573b273b371b397b19797409140b1a55273a1739073403132709740a387b1739143b37143717031))).map Grid.toRows)
private def box27688_6_gram24_run0 : Option (Grid 12) := box27688_6_gram24_run0Rows.map Grid.ofRows
private theorem box27688_6_gram24_run0_eq : (box27688_6_gram23_left.bind (run row27688Orientation.signs 21 0x52b6b573b273b371b397b19797409140b1a55273a1739073403132709740a387b1739143b37143717031)) = box27688_6_gram24_run0 := by decide +kernel

private theorem box27688_6_gram24_run : box27688_6_gram23_left.bind (run row27688Orientation.signs 21 0x52b6b573b273b371b397b19797409140b1a55273a1739073403132709740a387b1739143b37143717031) = box27688_6_gram24_run0 :=
  box27688_6_gram24_run0_eq

def box27688_6_gram24 : Tree 12 := .close 21 0x52b6b573b273b371b397b19797409140b1a55273a1739073403132709740a387b1739143b37143717031
private theorem box27688_6_gram24_checked : box27688_6_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram24_run (by decide +kernel)

private def box27688_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram23_right.bind (run row27688Orientation.signs 20 0xb265b573b2735273b39752b675a3b27353719740b3a9b5a7b37575a3a97340313270a38743717031))).map Grid.toRows)
private def box27688_6_gram25_run0 : Option (Grid 12) := box27688_6_gram25_run0Rows.map Grid.ofRows
private theorem box27688_6_gram25_run0_eq : (box27688_6_gram23_right.bind (run row27688Orientation.signs 20 0xb265b573b2735273b39752b675a3b27353719740b3a9b5a7b37575a3a97340313270a38743717031)) = box27688_6_gram25_run0 := by decide +kernel

private theorem box27688_6_gram25_run : box27688_6_gram23_right.bind (run row27688Orientation.signs 20 0xb265b573b2735273b39752b675a3b27353719740b3a9b5a7b37575a3a97340313270a38743717031) = box27688_6_gram25_run0 :=
  box27688_6_gram25_run0_eq

def box27688_6_gram25 : Tree 12 := .close 20 0xb265b573b2735273b39752b675a3b27353719740b3a9b5a7b37575a3a97340313270a38743717031
private theorem box27688_6_gram25_checked : box27688_6_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram25_run (by decide +kernel)

def box27688_6_gram23 : Tree 12 := .split 6 0xb1a5b5734031a18775814371 3 7 (29751616224456) box27688_6_gram24 box27688_6_gram25
private theorem box27688_6_gram23_checked : box27688_6_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram23_run box27688_6_gram23_left_eq box27688_6_gram23_right_eq box27688_6_gram24_checked box27688_6_gram25_checked

def box27688_6_gram21 : Tree 12 := .split 3 0xb37575a3a387 1 7 (-101574657136445) box27688_6_gram22 box27688_6_gram23
private theorem box27688_6_gram21_checked : box27688_6_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram21_run box27688_6_gram21_left_eq box27688_6_gram21_right_eq box27688_6_gram22_checked box27688_6_gram23_checked

private def box27688_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram20_right.bind (run row27688Orientation.signs 4 0x75a3537175a3a387))).map Grid.toRows)
private def box27688_6_gram26_run0 : Option (Grid 12) := box27688_6_gram26_run0Rows.map Grid.ofRows
private theorem box27688_6_gram26_run0_eq : (box27688_6_gram20_right.bind (run row27688Orientation.signs 4 0x75a3537175a3a387)) = box27688_6_gram26_run0 := by decide +kernel

private theorem box27688_6_gram26_run : box27688_6_gram20_right.bind (run row27688Orientation.signs 4 0x75a3537175a3a387) = box27688_6_gram26_run0 :=
  box27688_6_gram26_run0_eq

private def box27688_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram26_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27688_6_gram26_left : Option (Grid 12) := box27688_6_gram26_leftRows.map Grid.ofRows
private theorem box27688_6_gram26_left_eq : splitChild? row27688Orientation.signs box27688_6_gram26_run0 0 0 1 7 (-101574657136445) false = box27688_6_gram26_left := by decide +kernel

private def box27688_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram26_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27688_6_gram26_right : Option (Grid 12) := box27688_6_gram26_rightRows.map Grid.ofRows
private theorem box27688_6_gram26_right_eq : splitChild? row27688Orientation.signs box27688_6_gram26_run0 0 0 1 7 (-101574657136445) true = box27688_6_gram26_right := by decide +kernel

private def box27688_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram26_left.bind (run row27688Orientation.signs 11 0x43b9b3a5b475a375437575a3b5735471537173517531))).map Grid.toRows)
private def box27688_6_gram27_run0 : Option (Grid 12) := box27688_6_gram27_run0Rows.map Grid.ofRows
private theorem box27688_6_gram27_run0_eq : (box27688_6_gram26_left.bind (run row27688Orientation.signs 11 0x43b9b3a5b475a375437575a3b5735471537173517531)) = box27688_6_gram27_run0 := by decide +kernel

private theorem box27688_6_gram27_run : box27688_6_gram26_left.bind (run row27688Orientation.signs 11 0x43b9b3a5b475a375437575a3b5735471537173517531) = box27688_6_gram27_run0 :=
  box27688_6_gram27_run0_eq

def box27688_6_gram27 : Tree 12 := .close 11 0x43b9b3a5b475a375437575a3b5735471537173517531
private theorem box27688_6_gram27_checked : box27688_6_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram27_run (by decide +kernel)

private def box27688_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram26_right.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b397b3759740403143717031))).map Grid.toRows)
private def box27688_6_gram28_run0 : Option (Grid 12) := box27688_6_gram28_run0Rows.map Grid.ofRows
private theorem box27688_6_gram28_run0_eq : (box27688_6_gram26_right.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b397b3759740403143717031)) = box27688_6_gram28_run0 := by decide +kernel

private theorem box27688_6_gram28_run : box27688_6_gram26_right.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b397b3759740403143717031) = box27688_6_gram28_run0 :=
  box27688_6_gram28_run0_eq

def box27688_6_gram28 : Tree 12 := .close 11 0x52b6b573b27352733270b397b3759740403143717031
private theorem box27688_6_gram28_checked : box27688_6_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram28_run (by decide +kernel)

def box27688_6_gram26 : Tree 12 := .split 4 0x75a3537175a3a387 1 7 (-101574657136445) box27688_6_gram27 box27688_6_gram28
private theorem box27688_6_gram26_checked : box27688_6_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram26_run box27688_6_gram26_left_eq box27688_6_gram26_right_eq box27688_6_gram27_checked box27688_6_gram28_checked

def box27688_6_gram20 : Tree 12 := .split 0 0x0 3 7 (39439124362935) box27688_6_gram21 box27688_6_gram26
private theorem box27688_6_gram20_checked : box27688_6_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram20_run box27688_6_gram20_left_eq box27688_6_gram20_right_eq box27688_6_gram21_checked box27688_6_gram26_checked

private theorem box27688_6_gram29_run : box27688_6_gram19_right.bind (run row27688Orientation.signs 0 0x0) = box27688_6_gram19_right :=
  run_from_zero row27688Orientation.signs 0 box27688_6_gram19_right

private def box27688_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram19_right 0 0 3 7 (39439124362935) false).map Grid.toRows)
private def box27688_6_gram29_left : Option (Grid 12) := box27688_6_gram29_leftRows.map Grid.ofRows
private theorem box27688_6_gram29_left_eq : splitChild? row27688Orientation.signs box27688_6_gram19_right 0 0 3 7 (39439124362935) false = box27688_6_gram29_left := by decide +kernel

private def box27688_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram19_right 0 0 3 7 (39439124362935) true).map Grid.toRows)
private def box27688_6_gram29_right : Option (Grid 12) := box27688_6_gram29_rightRows.map Grid.ofRows
private theorem box27688_6_gram29_right_eq : splitChild? row27688Orientation.signs box27688_6_gram19_right 0 0 3 7 (39439124362935) true = box27688_6_gram29_right := by decide +kernel

private def box27688_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram29_left.bind (run row27688Orientation.signs 4 0xb375758175a3a387))).map Grid.toRows)
private def box27688_6_gram30_run0 : Option (Grid 12) := box27688_6_gram30_run0Rows.map Grid.ofRows
private theorem box27688_6_gram30_run0_eq : (box27688_6_gram29_left.bind (run row27688Orientation.signs 4 0xb375758175a3a387)) = box27688_6_gram30_run0 := by decide +kernel

private theorem box27688_6_gram30_run : box27688_6_gram29_left.bind (run row27688Orientation.signs 4 0xb375758175a3a387) = box27688_6_gram30_run0 :=
  box27688_6_gram30_run0_eq

private def box27688_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram30_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27688_6_gram30_left : Option (Grid 12) := box27688_6_gram30_leftRows.map Grid.ofRows
private theorem box27688_6_gram30_left_eq : splitChild? row27688Orientation.signs box27688_6_gram30_run0 0 0 1 7 (-78285928836312) false = box27688_6_gram30_left := by decide +kernel

private def box27688_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram30_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27688_6_gram30_right : Option (Grid 12) := box27688_6_gram30_rightRows.map Grid.ofRows
private theorem box27688_6_gram30_right_eq : splitChild? row27688Orientation.signs box27688_6_gram30_run0 0 0 1 7 (-78285928836312) true = box27688_6_gram30_right := by decide +kernel

private def box27688_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram30_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031b0a7a187a08743717031))).map Grid.toRows)
private def box27688_6_gram31_run0 : Option (Grid 12) := box27688_6_gram31_run0Rows.map Grid.ofRows
private theorem box27688_6_gram31_run0_eq : (box27688_6_gram30_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031b0a7a187a08743717031)) = box27688_6_gram31_run0 := by decide +kernel

private theorem box27688_6_gram31_run : box27688_6_gram30_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031b0a7a187a08743717031) = box27688_6_gram31_run0 :=
  box27688_6_gram31_run0_eq

private def box27688_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram31_run0 0 0 3 7 (29751616224456) false).map Grid.toRows)
private def box27688_6_gram31_left : Option (Grid 12) := box27688_6_gram31_leftRows.map Grid.ofRows
private theorem box27688_6_gram31_left_eq : splitChild? row27688Orientation.signs box27688_6_gram31_run0 0 0 3 7 (29751616224456) false = box27688_6_gram31_left := by decide +kernel

private def box27688_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram31_run0 0 0 3 7 (29751616224456) true).map Grid.toRows)
private def box27688_6_gram31_right : Option (Grid 12) := box27688_6_gram31_rightRows.map Grid.ofRows
private theorem box27688_6_gram31_right_eq : splitChild? row27688Orientation.signs box27688_6_gram31_run0 0 0 3 7 (29751616224456) true = box27688_6_gram31_right := by decide +kernel

private def box27688_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram31_left.bind (run row27688Orientation.signs 32 0xa751a18771a57532537152b6b573b27352737532537152b6b3947532b5715371b49052b6b273b0737532b571b37152b6b1a5b2735273b173a1733270a387b1a5b375b493b573537143717031))).map Grid.toRows)
private def box27688_6_gram32_run0 : Option (Grid 12) := box27688_6_gram32_run0Rows.map Grid.ofRows
private theorem box27688_6_gram32_run0_eq : (box27688_6_gram31_left.bind (run row27688Orientation.signs 32 0xa751a18771a57532537152b6b573b27352737532537152b6b3947532b5715371b49052b6b273b0737532b571b37152b6b1a5b2735273b173a1733270a387b1a5b375b493b573537143717031)) = box27688_6_gram32_run0 := by decide +kernel

private def box27688_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram32_run0.bind (run row27688Orientation.signs 6 0xa751a18771a57532537152b6))).map Grid.toRows)
private def box27688_6_gram32_run32 : Option (Grid 12) := box27688_6_gram32_run32Rows.map Grid.ofRows
private theorem box27688_6_gram32_run32_eq : (box27688_6_gram32_run0.bind (run row27688Orientation.signs 6 0xa751a18771a57532537152b6)) = box27688_6_gram32_run32 := by decide +kernel

private theorem box27688_6_gram32_run : box27688_6_gram31_left.bind (run row27688Orientation.signs 38 0xa751a18771a57532537152b6b573b27352737532537152b6b3947532b5715371b49052b6b273b0737532b571b37152b6b1a5b2735273b173a1733270a387b1a5b375b493b573537143717031) = box27688_6_gram32_run32 :=
  run_from_eq row27688Orientation.signs 32 6 0xa751a18771a57532537152b6b573b27352737532537152b6b3947532b5715371b49052b6b273b0737532b571b37152b6b1a5b2735273b173a1733270a387b1a5b375b493b573537143717031 box27688_6_gram32_run0_eq (box27688_6_gram32_run32_eq)

def box27688_6_gram32 : Tree 12 := .close 38 0xa751a18771a57532537152b6b573b27352737532537152b6b3947532b5715371b49052b6b273b0737532b571b37152b6b1a5b2735273b173a1733270a387b1a5b375b493b573537143717031
private theorem box27688_6_gram32_checked : box27688_6_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram32_run (by decide +kernel)

private def box27688_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram31_right.bind (run row27688Orientation.signs 21 0x7152753252b621a5b573b2735273b3a952b6b37575a3a973b573b273a273a17321733270b3a9a3877031))).map Grid.toRows)
private def box27688_6_gram33_run0 : Option (Grid 12) := box27688_6_gram33_run0Rows.map Grid.ofRows
private theorem box27688_6_gram33_run0_eq : (box27688_6_gram31_right.bind (run row27688Orientation.signs 21 0x7152753252b621a5b573b2735273b3a952b6b37575a3a973b573b273a273a17321733270b3a9a3877031)) = box27688_6_gram33_run0 := by decide +kernel

private theorem box27688_6_gram33_run : box27688_6_gram31_right.bind (run row27688Orientation.signs 21 0x7152753252b621a5b573b2735273b3a952b6b37575a3a973b573b273a273a17321733270b3a9a3877031) = box27688_6_gram33_run0 :=
  box27688_6_gram33_run0_eq

def box27688_6_gram33 : Tree 12 := .close 21 0x7152753252b621a5b573b2735273b3a952b6b37575a3a973b573b273a273a17321733270b3a9a3877031
private theorem box27688_6_gram33_checked : box27688_6_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram33_run (by decide +kernel)

def box27688_6_gram31 : Tree 12 := .split 9 0xa940a073a4714031b0a7a187a08743717031 3 7 (29751616224456) box27688_6_gram32 box27688_6_gram33
private theorem box27688_6_gram31_checked : box27688_6_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram31_run box27688_6_gram31_left_eq box27688_6_gram31_right_eq box27688_6_gram32_checked box27688_6_gram33_checked

private def box27688_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram30_right.bind (run row27688Orientation.signs 15 0xb490b073a940b375b493a47153714031b0a7a187a087b573758143717031))).map Grid.toRows)
private def box27688_6_gram34_run0 : Option (Grid 12) := box27688_6_gram34_run0Rows.map Grid.ofRows
private theorem box27688_6_gram34_run0_eq : (box27688_6_gram30_right.bind (run row27688Orientation.signs 15 0xb490b073a940b375b493a47153714031b0a7a187a087b573758143717031)) = box27688_6_gram34_run0 := by decide +kernel

private theorem box27688_6_gram34_run : box27688_6_gram30_right.bind (run row27688Orientation.signs 15 0xb490b073a940b375b493a47153714031b0a7a187a087b573758143717031) = box27688_6_gram34_run0 :=
  box27688_6_gram34_run0_eq

private def box27688_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram34_run0 0 0 3 7 (29751616224456) false).map Grid.toRows)
private def box27688_6_gram34_left : Option (Grid 12) := box27688_6_gram34_leftRows.map Grid.ofRows
private theorem box27688_6_gram34_left_eq : splitChild? row27688Orientation.signs box27688_6_gram34_run0 0 0 3 7 (29751616224456) false = box27688_6_gram34_left := by decide +kernel

private def box27688_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram34_run0 0 0 3 7 (29751616224456) true).map Grid.toRows)
private def box27688_6_gram34_right : Option (Grid 12) := box27688_6_gram34_rightRows.map Grid.ofRows
private theorem box27688_6_gram34_right_eq : splitChild? row27688Orientation.signs box27688_6_gram34_run0 0 0 3 7 (29751616224456) true = box27688_6_gram34_right := by decide +kernel

private def box27688_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram34_left.bind (run row27688Orientation.signs 16 0xa152a28752b6b573b27382735273217382703270b375b3948073537143717031))).map Grid.toRows)
private def box27688_6_gram35_run0 : Option (Grid 12) := box27688_6_gram35_run0Rows.map Grid.ofRows
private theorem box27688_6_gram35_run0_eq : (box27688_6_gram34_left.bind (run row27688Orientation.signs 16 0xa152a28752b6b573b27382735273217382703270b375b3948073537143717031)) = box27688_6_gram35_run0 := by decide +kernel

private theorem box27688_6_gram35_run : box27688_6_gram34_left.bind (run row27688Orientation.signs 16 0xa152a28752b6b573b27382735273217382703270b375b3948073537143717031) = box27688_6_gram35_run0 :=
  box27688_6_gram35_run0_eq

def box27688_6_gram35 : Tree 12 := .close 16 0xa152a28752b6b573b27382735273217382703270b375b3948073537143717031
private theorem box27688_6_gram35_checked : box27688_6_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram35_run (by decide +kernel)

private def box27688_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram34_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a9a3877031))).map Grid.toRows)
private def box27688_6_gram36_run0 : Option (Grid 12) := box27688_6_gram36_run0Rows.map Grid.ofRows
private theorem box27688_6_gram36_run0_eq : (box27688_6_gram34_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a9a3877031)) = box27688_6_gram36_run0 := by decide +kernel

private theorem box27688_6_gram36_run : box27688_6_gram34_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a9a3877031) = box27688_6_gram36_run0 :=
  box27688_6_gram36_run0_eq

def box27688_6_gram36 : Tree 12 := .close 9 0x52b652a3b573b273a2733270b3a9a3877031
private theorem box27688_6_gram36_checked : box27688_6_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram36_run (by decide +kernel)

def box27688_6_gram34 : Tree 12 := .split 15 0xb490b073a940b375b493a47153714031b0a7a187a087b573758143717031 3 7 (29751616224456) box27688_6_gram35 box27688_6_gram36
private theorem box27688_6_gram34_checked : box27688_6_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram34_run box27688_6_gram34_left_eq box27688_6_gram34_right_eq box27688_6_gram35_checked box27688_6_gram36_checked

def box27688_6_gram30 : Tree 12 := .split 4 0xb375758175a3a387 1 7 (-78285928836312) box27688_6_gram31 box27688_6_gram34
private theorem box27688_6_gram30_checked : box27688_6_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram30_run box27688_6_gram30_left_eq box27688_6_gram30_right_eq box27688_6_gram31_checked box27688_6_gram34_checked

private def box27688_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram29_right.bind (run row27688Orientation.signs 5 0xb573b3a975a3a973a387))).map Grid.toRows)
private def box27688_6_gram37_run0 : Option (Grid 12) := box27688_6_gram37_run0Rows.map Grid.ofRows
private theorem box27688_6_gram37_run0_eq : (box27688_6_gram29_right.bind (run row27688Orientation.signs 5 0xb573b3a975a3a973a387)) = box27688_6_gram37_run0 := by decide +kernel

private theorem box27688_6_gram37_run : box27688_6_gram29_right.bind (run row27688Orientation.signs 5 0xb573b3a975a3a973a387) = box27688_6_gram37_run0 :=
  box27688_6_gram37_run0_eq

private def box27688_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram37_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27688_6_gram37_left : Option (Grid 12) := box27688_6_gram37_leftRows.map Grid.ofRows
private theorem box27688_6_gram37_left_eq : splitChild? row27688Orientation.signs box27688_6_gram37_run0 0 0 1 7 (-78285928836312) false = box27688_6_gram37_left := by decide +kernel

private def box27688_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram37_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27688_6_gram37_right : Option (Grid 12) := box27688_6_gram37_rightRows.map Grid.ofRows
private theorem box27688_6_gram37_right_eq : splitChild? row27688Orientation.signs box27688_6_gram37_run0 0 0 1 7 (-78285928836312) true = box27688_6_gram37_right := by decide +kernel

private def box27688_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram37_left.bind (run row27688Orientation.signs 31 0x52b6b265b574b273b56275325471b49052b6b375b265b073b072b562753252b6b265b573b273527352b6b37575a3b573b273537140313270b37543717031))).map Grid.toRows)
private def box27688_6_gram38_run0 : Option (Grid 12) := box27688_6_gram38_run0Rows.map Grid.ofRows
private theorem box27688_6_gram38_run0_eq : (box27688_6_gram37_left.bind (run row27688Orientation.signs 31 0x52b6b265b574b273b56275325471b49052b6b375b265b073b072b562753252b6b265b573b273527352b6b37575a3b573b273537140313270b37543717031)) = box27688_6_gram38_run0 := by decide +kernel

private theorem box27688_6_gram38_run : box27688_6_gram37_left.bind (run row27688Orientation.signs 31 0x52b6b265b574b273b56275325471b49052b6b375b265b073b072b562753252b6b265b573b273527352b6b37575a3b573b273537140313270b37543717031) = box27688_6_gram38_run0 :=
  box27688_6_gram38_run0_eq

def box27688_6_gram38 : Tree 12 := .close 31 0x52b6b265b574b273b56275325471b49052b6b375b265b073b072b562753252b6b265b573b273527352b6b37575a3b573b273537140313270b37543717031
private theorem box27688_6_gram38_checked : box27688_6_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram38_run (by decide +kernel)

private def box27688_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram37_right.bind (run row27688Orientation.signs 13 0x5372735252b675a3b573b273527353713270b37575a353717031))).map Grid.toRows)
private def box27688_6_gram39_run0 : Option (Grid 12) := box27688_6_gram39_run0Rows.map Grid.ofRows
private theorem box27688_6_gram39_run0_eq : (box27688_6_gram37_right.bind (run row27688Orientation.signs 13 0x5372735252b675a3b573b273527353713270b37575a353717031)) = box27688_6_gram39_run0 := by decide +kernel

private theorem box27688_6_gram39_run : box27688_6_gram37_right.bind (run row27688Orientation.signs 13 0x5372735252b675a3b573b273527353713270b37575a353717031) = box27688_6_gram39_run0 :=
  box27688_6_gram39_run0_eq

def box27688_6_gram39 : Tree 12 := .close 13 0x5372735252b675a3b573b273527353713270b37575a353717031
private theorem box27688_6_gram39_checked : box27688_6_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram39_run (by decide +kernel)

def box27688_6_gram37 : Tree 12 := .split 5 0xb573b3a975a3a973a387 1 7 (-78285928836312) box27688_6_gram38 box27688_6_gram39
private theorem box27688_6_gram37_checked : box27688_6_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram37_run box27688_6_gram37_left_eq box27688_6_gram37_right_eq box27688_6_gram38_checked box27688_6_gram39_checked

def box27688_6_gram29 : Tree 12 := .split 0 0x0 3 7 (39439124362935) box27688_6_gram30 box27688_6_gram37
private theorem box27688_6_gram29_checked : box27688_6_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram29_run box27688_6_gram29_left_eq box27688_6_gram29_right_eq box27688_6_gram30_checked box27688_6_gram37_checked

def box27688_6_gram19 : Tree 12 := .split 0 0x0 1 7 (-89930292986378) box27688_6_gram20 box27688_6_gram29
private theorem box27688_6_gram19_checked : box27688_6_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram19_run box27688_6_gram19_left_eq box27688_6_gram19_right_eq box27688_6_gram20_checked box27688_6_gram29_checked

private def box27688_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram18_right.bind (run row27688Orientation.signs 31 0x3275326575835273327063b996b7b3a7a387538752b676b5b7a5b3a57385b5a375837083b5738573805370515031b3a7a3875387738575a38051a3875083))).map Grid.toRows)
private def box27688_6_gram40_run0 : Option (Grid 12) := box27688_6_gram40_run0Rows.map Grid.ofRows
private theorem box27688_6_gram40_run0_eq : (box27688_6_gram18_right.bind (run row27688Orientation.signs 31 0x3275326575835273327063b996b7b3a7a387538752b676b5b7a5b3a57385b5a375837083b5738573805370515031b3a7a3875387738575a38051a3875083)) = box27688_6_gram40_run0 := by decide +kernel

private theorem box27688_6_gram40_run : box27688_6_gram18_right.bind (run row27688Orientation.signs 31 0x3275326575835273327063b996b7b3a7a387538752b676b5b7a5b3a57385b5a375837083b5738573805370515031b3a7a3875387738575a38051a3875083) = box27688_6_gram40_run0 :=
  box27688_6_gram40_run0_eq

def box27688_6_gram40 : Tree 12 := .close 31 0x3275326575835273327063b996b7b3a7a387538752b676b5b7a5b3a57385b5a375837083b5738573805370515031b3a7a3875387738575a38051a3875083
private theorem box27688_6_gram40_checked : box27688_6_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram40_run (by decide +kernel)

def box27688_6_gram18 : Tree 12 := .split 0 0x0 3 7 (58814140639893) box27688_6_gram19 box27688_6_gram40
private theorem box27688_6_gram18_checked : box27688_6_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram18_run box27688_6_gram18_left_eq box27688_6_gram18_right_eq box27688_6_gram19_checked box27688_6_gram40_checked

private def box27688_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram17_right.bind (run row27688Orientation.signs 4 0xb1a7a187b1747541))).map Grid.toRows)
private def box27688_6_gram41_run0 : Option (Grid 12) := box27688_6_gram41_run0Rows.map Grid.ofRows
private theorem box27688_6_gram41_run0_eq : (box27688_6_gram17_right.bind (run row27688Orientation.signs 4 0xb1a7a187b1747541)) = box27688_6_gram41_run0 := by decide +kernel

private theorem box27688_6_gram41_run : box27688_6_gram17_right.bind (run row27688Orientation.signs 4 0xb1a7a187b1747541) = box27688_6_gram41_run0 :=
  box27688_6_gram41_run0_eq

private def box27688_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram41_run0 0 0 3 7 (53191132700388) false).map Grid.toRows)
private def box27688_6_gram41_left : Option (Grid 12) := box27688_6_gram41_leftRows.map Grid.ofRows
private theorem box27688_6_gram41_left_eq : splitChild? row27688Orientation.signs box27688_6_gram41_run0 0 0 3 7 (53191132700388) false = box27688_6_gram41_left := by decide +kernel

private def box27688_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram41_run0 0 0 3 7 (53191132700388) true).map Grid.toRows)
private def box27688_6_gram41_right : Option (Grid 12) := box27688_6_gram41_rightRows.map Grid.ofRows
private theorem box27688_6_gram41_right_eq : splitChild? row27688Orientation.signs box27688_6_gram41_run0 0 0 3 7 (53191132700388) true = box27688_6_gram41_right := by decide +kernel

private def box27688_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram41_left.bind (run row27688Orientation.signs 7 0x2130327070323270703232707031))).map Grid.toRows)
private def box27688_6_gram42_run0 : Option (Grid 12) := box27688_6_gram42_run0Rows.map Grid.ofRows
private theorem box27688_6_gram42_run0_eq : (box27688_6_gram41_left.bind (run row27688Orientation.signs 7 0x2130327070323270703232707031)) = box27688_6_gram42_run0 := by decide +kernel

private theorem box27688_6_gram42_run : box27688_6_gram41_left.bind (run row27688Orientation.signs 7 0x2130327070323270703232707031) = box27688_6_gram42_run0 :=
  box27688_6_gram42_run0_eq

private def box27688_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram42_run0 0 0 1 7 (-43352836386112) false).map Grid.toRows)
private def box27688_6_gram42_left : Option (Grid 12) := box27688_6_gram42_leftRows.map Grid.ofRows
private theorem box27688_6_gram42_left_eq : splitChild? row27688Orientation.signs box27688_6_gram42_run0 0 0 1 7 (-43352836386112) false = box27688_6_gram42_left := by decide +kernel

private def box27688_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram42_run0 0 0 1 7 (-43352836386112) true).map Grid.toRows)
private def box27688_6_gram42_right : Option (Grid 12) := box27688_6_gram42_rightRows.map Grid.ofRows
private theorem box27688_6_gram42_right_eq : splitChild? row27688Orientation.signs box27688_6_gram42_run0 0 0 1 7 (-43352836386112) true = box27688_6_gram42_right := by decide +kernel

private def box27688_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram42_left.bind (run row27688Orientation.signs 18 0x3270a940a0877051403143b9b3755083a47153714371b5a7a1874375a175807375817031))).map Grid.toRows)
private def box27688_6_gram43_run0 : Option (Grid 12) := box27688_6_gram43_run0Rows.map Grid.ofRows
private theorem box27688_6_gram43_run0_eq : (box27688_6_gram42_left.bind (run row27688Orientation.signs 18 0x3270a940a0877051403143b9b3755083a47153714371b5a7a1874375a175807375817031)) = box27688_6_gram43_run0 := by decide +kernel

private theorem box27688_6_gram43_run : box27688_6_gram42_left.bind (run row27688Orientation.signs 18 0x3270a940a0877051403143b9b3755083a47153714371b5a7a1874375a175807375817031) = box27688_6_gram43_run0 :=
  box27688_6_gram43_run0_eq

private def box27688_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram43_run0 0 0 3 7 (36627620393183) false).map Grid.toRows)
private def box27688_6_gram43_left : Option (Grid 12) := box27688_6_gram43_leftRows.map Grid.ofRows
private theorem box27688_6_gram43_left_eq : splitChild? row27688Orientation.signs box27688_6_gram43_run0 0 0 3 7 (36627620393183) false = box27688_6_gram43_left := by decide +kernel

private def box27688_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_6_gram43_run0 0 0 3 7 (36627620393183) true).map Grid.toRows)
private def box27688_6_gram43_right : Option (Grid 12) := box27688_6_gram43_rightRows.map Grid.ofRows
private theorem box27688_6_gram43_right_eq : splitChild? row27688Orientation.signs box27688_6_gram43_run0 0 0 3 7 (36627620393183) true = box27688_6_gram43_right := by decide +kernel

private def box27688_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram43_left.bind (run row27688Orientation.signs 18 0x715275322130321052b6b573b273527321733210217321303210b3752173537132702130))).map Grid.toRows)
private def box27688_6_gram44_run0 : Option (Grid 12) := box27688_6_gram44_run0Rows.map Grid.ofRows
private theorem box27688_6_gram44_run0_eq : (box27688_6_gram43_left.bind (run row27688Orientation.signs 18 0x715275322130321052b6b573b273527321733210217321303210b3752173537132702130)) = box27688_6_gram44_run0 := by decide +kernel

private theorem box27688_6_gram44_run : box27688_6_gram43_left.bind (run row27688Orientation.signs 18 0x715275322130321052b6b573b273527321733210217321303210b3752173537132702130) = box27688_6_gram44_run0 :=
  box27688_6_gram44_run0_eq

def box27688_6_gram44 : Tree 12 := .close 18 0x715275322130321052b6b573b273527321733210217321303210b3752173537132702130
private theorem box27688_6_gram44_checked : box27688_6_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box27688_6_gram44_run (by decide +kernel)

private def box27688_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram43_right.bind (run row27688Orientation.signs 15 0x537273525371321052b675a3b573b2735273217332702130b3a9a3877031))).map Grid.toRows)
private def box27688_6_gram45_run0 : Option (Grid 12) := box27688_6_gram45_run0Rows.map Grid.ofRows
private theorem box27688_6_gram45_run0_eq : (box27688_6_gram43_right.bind (run row27688Orientation.signs 15 0x537273525371321052b675a3b573b2735273217332702130b3a9a3877031)) = box27688_6_gram45_run0 := by decide +kernel

private theorem box27688_6_gram45_run : box27688_6_gram43_right.bind (run row27688Orientation.signs 15 0x537273525371321052b675a3b573b2735273217332702130b3a9a3877031) = box27688_6_gram45_run0 :=
  box27688_6_gram45_run0_eq

def box27688_6_gram45 : Tree 12 := .close 15 0x537273525371321052b675a3b573b2735273217332702130b3a9a3877031
private theorem box27688_6_gram45_checked : box27688_6_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram45_run (by decide +kernel)

def box27688_6_gram43 : Tree 12 := .split 18 0x3270a940a0877051403143b9b3755083a47153714371b5a7a1874375a175807375817031 3 7 (36627620393183) box27688_6_gram44 box27688_6_gram45
private theorem box27688_6_gram43_checked : box27688_6_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram43_run box27688_6_gram43_left_eq box27688_6_gram43_right_eq box27688_6_gram44_checked box27688_6_gram45_checked

private def box27688_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram42_right.bind (run row27688Orientation.signs 24 0xb2655273b5627381b5715371b27121303210b1a7a18752b67185b1758175b265b5735273217375818571b37153717541))).map Grid.toRows)
private def box27688_6_gram46_run0 : Option (Grid 12) := box27688_6_gram46_run0Rows.map Grid.ofRows
private theorem box27688_6_gram46_run0_eq : (box27688_6_gram42_right.bind (run row27688Orientation.signs 24 0xb2655273b5627381b5715371b27121303210b1a7a18752b67185b1758175b265b5735273217375818571b37153717541)) = box27688_6_gram46_run0 := by decide +kernel

private theorem box27688_6_gram46_run : box27688_6_gram42_right.bind (run row27688Orientation.signs 24 0xb2655273b5627381b5715371b27121303210b1a7a18752b67185b1758175b265b5735273217375818571b37153717541) = box27688_6_gram46_run0 :=
  box27688_6_gram46_run0_eq

def box27688_6_gram46 : Tree 12 := .close 24 0xb2655273b5627381b5715371b27121303210b1a7a18752b67185b1758175b265b5735273217375818571b37153717541
private theorem box27688_6_gram46_checked : box27688_6_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram46_run (by decide +kernel)

def box27688_6_gram42 : Tree 12 := .split 7 0x2130327070323270703232707031 1 7 (-43352836386112) box27688_6_gram43 box27688_6_gram46
private theorem box27688_6_gram42_checked : box27688_6_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram42_run box27688_6_gram42_left_eq box27688_6_gram42_right_eq box27688_6_gram43_checked box27688_6_gram46_checked

private def box27688_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram41_right.bind (run row27688Orientation.signs 25 0x52b6b265b573b273527353713270b3a7a3875387b3a573857583b5738571705170315031a38753877385718575a3a3877385))).map Grid.toRows)
private def box27688_6_gram47_run0 : Option (Grid 12) := box27688_6_gram47_run0Rows.map Grid.ofRows
private theorem box27688_6_gram47_run0_eq : (box27688_6_gram41_right.bind (run row27688Orientation.signs 25 0x52b6b265b573b273527353713270b3a7a3875387b3a573857583b5738571705170315031a38753877385718575a3a3877385)) = box27688_6_gram47_run0 := by decide +kernel

private theorem box27688_6_gram47_run : box27688_6_gram41_right.bind (run row27688Orientation.signs 25 0x52b6b265b573b273527353713270b3a7a3875387b3a573857583b5738571705170315031a38753877385718575a3a3877385) = box27688_6_gram47_run0 :=
  box27688_6_gram47_run0_eq

def box27688_6_gram47 : Tree 12 := .close 25 0x52b6b265b573b273527353713270b3a7a3875387b3a573857583b5738571705170315031a38753877385718575a3a3877385
private theorem box27688_6_gram47_checked : box27688_6_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram47_run (by decide +kernel)

def box27688_6_gram41 : Tree 12 := .split 4 0xb1a7a187b1747541 3 7 (53191132700388) box27688_6_gram42 box27688_6_gram47
private theorem box27688_6_gram41_checked : box27688_6_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram41_run box27688_6_gram41_left_eq box27688_6_gram41_right_eq box27688_6_gram42_checked box27688_6_gram47_checked

def box27688_6_gram17 : Tree 12 := .split 0 0x0 1 7 (-66641564686245) box27688_6_gram18 box27688_6_gram41
private theorem box27688_6_gram17_checked : box27688_6_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_6_gram17_run box27688_6_gram17_left_eq box27688_6_gram17_right_eq box27688_6_gram18_checked box27688_6_gram41_checked

private def box27688_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_6_gram16_right.bind (run row27688Orientation.signs 7 0x75a375837541713073a8a3877083))).map Grid.toRows)
private def box27688_6_gram48_run0 : Option (Grid 12) := box27688_6_gram48_run0Rows.map Grid.ofRows
private theorem box27688_6_gram48_run0_eq : (box27688_6_gram16_right.bind (run row27688Orientation.signs 7 0x75a375837541713073a8a3877083)) = box27688_6_gram48_run0 := by decide +kernel

private theorem box27688_6_gram48_run : box27688_6_gram16_right.bind (run row27688Orientation.signs 7 0x75a375837541713073a8a3877083) = box27688_6_gram48_run0 :=
  box27688_6_gram48_run0_eq

def box27688_6_gram48 : Tree 12 := .close 7 0x75a375837541713073a8a3877083
private theorem box27688_6_gram48_checked : box27688_6_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_6_gram48_run (by decide +kernel)

def box27688_6_gram16 : Tree 12 := .split 6 0x805150838051508380517541 3 7 (97564173193809) box27688_6_gram17 box27688_6_gram48
private theorem box27688_6_gram16_checked : box27688_6_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_6_gram16_run box27688_6_gram16_left_eq box27688_6_gram16_right_eq box27688_6_gram17_checked box27688_6_gram48_checked

def box27688_6_gram0 : Tree 12 := .split 8 0x76b273a8b276438597b4508476b25481 1 7 (-113219021286511) box27688_6_gram1 box27688_6_gram16
private theorem box27688_6_gram0_checked : box27688_6_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_6_start = true :=
  Tree.checkToFrom_split_eq box27688_6_gram0_run box27688_6_gram0_left_eq box27688_6_gram0_right_eq box27688_6_gram1_checked box27688_6_gram16_checked

def box27688_6 : CoherenceTree 12 := .box box27688_6_gram0

theorem box27688_6_checked : box27688_6.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27688_6_gram0)
    box27688_6_start_eq box27688_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
