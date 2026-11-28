module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1795_left.bind (run row27686Orientation.signs 14 0x32107321213032102130321021303210713021309174327170417531))).map Grid.toRows)
private def box27686_27_gram1796_run0 : Option (Grid 12) := box27686_27_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1796_run0_eq : (box27686_27_gram1795_left.bind (run row27686Orientation.signs 14 0x32107321213032102130321021303210713021309174327170417531)) = box27686_27_gram1796_run0 := by decide +kernel

private theorem box27686_27_gram1796_run : box27686_27_gram1795_left.bind (run row27686Orientation.signs 14 0x32107321213032102130321021303210713021309174327170417531) = box27686_27_gram1796_run0 :=
  box27686_27_gram1796_run0_eq

private def box27686_27_gram1796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1796_run0 0 0 1 10 (163777510561230) false).map Grid.toRows)
private def box27686_27_gram1796_left : Option (Grid 12) := box27686_27_gram1796_leftRows.map Grid.ofRows
private theorem box27686_27_gram1796_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1796_run0 0 0 1 10 (163777510561230) false = box27686_27_gram1796_left := by decide +kernel

private def box27686_27_gram1796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1796_run0 0 0 1 10 (163777510561230) true).map Grid.toRows)
private def box27686_27_gram1796_right : Option (Grid 12) := box27686_27_gram1796_rightRows.map Grid.ofRows
private theorem box27686_27_gram1796_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1796_run0 0 0 1 10 (163777510561230) true = box27686_27_gram1796_right := by decide +kernel

private theorem box27686_27_gram1797_run : box27686_27_gram1796_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1796_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1796_left

private def box27686_27_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1796_left 0 0 3 7 (62790495041058) false).map Grid.toRows)
private def box27686_27_gram1797_left : Option (Grid 12) := box27686_27_gram1797_leftRows.map Grid.ofRows
private theorem box27686_27_gram1797_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1796_left 0 0 3 7 (62790495041058) false = box27686_27_gram1797_left := by decide +kernel

private def box27686_27_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1796_left 0 0 3 7 (62790495041058) true).map Grid.toRows)
private def box27686_27_gram1797_right : Option (Grid 12) := box27686_27_gram1797_rightRows.map Grid.ofRows
private theorem box27686_27_gram1797_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1796_left 0 0 3 7 (62790495041058) true = box27686_27_gram1797_right := by decide +kernel

private theorem box27686_27_gram1798_run : box27686_27_gram1797_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1797_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1797_left

private def box27686_27_gram1798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1797_left 0 0 1 7 (-147882486664619) false).map Grid.toRows)
private def box27686_27_gram1798_left : Option (Grid 12) := box27686_27_gram1798_leftRows.map Grid.ofRows
private theorem box27686_27_gram1798_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1797_left 0 0 1 7 (-147882486664619) false = box27686_27_gram1798_left := by decide +kernel

private def box27686_27_gram1798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1797_left 0 0 1 7 (-147882486664619) true).map Grid.toRows)
private def box27686_27_gram1798_right : Option (Grid 12) := box27686_27_gram1798_rightRows.map Grid.ofRows
private theorem box27686_27_gram1798_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1797_left 0 0 1 7 (-147882486664619) true = box27686_27_gram1798_right := by decide +kernel

private def box27686_27_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1798_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_27_gram1799_run0 : Option (Grid 12) := box27686_27_gram1799_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1799_run0_eq : (box27686_27_gram1798_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_27_gram1799_run0 := by decide +kernel

private theorem box27686_27_gram1799_run : box27686_27_gram1798_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_27_gram1799_run0 :=
  box27686_27_gram1799_run0_eq

def box27686_27_gram1799 : Tree 12 := .close 1 0x3271
private theorem box27686_27_gram1799_checked : box27686_27_gram1799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1798_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1799_run (by decide +kernel)

private def box27686_27_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1798_right.bind (run row27686Orientation.signs 8 0x43515471a97475a1a471437197417031))).map Grid.toRows)
private def box27686_27_gram1800_run0 : Option (Grid 12) := box27686_27_gram1800_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1800_run0_eq : (box27686_27_gram1798_right.bind (run row27686Orientation.signs 8 0x43515471a97475a1a471437197417031)) = box27686_27_gram1800_run0 := by decide +kernel

private theorem box27686_27_gram1800_run : box27686_27_gram1798_right.bind (run row27686Orientation.signs 8 0x43515471a97475a1a471437197417031) = box27686_27_gram1800_run0 :=
  box27686_27_gram1800_run0_eq

private def box27686_27_gram1800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1800_run0 0 0 1 10 (141186272924059) false).map Grid.toRows)
private def box27686_27_gram1800_left : Option (Grid 12) := box27686_27_gram1800_leftRows.map Grid.ofRows
private theorem box27686_27_gram1800_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1800_run0 0 0 1 10 (141186272924059) false = box27686_27_gram1800_left := by decide +kernel

private def box27686_27_gram1800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1800_run0 0 0 1 10 (141186272924059) true).map Grid.toRows)
private def box27686_27_gram1800_right : Option (Grid 12) := box27686_27_gram1800_rightRows.map Grid.ofRows
private theorem box27686_27_gram1800_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1800_run0 0 0 1 10 (141186272924059) true = box27686_27_gram1800_right := by decide +kernel

private def box27686_27_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1800_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471))).map Grid.toRows)
private def box27686_27_gram1801_run0 : Option (Grid 12) := box27686_27_gram1801_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1801_run0_eq : (box27686_27_gram1800_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471)) = box27686_27_gram1801_run0 := by decide +kernel

private theorem box27686_27_gram1801_run : box27686_27_gram1800_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471) = box27686_27_gram1801_run0 :=
  box27686_27_gram1801_run0_eq

private def box27686_27_gram1801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1801_run0 0 0 3 7 (41660663677447) false).map Grid.toRows)
private def box27686_27_gram1801_left : Option (Grid 12) := box27686_27_gram1801_leftRows.map Grid.ofRows
private theorem box27686_27_gram1801_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1801_run0 0 0 3 7 (41660663677447) false = box27686_27_gram1801_left := by decide +kernel

private def box27686_27_gram1801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1801_run0 0 0 3 7 (41660663677447) true).map Grid.toRows)
private def box27686_27_gram1801_right : Option (Grid 12) := box27686_27_gram1801_rightRows.map Grid.ofRows
private theorem box27686_27_gram1801_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1801_run0 0 0 3 7 (41660663677447) true = box27686_27_gram1801_right := by decide +kernel

private def box27686_27_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1801_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_27_gram1802_run0 : Option (Grid 12) := box27686_27_gram1802_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1802_run0_eq : (box27686_27_gram1801_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_27_gram1802_run0 := by decide +kernel

private theorem box27686_27_gram1802_run : box27686_27_gram1801_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_27_gram1802_run0 :=
  box27686_27_gram1802_run0_eq

private def box27686_27_gram1802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1802_run0 0 0 1 7 (-132802128525201) false).map Grid.toRows)
private def box27686_27_gram1802_left : Option (Grid 12) := box27686_27_gram1802_leftRows.map Grid.ofRows
private theorem box27686_27_gram1802_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1802_run0 0 0 1 7 (-132802128525201) false = box27686_27_gram1802_left := by decide +kernel

private def box27686_27_gram1802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1802_run0 0 0 1 7 (-132802128525201) true).map Grid.toRows)
private def box27686_27_gram1802_right : Option (Grid 12) := box27686_27_gram1802_rightRows.map Grid.ofRows
private theorem box27686_27_gram1802_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1802_run0 0 0 1 7 (-132802128525201) true = box27686_27_gram1802_right := by decide +kernel

private def box27686_27_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1802_left.bind (run row27686Orientation.signs 32 0x439040a990a4a98390734351a341a4909870a9409740a37587a375a380a3a983a073907354715371a341403198709740a375807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_27_gram1803_run0 : Option (Grid 12) := box27686_27_gram1803_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1803_run0_eq : (box27686_27_gram1802_left.bind (run row27686Orientation.signs 32 0x439040a990a4a98390734351a341a4909870a9409740a37587a375a380a3a983a073907354715371a341403198709740a375807375a1a4715371437175317031)) = box27686_27_gram1803_run0 := by decide +kernel

private theorem box27686_27_gram1803_run : box27686_27_gram1802_left.bind (run row27686Orientation.signs 32 0x439040a990a4a98390734351a341a4909870a9409740a37587a375a380a3a983a073907354715371a341403198709740a375807375a1a4715371437175317031) = box27686_27_gram1803_run0 :=
  box27686_27_gram1803_run0_eq

def box27686_27_gram1803 : Tree 12 := .close 32 0x439040a990a4a98390734351a341a4909870a9409740a37587a375a380a3a983a073907354715371a341403198709740a375807375a1a4715371437175317031
private theorem box27686_27_gram1803_checked : box27686_27_gram1803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1802_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1803_run (by decide +kernel)

private def box27686_27_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1802_right.bind (run row27686Orientation.signs 12 0x9073a9409740a07370515041403175a154a1a47143717031))).map Grid.toRows)
private def box27686_27_gram1804_run0 : Option (Grid 12) := box27686_27_gram1804_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1804_run0_eq : (box27686_27_gram1802_right.bind (run row27686Orientation.signs 12 0x9073a9409740a07370515041403175a154a1a47143717031)) = box27686_27_gram1804_run0 := by decide +kernel

private theorem box27686_27_gram1804_run : box27686_27_gram1802_right.bind (run row27686Orientation.signs 12 0x9073a9409740a07370515041403175a154a1a47143717031) = box27686_27_gram1804_run0 :=
  box27686_27_gram1804_run0_eq

private def box27686_27_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1804_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram1804_left : Option (Grid 12) := box27686_27_gram1804_leftRows.map Grid.ofRows
private theorem box27686_27_gram1804_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1804_run0 0 0 1 10 (129890654105473) false = box27686_27_gram1804_left := by decide +kernel

private def box27686_27_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1804_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram1804_right : Option (Grid 12) := box27686_27_gram1804_rightRows.map Grid.ofRows
private theorem box27686_27_gram1804_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1804_run0 0 0 1 10 (129890654105473) true = box27686_27_gram1804_right := by decide +kernel

private def box27686_27_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1804_left.bind (run row27686Orientation.signs 10 0xa983a3419870a94087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_27_gram1805_run0 : Option (Grid 12) := box27686_27_gram1805_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1805_run0_eq : (box27686_27_gram1804_left.bind (run row27686Orientation.signs 10 0xa983a3419870a94087a380a3a073a471a051a341)) = box27686_27_gram1805_run0 := by decide +kernel

private theorem box27686_27_gram1805_run : box27686_27_gram1804_left.bind (run row27686Orientation.signs 10 0xa983a3419870a94087a380a3a073a471a051a341) = box27686_27_gram1805_run0 :=
  box27686_27_gram1805_run0_eq

def box27686_27_gram1805 : Tree 12 := .close 10 0xa983a3419870a94087a380a3a073a471a051a341
private theorem box27686_27_gram1805_checked : box27686_27_gram1805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1804_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1805_run (by decide +kernel)

private def box27686_27_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1804_right.bind (run row27686Orientation.signs 19 0xa09490a3a983a34198a0a490a94098408493a983a0738073a34184a798a387a3a471a051a341))).map Grid.toRows)
private def box27686_27_gram1806_run0 : Option (Grid 12) := box27686_27_gram1806_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1806_run0_eq : (box27686_27_gram1804_right.bind (run row27686Orientation.signs 19 0xa09490a3a983a34198a0a490a94098408493a983a0738073a34184a798a387a3a471a051a341)) = box27686_27_gram1806_run0 := by decide +kernel

private theorem box27686_27_gram1806_run : box27686_27_gram1804_right.bind (run row27686Orientation.signs 19 0xa09490a3a983a34198a0a490a94098408493a983a0738073a34184a798a387a3a471a051a341) = box27686_27_gram1806_run0 :=
  box27686_27_gram1806_run0_eq

def box27686_27_gram1806 : Tree 12 := .close 19 0xa09490a3a983a34198a0a490a94098408493a983a0738073a34184a798a387a3a471a051a341
private theorem box27686_27_gram1806_checked : box27686_27_gram1806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1804_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1806_run (by decide +kernel)

def box27686_27_gram1804 : Tree 12 := .split 12 0x9073a9409740a07370515041403175a154a1a47143717031 1 10 (129890654105473) box27686_27_gram1805 box27686_27_gram1806
private theorem box27686_27_gram1804_checked : box27686_27_gram1804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1802_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1804_run box27686_27_gram1804_left_eq box27686_27_gram1804_right_eq box27686_27_gram1805_checked box27686_27_gram1806_checked

def box27686_27_gram1802 : Tree 12 := .split 1 0x87a3 1 7 (-132802128525201) box27686_27_gram1803 box27686_27_gram1804
private theorem box27686_27_gram1802_checked : box27686_27_gram1802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1801_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1802_run box27686_27_gram1802_left_eq box27686_27_gram1802_right_eq box27686_27_gram1803_checked box27686_27_gram1804_checked

private def box27686_27_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1801_right.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132703252a1a471547143714351a34170314031a6215321987097402130321061a5a37587a375a3a27380737132703252a154714351a621532121303210a37587a375a3a273617352a15471a34140315321213063203210a37575a3a27352a14351a3415321602121303210a375a273527391732173547153714371327175317031))).map Grid.toRows)
private def box27686_27_gram1807_run0 : Option (Grid 12) := box27686_27_gram1807_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1807_run0_eq : (box27686_27_gram1801_right.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132703252a1a471547143714351a34170314031a6215321987097402130321061a5a37587a375a3a27380737132703252a154714351a621532121303210a37587a375a3a273617352a15471a34140315321213063203210a37575a3a27352a14351a3415321602121303210a375a273527391732173547153714371327175317031)) = box27686_27_gram1807_run0 := by decide +kernel

private def box27686_27_gram1807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1807_run0.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132703252a1a471547143714351a34170314031a6215321987097402130321061a5a37587a375a3a27380737132703252a154714351a621532121303210a37587a3))).map Grid.toRows)
private def box27686_27_gram1807_run32 : Option (Grid 12) := box27686_27_gram1807_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1807_run32_eq : (box27686_27_gram1807_run0.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132703252a1a471547143714351a34170314031a6215321987097402130321061a5a37587a375a3a27380737132703252a154714351a621532121303210a37587a3)) = box27686_27_gram1807_run32 := by decide +kernel

private def box27686_27_gram1807_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1807_run32.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132))).map Grid.toRows)
private def box27686_27_gram1807_run64 : Option (Grid 12) := box27686_27_gram1807_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1807_run64_eq : (box27686_27_gram1807_run32.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132)) = box27686_27_gram1807_run64 := by decide +kernel

private def box27686_27_gram1807_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1807_run64.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a375))).map Grid.toRows)
private def box27686_27_gram1807_run96 : Option (Grid 12) := box27686_27_gram1807_run96Rows.map Grid.ofRows
private theorem box27686_27_gram1807_run96_eq : (box27686_27_gram1807_run64.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a375)) = box27686_27_gram1807_run96 := by decide +kernel

private def box27686_27_gram1807_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1807_run96.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a62163215321))).map Grid.toRows)
private def box27686_27_gram1807_run128 : Option (Grid 12) := box27686_27_gram1807_run128Rows.map Grid.ofRows
private theorem box27686_27_gram1807_run128_eq : (box27686_27_gram1807_run96.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a62163215321)) = box27686_27_gram1807_run128 := by decide +kernel

private def box27686_27_gram1807_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1807_run128.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a341))).map Grid.toRows)
private def box27686_27_gram1807_run160 : Option (Grid 12) := box27686_27_gram1807_run160Rows.map Grid.ofRows
private theorem box27686_27_gram1807_run160_eq : (box27686_27_gram1807_run128.bind (run row27686Orientation.signs 32 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a341)) = box27686_27_gram1807_run160 := by decide +kernel

private def box27686_27_gram1807_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1807_run160.bind (run row27686Orientation.signs 14 0xa763a6537682a38273826382873282618621632187a086b963a996b8))).map Grid.toRows)
private def box27686_27_gram1807_run192 : Option (Grid 12) := box27686_27_gram1807_run192Rows.map Grid.ofRows
private theorem box27686_27_gram1807_run192_eq : (box27686_27_gram1807_run160.bind (run row27686Orientation.signs 14 0xa763a6537682a38273826382873282618621632187a086b963a996b8)) = box27686_27_gram1807_run192 := by decide +kernel

private theorem box27686_27_gram1807_run : box27686_27_gram1801_right.bind (run row27686Orientation.signs 206 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132703252a1a471547143714351a34170314031a6215321987097402130321061a5a37587a375a3a27380737132703252a154714351a621532121303210a37587a375a3a273617352a15471a34140315321213063203210a37575a3a27352a14351a3415321602121303210a375a273527391732173547153714371327175317031) = box27686_27_gram1807_run192 :=
  run_from_eq row27686Orientation.signs 32 174 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132703252a1a471547143714351a34170314031a6215321987097402130321061a5a37587a375a3a27380737132703252a154714351a621532121303210a37587a375a3a273617352a15471a34140315321213063203210a37575a3a27352a14351a3415321602121303210a375a273527391732173547153714371327175317031 box27686_27_gram1807_run0_eq (run_from_eq row27686Orientation.signs 32 142 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132703252a1a471547143714351a34170314031a6215321987097402130321061a5a37587a375a3a27380737132703252a154714351a621532121303210a37587a3 box27686_27_gram1807_run32_eq (run_from_eq row27686Orientation.signs 32 110 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132 box27686_27_gram1807_run64_eq (run_from_eq row27686Orientation.signs 32 78 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a375 box27686_27_gram1807_run96_eq (run_from_eq row27686Orientation.signs 32 46 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a62163215321 box27686_27_gram1807_run128_eq (run_from_eq row27686Orientation.signs 32 14 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a341 box27686_27_gram1807_run160_eq (box27686_27_gram1807_run192_eq))))))

def box27686_27_gram1807 : Tree 12 := .close 206 0xa763a6537682a38273826382873282618621632187a086b963a996b898b661a5a37575a3a98398739673a273827380737632a341a62186216321532187a09740213086b996b861a5a37575a398739673a2738273807376324351a34170314031a6218621632187a09740321086b961a5a37575a3819398739673a2738273807376327132703254a152a1a47143714351a34170314031a6216321532198a0a4909870a94097402130321061a5a37587a375a3a983a2737132703254a152a1a47143714351a34170314031a6215321a490987097402130321061a5a37587a375a3a983a273a0738073713254a152a1a47143714351a34170314031a6215321a4909870a94097402130321061a5a37587a375a3a983a273a07380737132703252a1a471547143714351a34170314031a6215321987097402130321061a5a37587a375a3a27380737132703252a154714351a621532121303210a37587a375a3a273617352a15471a34140315321213063203210a37575a3a27352a14351a3415321602121303210a375a273527391732173547153714371327175317031
private theorem box27686_27_gram1807_checked : box27686_27_gram1807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1801_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1807_run (by decide +kernel)

def box27686_27_gram1801 : Tree 12 := .split 8 0x40314351a051a341507375a154a1a471 3 7 (41660663677447) box27686_27_gram1802 box27686_27_gram1807
private theorem box27686_27_gram1801_checked : box27686_27_gram1801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1800_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1801_run box27686_27_gram1801_left_eq box27686_27_gram1801_right_eq box27686_27_gram1802_checked box27686_27_gram1807_checked

private def box27686_27_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1800_right.bind (run row27686Orientation.signs 3 0x75a3a341a471))).map Grid.toRows)
private def box27686_27_gram1808_run0 : Option (Grid 12) := box27686_27_gram1808_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1808_run0_eq : (box27686_27_gram1800_right.bind (run row27686Orientation.signs 3 0x75a3a341a471)) = box27686_27_gram1808_run0 := by decide +kernel

private theorem box27686_27_gram1808_run : box27686_27_gram1800_right.bind (run row27686Orientation.signs 3 0x75a3a341a471) = box27686_27_gram1808_run0 :=
  box27686_27_gram1808_run0_eq

private def box27686_27_gram1808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1808_run0 0 0 3 7 (40077448099097) false).map Grid.toRows)
private def box27686_27_gram1808_left : Option (Grid 12) := box27686_27_gram1808_leftRows.map Grid.ofRows
private theorem box27686_27_gram1808_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1808_run0 0 0 3 7 (40077448099097) false = box27686_27_gram1808_left := by decide +kernel

private def box27686_27_gram1808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1808_run0 0 0 3 7 (40077448099097) true).map Grid.toRows)
private def box27686_27_gram1808_right : Option (Grid 12) := box27686_27_gram1808_rightRows.map Grid.ofRows
private theorem box27686_27_gram1808_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1808_run0 0 0 3 7 (40077448099097) true = box27686_27_gram1808_right := by decide +kernel

private theorem box27686_27_gram1809_run : box27686_27_gram1808_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1808_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1808_left

private def box27686_27_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1808_left 0 0 1 7 (-132802128525201) false).map Grid.toRows)
private def box27686_27_gram1809_left : Option (Grid 12) := box27686_27_gram1809_leftRows.map Grid.ofRows
private theorem box27686_27_gram1809_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1808_left 0 0 1 7 (-132802128525201) false = box27686_27_gram1809_left := by decide +kernel

private def box27686_27_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1808_left 0 0 1 7 (-132802128525201) true).map Grid.toRows)
private def box27686_27_gram1809_right : Option (Grid 12) := box27686_27_gram1809_rightRows.map Grid.ofRows
private theorem box27686_27_gram1809_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1808_left 0 0 1 7 (-132802128525201) true = box27686_27_gram1809_right := by decide +kernel

private def box27686_27_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1809_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_27_gram1810_run0 : Option (Grid 12) := box27686_27_gram1810_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1810_run0_eq : (box27686_27_gram1809_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_27_gram1810_run0 := by decide +kernel

private theorem box27686_27_gram1810_run : box27686_27_gram1809_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_27_gram1810_run0 :=
  box27686_27_gram1810_run0_eq

def box27686_27_gram1810 : Tree 12 := .close 2 0x71a57531
private theorem box27686_27_gram1810_checked : box27686_27_gram1810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1809_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1810_run (by decide +kernel)

private def box27686_27_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1809_right.bind (run row27686Orientation.signs 25 0x984084a7879384934351974098a39073807354717051a940974087a375a3a0737051a3414031507375a1a471537143717031))).map Grid.toRows)
private def box27686_27_gram1811_run0 : Option (Grid 12) := box27686_27_gram1811_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1811_run0_eq : (box27686_27_gram1809_right.bind (run row27686Orientation.signs 25 0x984084a7879384934351974098a39073807354717051a940974087a375a3a0737051a3414031507375a1a471537143717031)) = box27686_27_gram1811_run0 := by decide +kernel

private theorem box27686_27_gram1811_run : box27686_27_gram1809_right.bind (run row27686Orientation.signs 25 0x984084a7879384934351974098a39073807354717051a940974087a375a3a0737051a3414031507375a1a471537143717031) = box27686_27_gram1811_run0 :=
  box27686_27_gram1811_run0_eq

private def box27686_27_gram1811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1811_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram1811_left : Option (Grid 12) := box27686_27_gram1811_leftRows.map Grid.ofRows
private theorem box27686_27_gram1811_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1811_run0 0 0 1 10 (152481891742644) false = box27686_27_gram1811_left := by decide +kernel

private def box27686_27_gram1811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1811_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram1811_right : Option (Grid 12) := box27686_27_gram1811_rightRows.map Grid.ofRows
private theorem box27686_27_gram1811_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1811_run0 0 0 1 10 (152481891742644) true = box27686_27_gram1811_right := by decide +kernel

private def box27686_27_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1811_left.bind (run row27686Orientation.signs 13 0x8793974087a370a3a34140319073435170a354a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1812_run0 : Option (Grid 12) := box27686_27_gram1812_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1812_run0_eq : (box27686_27_gram1811_left.bind (run row27686Orientation.signs 13 0x8793974087a370a3a34140319073435170a354a1a471a051a341)) = box27686_27_gram1812_run0 := by decide +kernel

private theorem box27686_27_gram1812_run : box27686_27_gram1811_left.bind (run row27686Orientation.signs 13 0x8793974087a370a3a34140319073435170a354a1a471a051a341) = box27686_27_gram1812_run0 :=
  box27686_27_gram1812_run0_eq

private def box27686_27_gram1812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1812_run0 0 0 3 7 (30304140206466) false).map Grid.toRows)
private def box27686_27_gram1812_left : Option (Grid 12) := box27686_27_gram1812_leftRows.map Grid.ofRows
private theorem box27686_27_gram1812_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1812_run0 0 0 3 7 (30304140206466) false = box27686_27_gram1812_left := by decide +kernel

private def box27686_27_gram1812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1812_run0 0 0 3 7 (30304140206466) true).map Grid.toRows)
private def box27686_27_gram1812_right : Option (Grid 12) := box27686_27_gram1812_rightRows.map Grid.ofRows
private theorem box27686_27_gram1812_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1812_run0 0 0 3 7 (30304140206466) true = box27686_27_gram1812_right := by decide +kernel

private def box27686_27_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1812_left.bind (run row27686Orientation.signs 32 0xa152a251213052b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a875a38793ba83a983b783a27390735371a34132a0a490a9409740b3a9b39887a38793a9839873a273a3414031a940974087a3a073907343717031))).map Grid.toRows)
private def box27686_27_gram1813_run0 : Option (Grid 12) := box27686_27_gram1813_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1813_run0_eq : (box27686_27_gram1812_left.bind (run row27686Orientation.signs 32 0xa152a251213052b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a875a38793ba83a983b783a27390735371a34132a0a490a9409740b3a9b39887a38793a9839873a273a3414031a940974087a3a073907343717031)) = box27686_27_gram1813_run0 := by decide +kernel

private def box27686_27_gram1813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1813_run0.bind (run row27686Orientation.signs 13 0xa152a251213052b6b265b2a3ba73b573a27352735371a34132a0))).map Grid.toRows)
private def box27686_27_gram1813_run32 : Option (Grid 12) := box27686_27_gram1813_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1813_run32_eq : (box27686_27_gram1813_run0.bind (run row27686Orientation.signs 13 0xa152a251213052b6b265b2a3ba73b573a27352735371a34132a0)) = box27686_27_gram1813_run32 := by decide +kernel

private theorem box27686_27_gram1813_run : box27686_27_gram1812_left.bind (run row27686Orientation.signs 45 0xa152a251213052b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a875a38793ba83a983b783a27390735371a34132a0a490a9409740b3a9b39887a38793a9839873a273a3414031a940974087a3a073907343717031) = box27686_27_gram1813_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa152a251213052b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a875a38793ba83a983b783a27390735371a34132a0a490a9409740b3a9b39887a38793a9839873a273a3414031a940974087a3a073907343717031 box27686_27_gram1813_run0_eq (box27686_27_gram1813_run32_eq)

def box27686_27_gram1813 : Tree 12 := .close 45 0xa152a251213052b6b265b2a3ba73b573a27352735371a34132a0a490b3a9b7a875a38793ba83a983b783a27390735371a34132a0a490a9409740b3a9b39887a38793a9839873a273a3414031a940974087a3a073907343717031
private theorem box27686_27_gram1813_checked : box27686_27_gram1813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1812_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1813_run (by decide +kernel)

private def box27686_27_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1812_right.bind (run row27686Orientation.signs 9 0x753173a871a5a37575a38793987353717531))).map Grid.toRows)
private def box27686_27_gram1814_run0 : Option (Grid 12) := box27686_27_gram1814_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1814_run0_eq : (box27686_27_gram1812_right.bind (run row27686Orientation.signs 9 0x753173a871a5a37575a38793987353717531)) = box27686_27_gram1814_run0 := by decide +kernel

private theorem box27686_27_gram1814_run : box27686_27_gram1812_right.bind (run row27686Orientation.signs 9 0x753173a871a5a37575a38793987353717531) = box27686_27_gram1814_run0 :=
  box27686_27_gram1814_run0_eq

def box27686_27_gram1814 : Tree 12 := .close 9 0x753173a871a5a37575a38793987353717531
private theorem box27686_27_gram1814_checked : box27686_27_gram1814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1812_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1814_run (by decide +kernel)

def box27686_27_gram1812 : Tree 12 := .split 13 0x8793974087a370a3a34140319073435170a354a1a471a051a341 3 7 (30304140206466) box27686_27_gram1813 box27686_27_gram1814
private theorem box27686_27_gram1812_checked : box27686_27_gram1812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1811_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1812_run box27686_27_gram1812_left_eq box27686_27_gram1812_right_eq box27686_27_gram1813_checked box27686_27_gram1814_checked

private def box27686_27_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1811_right.bind (run row27686Orientation.signs 32 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a675437587a375a392a387938193ba83b7839873a2739273527391732173a0739073a65363525471537173515431703132a0a94097406320b39887a375a387939873a273527353717351605170315031403132a09740437587a375a370a38793a983a273a0739073547153717351a341403132a0437575a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1815_run0 : Option (Grid 12) := box27686_27_gram1815_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1815_run0_eq : (box27686_27_gram1811_right.bind (run row27686Orientation.signs 32 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a675437587a375a392a387938193ba83b7839873a2739273527391732173a0739073a65363525471537173515431703132a0a94097406320b39887a375a387939873a273527353717351605170315031403132a09740437587a375a370a38793a983a273a0739073547153717351a341403132a0437575a3a273a07354a1a471a051a341)) = box27686_27_gram1815_run0 := by decide +kernel

private def box27686_27_gram1815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1815_run0.bind (run row27686Orientation.signs 32 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a675437587a375a392a387938193ba83b7839873a2739273527391732173a0739073a65363525471537173515431703132a0a94097406320b39887a375a387939873a273))).map Grid.toRows)
private def box27686_27_gram1815_run32 : Option (Grid 12) := box27686_27_gram1815_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1815_run32_eq : (box27686_27_gram1815_run0.bind (run row27686Orientation.signs 32 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a675437587a375a392a387938193ba83b7839873a2739273527391732173a0739073a65363525471537173515431703132a0a94097406320b39887a375a387939873a273)) = box27686_27_gram1815_run32 := by decide +kernel

private def box27686_27_gram1815_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1815_run32.bind (run row27686Orientation.signs 32 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a6754375))).map Grid.toRows)
private def box27686_27_gram1815_run64 : Option (Grid 12) := box27686_27_gram1815_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1815_run64_eq : (box27686_27_gram1815_run32.bind (run row27686Orientation.signs 32 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a6754375)) = box27686_27_gram1815_run64 := by decide +kernel

private def box27686_27_gram1815_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1815_run64.bind (run row27686Orientation.signs 23 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940))).map Grid.toRows)
private def box27686_27_gram1815_run96 : Option (Grid 12) := box27686_27_gram1815_run96Rows.map Grid.ofRows
private theorem box27686_27_gram1815_run96_eq : (box27686_27_gram1815_run64.bind (run row27686Orientation.signs 23 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940)) = box27686_27_gram1815_run96 := by decide +kernel

private theorem box27686_27_gram1815_run : box27686_27_gram1811_right.bind (run row27686Orientation.signs 119 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a675437587a375a392a387938193ba83b7839873a2739273527391732173a0739073a65363525471537173515431703132a0a94097406320b39887a375a387939873a273527353717351605170315031403132a09740437587a375a370a38793a983a273a0739073547153717351a341403132a0437575a3a273a07354a1a471a051a341) = box27686_27_gram1815_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a675437587a375a392a387938193ba83b7839873a2739273527391732173a0739073a65363525471537173515431703132a0a94097406320b39887a375a387939873a273527353717351605170315031403132a09740437587a375a370a38793a983a273a0739073547153717351a341403132a0437575a3a273a07354a1a471a051a341 box27686_27_gram1815_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a675437587a375a392a387938193ba83b7839873a2739273527391732173a0739073a65363525471537173515431703132a0a94097406320b39887a375a387939873a273 box27686_27_gram1815_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a6754375 box27686_27_gram1815_run64_eq (box27686_27_gram1815_run96_eq)))

def box27686_27_gram1815 : Tree 12 := .close 119 0x632132a063a9a9b896b898b661a5a695ba6598739673b5739573a27321737653b792a62186217621632132a0a940974086b9b7a8b39895b661a5ba65b26587a398739673b573a2739273827352732173907376536352735170314031a621632132a09740b7a8b39861a5a675437587a375a392a387938193ba83b7839873a2739273527391732173a0739073a65363525471537173515431703132a0a94097406320b39887a375a387939873a273527353717351605170315031403132a09740437587a375a370a38793a983a273a0739073547153717351a341403132a0437575a3a273a07354a1a471a051a341
private theorem box27686_27_gram1815_checked : box27686_27_gram1815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1811_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1815_run (by decide +kernel)

def box27686_27_gram1811 : Tree 12 := .split 25 0x984084a7879384934351974098a39073807354717051a940974087a375a3a0737051a3414031507375a1a471537143717031 1 10 (152481891742644) box27686_27_gram1812 box27686_27_gram1815
private theorem box27686_27_gram1811_checked : box27686_27_gram1811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1809_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1811_run box27686_27_gram1811_left_eq box27686_27_gram1811_right_eq box27686_27_gram1812_checked box27686_27_gram1815_checked

def box27686_27_gram1809 : Tree 12 := .split 0 0x0 1 7 (-132802128525201) box27686_27_gram1810 box27686_27_gram1811
private theorem box27686_27_gram1809_checked : box27686_27_gram1809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1808_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1809_run box27686_27_gram1809_left_eq box27686_27_gram1809_right_eq box27686_27_gram1810_checked box27686_27_gram1811_checked

private def box27686_27_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1808_right.bind (run row27686Orientation.signs 7 0x31a773a571a5a37575a353717531))).map Grid.toRows)
private def box27686_27_gram1816_run0 : Option (Grid 12) := box27686_27_gram1816_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1816_run0_eq : (box27686_27_gram1808_right.bind (run row27686Orientation.signs 7 0x31a773a571a5a37575a353717531)) = box27686_27_gram1816_run0 := by decide +kernel

private theorem box27686_27_gram1816_run : box27686_27_gram1808_right.bind (run row27686Orientation.signs 7 0x31a773a571a5a37575a353717531) = box27686_27_gram1816_run0 :=
  box27686_27_gram1816_run0_eq

def box27686_27_gram1816 : Tree 12 := .close 7 0x31a773a571a5a37575a353717531
private theorem box27686_27_gram1816_checked : box27686_27_gram1816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1808_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1816_run (by decide +kernel)

def box27686_27_gram1808 : Tree 12 := .split 3 0x75a3a341a471 3 7 (40077448099097) box27686_27_gram1809 box27686_27_gram1816
private theorem box27686_27_gram1808_checked : box27686_27_gram1808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1800_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1808_run box27686_27_gram1808_left_eq box27686_27_gram1808_right_eq box27686_27_gram1809_checked box27686_27_gram1816_checked

def box27686_27_gram1800 : Tree 12 := .split 8 0x43515471a97475a1a471437197417031 1 10 (141186272924059) box27686_27_gram1801 box27686_27_gram1808
private theorem box27686_27_gram1800_checked : box27686_27_gram1800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1798_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1800_run box27686_27_gram1800_left_eq box27686_27_gram1800_right_eq box27686_27_gram1801_checked box27686_27_gram1808_checked

def box27686_27_gram1798 : Tree 12 := .split 0 0x0 1 7 (-147882486664619) box27686_27_gram1799 box27686_27_gram1800
private theorem box27686_27_gram1798_checked : box27686_27_gram1798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1797_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1798_run box27686_27_gram1798_left_eq box27686_27_gram1798_right_eq box27686_27_gram1799_checked box27686_27_gram1800_checked

private def box27686_27_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1797_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130))).map Grid.toRows)
private def box27686_27_gram1817_run0 : Option (Grid 12) := box27686_27_gram1817_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1817_run0_eq : (box27686_27_gram1797_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130)) = box27686_27_gram1817_run0 := by decide +kernel

private theorem box27686_27_gram1817_run : box27686_27_gram1797_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130) = box27686_27_gram1817_run0 :=
  box27686_27_gram1817_run0_eq

def box27686_27_gram1817 : Tree 12 := .close 6 0xa175713275a1327175317130
private theorem box27686_27_gram1817_checked : box27686_27_gram1817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1797_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1817_run (by decide +kernel)

def box27686_27_gram1797 : Tree 12 := .split 0 0x0 3 7 (62790495041058) box27686_27_gram1798 box27686_27_gram1817
private theorem box27686_27_gram1797_checked : box27686_27_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1796_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1797_run box27686_27_gram1797_left_eq box27686_27_gram1797_right_eq box27686_27_gram1798_checked box27686_27_gram1817_checked

private def box27686_27_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1796_right.bind (run row27686Orientation.signs 32 0x75a35371a351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a35171535371735175a37153735175a375a1a351))).map Grid.toRows)
private def box27686_27_gram1818_run0 : Option (Grid 12) := box27686_27_gram1818_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1818_run0_eq : (box27686_27_gram1796_right.bind (run row27686Orientation.signs 32 0x75a35371a351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a35171535371735175a37153735175a375a1a351)) = box27686_27_gram1818_run0 := by decide +kernel

private theorem box27686_27_gram1818_run : box27686_27_gram1796_right.bind (run row27686Orientation.signs 32 0x75a35371a351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a35171535371735175a37153735175a375a1a351) = box27686_27_gram1818_run0 :=
  box27686_27_gram1818_run0_eq

def box27686_27_gram1818 : Tree 12 := .close 32 0x75a35371a351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a35171535371735175a37153735175a375a1a351
private theorem box27686_27_gram1818_checked : box27686_27_gram1818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1796_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1818_run (by decide +kernel)

def box27686_27_gram1796 : Tree 12 := .split 14 0x32107321213032102130321021303210713021309174327170417531 1 10 (163777510561230) box27686_27_gram1797 box27686_27_gram1818
theorem box27686_27_gram1796_checked : box27686_27_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1795_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1796_run box27686_27_gram1796_left_eq box27686_27_gram1796_right_eq box27686_27_gram1797_checked box27686_27_gram1818_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
