module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds

/-! # Gram checks for row 30312 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_14_gram4_run : box30312_14_gram3_left.bind (run row30312Orientation.signs 0 0x0) = box30312_14_gram3_left :=
  run_from_zero row30312Orientation.signs 0 box30312_14_gram3_left

private def box30312_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram3_left 0 0 5 11 (-71396953552772) false).map Grid.toRows)
private def box30312_14_gram4_left : Option (Grid 12) := box30312_14_gram4_leftRows.map Grid.ofRows
private theorem box30312_14_gram4_left_eq : splitChild? row30312Orientation.signs box30312_14_gram3_left 0 0 5 11 (-71396953552772) false = box30312_14_gram4_left := by decide +kernel

private def box30312_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram3_left 0 0 5 11 (-71396953552772) true).map Grid.toRows)
private def box30312_14_gram4_right : Option (Grid 12) := box30312_14_gram4_rightRows.map Grid.ofRows
private theorem box30312_14_gram4_right_eq : splitChild? row30312Orientation.signs box30312_14_gram3_left 0 0 5 11 (-71396953552772) true = box30312_14_gram4_right := by decide +kernel

private def box30312_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram4_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_14_gram5_run0 : Option (Grid 12) := box30312_14_gram5_run0Rows.map Grid.ofRows
private theorem box30312_14_gram5_run0_eq : (box30312_14_gram4_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_14_gram5_run0 := by decide +kernel

private theorem box30312_14_gram5_run : box30312_14_gram4_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_14_gram5_run0 :=
  box30312_14_gram5_run0_eq

private def box30312_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram5_run0 0 0 5 6 (63112366246076) false).map Grid.toRows)
private def box30312_14_gram5_left : Option (Grid 12) := box30312_14_gram5_leftRows.map Grid.ofRows
private theorem box30312_14_gram5_left_eq : splitChild? row30312Orientation.signs box30312_14_gram5_run0 0 0 5 6 (63112366246076) false = box30312_14_gram5_left := by decide +kernel

private def box30312_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram5_run0 0 0 5 6 (63112366246076) true).map Grid.toRows)
private def box30312_14_gram5_right : Option (Grid 12) := box30312_14_gram5_rightRows.map Grid.ofRows
private theorem box30312_14_gram5_right_eq : splitChild? row30312Orientation.signs box30312_14_gram5_run0 0 0 5 6 (63112366246076) true = box30312_14_gram5_right := by decide +kernel

private def box30312_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram5_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_14_gram6_run0 : Option (Grid 12) := box30312_14_gram6_run0Rows.map Grid.ofRows
private theorem box30312_14_gram6_run0_eq : (box30312_14_gram5_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_14_gram6_run0 := by decide +kernel

private theorem box30312_14_gram6_run : box30312_14_gram5_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_14_gram6_run0 :=
  box30312_14_gram6_run0_eq

def box30312_14_gram6 : Tree 12 := .close 1 0xa652
private theorem box30312_14_gram6_checked : box30312_14_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram6_run (by decide +kernel)

private def box30312_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram5_right.bind (run row30312Orientation.signs 32 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761321096ba82ba74b9b8a982a9b1a9a49831b7b4a682a672a5a975a17591752175a765a265b165a1657165216598a48694b372a4916491967165716471ba619761965196bab2a9b1a9a498b27672a574956495a975a1759175a765a265b165a165716598a4a49154916571ba61975196517651a97591756175a765b16571656571))).map Grid.toRows)
private def box30312_14_gram7_run0 : Option (Grid 12) := box30312_14_gram7_run0Rows.map Grid.ofRows
private theorem box30312_14_gram7_run0_eq : (box30312_14_gram5_right.bind (run row30312Orientation.signs 32 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761321096ba82ba74b9b8a982a9b1a9a49831b7b4a682a672a5a975a17591752175a765a265b165a1657165216598a48694b372a4916491967165716471ba619761965196bab2a9b1a9a498b27672a574956495a975a1759175a765a265b165a165716598a4a49154916571ba61975196517651a97591756175a765b16571656571)) = box30312_14_gram7_run0 := by decide +kernel

private def box30312_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram7_run0.bind (run row30312Orientation.signs 32 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761321096ba82ba74b9b8a982a9b1a9a49831b7b4a682a672a5a975a17591752175a765a265b165a1657165216598a48694b372a4916491967165716471ba619761))).map Grid.toRows)
private def box30312_14_gram7_run32 : Option (Grid 12) := box30312_14_gram7_run32Rows.map Grid.ofRows
private theorem box30312_14_gram7_run32_eq : (box30312_14_gram7_run0.bind (run row30312Orientation.signs 32 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761321096ba82ba74b9b8a982a9b1a9a49831b7b4a682a672a5a975a17591752175a765a265b165a1657165216598a48694b372a4916491967165716471ba619761)) = box30312_14_gram7_run32 := by decide +kernel

private def box30312_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram7_run32.bind (run row30312Orientation.signs 32 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761))).map Grid.toRows)
private def box30312_14_gram7_run64 : Option (Grid 12) := box30312_14_gram7_run64Rows.map Grid.ofRows
private theorem box30312_14_gram7_run64_eq : (box30312_14_gram7_run32.bind (run row30312Orientation.signs 32 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761)) = box30312_14_gram7_run64 := by decide +kernel

private def box30312_14_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram7_run64.bind (run row30312Orientation.signs 32 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a3613210))).map Grid.toRows)
private def box30312_14_gram7_run96 : Option (Grid 12) := box30312_14_gram7_run96Rows.map Grid.ofRows
private theorem box30312_14_gram7_run96_eq : (box30312_14_gram7_run64.bind (run row30312Orientation.signs 32 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a3613210)) = box30312_14_gram7_run96 := by decide +kernel

private def box30312_14_gram7_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram7_run96.bind (run row30312Orientation.signs 6 0x917474838743437287428732))).map Grid.toRows)
private def box30312_14_gram7_run128 : Option (Grid 12) := box30312_14_gram7_run128Rows.map Grid.ofRows
private theorem box30312_14_gram7_run128_eq : (box30312_14_gram7_run96.bind (run row30312Orientation.signs 6 0x917474838743437287428732)) = box30312_14_gram7_run128 := by decide +kernel

private theorem box30312_14_gram7_run : box30312_14_gram5_right.bind (run row30312Orientation.signs 134 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761321096ba82ba74b9b8a982a9b1a9a49831b7b4a682a672a5a975a17591752175a765a265b165a1657165216598a48694b372a4916491967165716471ba619761965196bab2a9b1a9a498b27672a574956495a975a1759175a765a265b165a165716598a4a49154916571ba61975196517651a97591756175a765b16571656571) = box30312_14_gram7_run128 :=
  run_from_eq row30312Orientation.signs 32 102 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761321096ba82ba74b9b8a982a9b1a9a49831b7b4a682a672a5a975a17591752175a765a265b165a1657165216598a48694b372a4916491967165716471ba619761965196bab2a9b1a9a498b27672a574956495a975a1759175a765a265b165a165716598a4a49154916571ba61975196517651a97591756175a765b16571656571 box30312_14_gram7_run0_eq (run_from_eq row30312Orientation.signs 32 70 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761321096ba82ba74b9b8a982a9b1a9a49831b7b4a682a672a5a975a17591752175a765a265b165a1657165216598a48694b372a4916491967165716471ba619761 box30312_14_gram7_run32_eq (run_from_eq row30312Orientation.signs 32 38 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761 box30312_14_gram7_run64_eq (run_from_eq row30312Orientation.signs 32 6 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a3613210 box30312_14_gram7_run96_eq (box30312_14_gram7_run128_eq))))

def box30312_14_gram7 : Tree 12 := .close 134 0x9174748387434372874287327432427197617451321096ba82ba74b954b943a831b7a4b6b8a6b4a631762175a265716521658694a392b3729372637265716471b271ba61b8619761a361321096ba81ba74b9b8a9b4a9b1a9a498b8a6b4a6317672a5a975a17591752175a765a265a1657165216598a48694819463729842a4919671657164714271ba619761321096ba82ba74b9b8a982a9b1a9a49831b7b4a682a672a5a975a17591752175a765a265b165a1657165216598a48694b372a4916491967165716471ba619761965196bab2a9b1a9a498b27672a574956495a975a1759175a765a265b165a165716598a4a49154916571ba61975196517651a97591756175a765b16571656571
private theorem box30312_14_gram7_checked : box30312_14_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram7_run (by decide +kernel)

def box30312_14_gram5 : Tree 12 := .split 1 0xb195 5 6 (63112366246076) box30312_14_gram6 box30312_14_gram7
private theorem box30312_14_gram5_checked : box30312_14_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram5_run box30312_14_gram5_left_eq box30312_14_gram5_right_eq box30312_14_gram6_checked box30312_14_gram7_checked

private def box30312_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram4_right.bind (run row30312Orientation.signs 2 0x95b797b5))).map Grid.toRows)
private def box30312_14_gram8_run0 : Option (Grid 12) := box30312_14_gram8_run0Rows.map Grid.ofRows
private theorem box30312_14_gram8_run0_eq : (box30312_14_gram4_right.bind (run row30312Orientation.signs 2 0x95b797b5)) = box30312_14_gram8_run0 := by decide +kernel

private theorem box30312_14_gram8_run : box30312_14_gram4_right.bind (run row30312Orientation.signs 2 0x95b797b5) = box30312_14_gram8_run0 :=
  box30312_14_gram8_run0_eq

def box30312_14_gram8 : Tree 12 := .close 2 0x95b797b5
private theorem box30312_14_gram8_checked : box30312_14_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram8_run (by decide +kernel)

def box30312_14_gram4 : Tree 12 := .split 0 0x0 5 11 (-71396953552772) box30312_14_gram5 box30312_14_gram8
theorem box30312_14_gram4_checked : box30312_14_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram4_run box30312_14_gram4_left_eq box30312_14_gram4_right_eq box30312_14_gram5_checked box30312_14_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
