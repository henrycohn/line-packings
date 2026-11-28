module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds

/-! # Gram checks for row 26376 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram4_left.bind (run row26376Orientation.signs 7 0xb061a6b8b1a5a395a9b186b1ba81))).map Grid.toRows)
private def box26376_13_gram5_run0 : Option (Grid 12) := box26376_13_gram5_run0Rows.map Grid.ofRows
private theorem box26376_13_gram5_run0_eq : (box26376_13_gram4_left.bind (run row26376Orientation.signs 7 0xb061a6b8b1a5a395a9b186b1ba81)) = box26376_13_gram5_run0 := by decide +kernel

private theorem box26376_13_gram5_run : box26376_13_gram4_left.bind (run row26376Orientation.signs 7 0xb061a6b8b1a5a395a9b186b1ba81) = box26376_13_gram5_run0 :=
  box26376_13_gram5_run0_eq

private def box26376_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram5_run0 0 0 3 11 (-65963563216034) false).map Grid.toRows)
private def box26376_13_gram5_left : Option (Grid 12) := box26376_13_gram5_leftRows.map Grid.ofRows
private theorem box26376_13_gram5_left_eq : splitChild? row26376Orientation.signs box26376_13_gram5_run0 0 0 3 11 (-65963563216034) false = box26376_13_gram5_left := by decide +kernel

private def box26376_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram5_run0 0 0 3 11 (-65963563216034) true).map Grid.toRows)
private def box26376_13_gram5_right : Option (Grid 12) := box26376_13_gram5_rightRows.map Grid.ofRows
private theorem box26376_13_gram5_right_eq : splitChild? row26376Orientation.signs box26376_13_gram5_run0 0 0 3 11 (-65963563216034) true = box26376_13_gram5_right := by decide +kernel

private def box26376_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram5_left.bind (run row26376Orientation.signs 2 0xa3b8ba51))).map Grid.toRows)
private def box26376_13_gram6_run0 : Option (Grid 12) := box26376_13_gram6_run0Rows.map Grid.ofRows
private theorem box26376_13_gram6_run0_eq : (box26376_13_gram5_left.bind (run row26376Orientation.signs 2 0xa3b8ba51)) = box26376_13_gram6_run0 := by decide +kernel

private theorem box26376_13_gram6_run : box26376_13_gram5_left.bind (run row26376Orientation.signs 2 0xa3b8ba51) = box26376_13_gram6_run0 :=
  box26376_13_gram6_run0_eq

private def box26376_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram6_run0 0 0 1 11 (66569187377595) false).map Grid.toRows)
private def box26376_13_gram6_left : Option (Grid 12) := box26376_13_gram6_leftRows.map Grid.ofRows
private theorem box26376_13_gram6_left_eq : splitChild? row26376Orientation.signs box26376_13_gram6_run0 0 0 1 11 (66569187377595) false = box26376_13_gram6_left := by decide +kernel

private def box26376_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram6_run0 0 0 1 11 (66569187377595) true).map Grid.toRows)
private def box26376_13_gram6_right : Option (Grid 12) := box26376_13_gram6_rightRows.map Grid.ofRows
private theorem box26376_13_gram6_right_eq : splitChild? row26376Orientation.signs box26376_13_gram6_run0 0 0 1 11 (66569187377595) true = box26376_13_gram6_right := by decide +kernel

private def box26376_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8a9b3ba81ba51))).map Grid.toRows)
private def box26376_13_gram7_run0 : Option (Grid 12) := box26376_13_gram7_run0Rows.map Grid.ofRows
private theorem box26376_13_gram7_run0_eq : (box26376_13_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8a9b3ba81ba51)) = box26376_13_gram7_run0 := by decide +kernel

private theorem box26376_13_gram7_run : box26376_13_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8a9b3ba81ba51) = box26376_13_gram7_run0 :=
  box26376_13_gram7_run0_eq

def box26376_13_gram7 : Tree 12 := .close 6 0xb3a9a3b8b3a8a9b3ba81ba51
private theorem box26376_13_gram7_checked : box26376_13_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram7_run (by decide +kernel)

private def box26376_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram6_right.bind (run row26376Orientation.signs 20 0xa3b8a1b5ba83ba51a3b8b3a8a1b5ba83ba51a3b8b3a8a1b5ba83ba51a3b8b3a8a1b5b9a5a9b3ba51))).map Grid.toRows)
private def box26376_13_gram8_run0 : Option (Grid 12) := box26376_13_gram8_run0Rows.map Grid.ofRows
private theorem box26376_13_gram8_run0_eq : (box26376_13_gram6_right.bind (run row26376Orientation.signs 20 0xa3b8a1b5ba83ba51a3b8b3a8a1b5ba83ba51a3b8b3a8a1b5ba83ba51a3b8b3a8a1b5b9a5a9b3ba51)) = box26376_13_gram8_run0 := by decide +kernel

private theorem box26376_13_gram8_run : box26376_13_gram6_right.bind (run row26376Orientation.signs 20 0xa3b8a1b5ba83ba51a3b8b3a8a1b5ba83ba51a3b8b3a8a1b5ba83ba51a3b8b3a8a1b5b9a5a9b3ba51) = box26376_13_gram8_run0 :=
  box26376_13_gram8_run0_eq

private def box26376_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram8_run0 0 0 3 11 (-83201841720901) false).map Grid.toRows)
private def box26376_13_gram8_left : Option (Grid 12) := box26376_13_gram8_leftRows.map Grid.ofRows
private theorem box26376_13_gram8_left_eq : splitChild? row26376Orientation.signs box26376_13_gram8_run0 0 0 3 11 (-83201841720901) false = box26376_13_gram8_left := by decide +kernel

private def box26376_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram8_run0 0 0 3 11 (-83201841720901) true).map Grid.toRows)
private def box26376_13_gram8_right : Option (Grid 12) := box26376_13_gram8_rightRows.map Grid.ofRows
private theorem box26376_13_gram8_right_eq : splitChild? row26376Orientation.signs box26376_13_gram8_run0 0 0 3 11 (-83201841720901) true = box26376_13_gram8_right := by decide +kernel

private def box26376_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram8_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8a9b3ba83ba53))).map Grid.toRows)
private def box26376_13_gram9_run0 : Option (Grid 12) := box26376_13_gram9_run0Rows.map Grid.ofRows
private theorem box26376_13_gram9_run0_eq : (box26376_13_gram8_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8a9b3ba83ba53)) = box26376_13_gram9_run0 := by decide +kernel

private theorem box26376_13_gram9_run : box26376_13_gram8_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8a9b3ba83ba53) = box26376_13_gram9_run0 :=
  box26376_13_gram9_run0_eq

def box26376_13_gram9 : Tree 12 := .close 5 0xb3a9a3b8a9b3ba83ba53
private theorem box26376_13_gram9_checked : box26376_13_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram9_run (by decide +kernel)

private def box26376_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram8_right.bind (run row26376Orientation.signs 21 0xb9a3ba93ba8393baa3b9b3a9a3b8b9a5a9b3b9a3ba93ba83a953a3b8b9a593a5a395ba83a95353b1ba51))).map Grid.toRows)
private def box26376_13_gram10_run0 : Option (Grid 12) := box26376_13_gram10_run0Rows.map Grid.ofRows
private theorem box26376_13_gram10_run0_eq : (box26376_13_gram8_right.bind (run row26376Orientation.signs 21 0xb9a3ba93ba8393baa3b9b3a9a3b8b9a5a9b3b9a3ba93ba83a953a3b8b9a593a5a395ba83a95353b1ba51)) = box26376_13_gram10_run0 := by decide +kernel

private theorem box26376_13_gram10_run : box26376_13_gram8_right.bind (run row26376Orientation.signs 21 0xb9a3ba93ba8393baa3b9b3a9a3b8b9a5a9b3b9a3ba93ba83a953a3b8b9a593a5a395ba83a95353b1ba51) = box26376_13_gram10_run0 :=
  box26376_13_gram10_run0_eq

def box26376_13_gram10 : Tree 12 := .close 21 0xb9a3ba93ba8393baa3b9b3a9a3b8b9a5a9b3b9a3ba93ba83a953a3b8b9a593a5a395ba83a95353b1ba51
private theorem box26376_13_gram10_checked : box26376_13_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram10_run (by decide +kernel)

def box26376_13_gram8 : Tree 12 := .split 20 0xa3b8a1b5ba83ba51a3b8b3a8a1b5ba83ba51a3b8b3a8a1b5ba83ba51a3b8b3a8a1b5b9a5a9b3ba51 3 11 (-83201841720901) box26376_13_gram9 box26376_13_gram10
private theorem box26376_13_gram8_checked : box26376_13_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram8_run box26376_13_gram8_left_eq box26376_13_gram8_right_eq box26376_13_gram9_checked box26376_13_gram10_checked

def box26376_13_gram6 : Tree 12 := .split 2 0xa3b8ba51 1 11 (66569187377595) box26376_13_gram7 box26376_13_gram8
private theorem box26376_13_gram6_checked : box26376_13_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram6_run box26376_13_gram6_left_eq box26376_13_gram6_right_eq box26376_13_gram7_checked box26376_13_gram8_checked

private theorem box26376_13_gram11_run : box26376_13_gram5_right.bind (run row26376Orientation.signs 0 0x0) = box26376_13_gram5_right :=
  run_from_zero row26376Orientation.signs 0 box26376_13_gram5_right

private def box26376_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram5_right 0 0 1 11 (63154163858791) false).map Grid.toRows)
private def box26376_13_gram11_left : Option (Grid 12) := box26376_13_gram11_leftRows.map Grid.ofRows
private theorem box26376_13_gram11_left_eq : splitChild? row26376Orientation.signs box26376_13_gram5_right 0 0 1 11 (63154163858791) false = box26376_13_gram11_left := by decide +kernel

private def box26376_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram5_right 0 0 1 11 (63154163858791) true).map Grid.toRows)
private def box26376_13_gram11_right : Option (Grid 12) := box26376_13_gram11_rightRows.map Grid.ofRows
private theorem box26376_13_gram11_right_eq : splitChild? row26376Orientation.signs box26376_13_gram5_right 0 0 1 11 (63154163858791) true = box26376_13_gram11_right := by decide +kernel

private def box26376_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram11_left.bind (run row26376Orientation.signs 9 0xba31a3b8a1b5b1a5b39493b1ba81ba51b431))).map Grid.toRows)
private def box26376_13_gram12_run0 : Option (Grid 12) := box26376_13_gram12_run0Rows.map Grid.ofRows
private theorem box26376_13_gram12_run0_eq : (box26376_13_gram11_left.bind (run row26376Orientation.signs 9 0xba31a3b8a1b5b1a5b39493b1ba81ba51b431)) = box26376_13_gram12_run0 := by decide +kernel

private theorem box26376_13_gram12_run : box26376_13_gram11_left.bind (run row26376Orientation.signs 9 0xba31a3b8a1b5b1a5b39493b1ba81ba51b431) = box26376_13_gram12_run0 :=
  box26376_13_gram12_run0_eq

def box26376_13_gram12 : Tree 12 := .close 9 0xba31a3b8a1b5b1a5b39493b1ba81ba51b431
private theorem box26376_13_gram12_checked : box26376_13_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram12_run (by decide +kernel)

private def box26376_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram11_right.bind (run row26376Orientation.signs 5 0x9041216091b3ba516031))).map Grid.toRows)
private def box26376_13_gram13_run0 : Option (Grid 12) := box26376_13_gram13_run0Rows.map Grid.ofRows
private theorem box26376_13_gram13_run0_eq : (box26376_13_gram11_right.bind (run row26376Orientation.signs 5 0x9041216091b3ba516031)) = box26376_13_gram13_run0 := by decide +kernel

private theorem box26376_13_gram13_run : box26376_13_gram11_right.bind (run row26376Orientation.signs 5 0x9041216091b3ba516031) = box26376_13_gram13_run0 :=
  box26376_13_gram13_run0_eq

private def box26376_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram13_run0 0 0 3 11 (-46822927659181) false).map Grid.toRows)
private def box26376_13_gram13_left : Option (Grid 12) := box26376_13_gram13_leftRows.map Grid.ofRows
private theorem box26376_13_gram13_left_eq : splitChild? row26376Orientation.signs box26376_13_gram13_run0 0 0 3 11 (-46822927659181) false = box26376_13_gram13_left := by decide +kernel

private def box26376_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram13_run0 0 0 3 11 (-46822927659181) true).map Grid.toRows)
private def box26376_13_gram13_right : Option (Grid 12) := box26376_13_gram13_rightRows.map Grid.ofRows
private theorem box26376_13_gram13_right_eq : splitChild? row26376Orientation.signs box26376_13_gram13_run0 0 0 3 11 (-46822927659181) true = box26376_13_gram13_right := by decide +kernel

private def box26376_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram13_left.bind (run row26376Orientation.signs 20 0xa1b5b9a563b4a9b1ba81814384b3b490904191a5b093a9b1ba51a1b5ba81814384b3b493b431b031))).map Grid.toRows)
private def box26376_13_gram14_run0 : Option (Grid 12) := box26376_13_gram14_run0Rows.map Grid.ofRows
private theorem box26376_13_gram14_run0_eq : (box26376_13_gram13_left.bind (run row26376Orientation.signs 20 0xa1b5b9a563b4a9b1ba81814384b3b490904191a5b093a9b1ba51a1b5ba81814384b3b493b431b031)) = box26376_13_gram14_run0 := by decide +kernel

private theorem box26376_13_gram14_run : box26376_13_gram13_left.bind (run row26376Orientation.signs 20 0xa1b5b9a563b4a9b1ba81814384b3b490904191a5b093a9b1ba51a1b5ba81814384b3b493b431b031) = box26376_13_gram14_run0 :=
  box26376_13_gram14_run0_eq

private def box26376_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram14_run0 0 0 1 11 (75381283537344) false).map Grid.toRows)
private def box26376_13_gram14_left : Option (Grid 12) := box26376_13_gram14_leftRows.map Grid.ofRows
private theorem box26376_13_gram14_left_eq : splitChild? row26376Orientation.signs box26376_13_gram14_run0 0 0 1 11 (75381283537344) false = box26376_13_gram14_left := by decide +kernel

private def box26376_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram14_run0 0 0 1 11 (75381283537344) true).map Grid.toRows)
private def box26376_13_gram14_right : Option (Grid 12) := box26376_13_gram14_rightRows.map Grid.ofRows
private theorem box26376_13_gram14_right_eq : splitChild? row26376Orientation.signs box26376_13_gram14_run0 0 0 1 11 (75381283537344) true = box26376_13_gram14_right := by decide +kernel

private def box26376_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram14_left.bind (run row26376Orientation.signs 19 0xa972a2b192b1b261a95121402130321092a7a29742b632b6a1b5b9a563b4ba81ba51b431b210))).map Grid.toRows)
private def box26376_13_gram15_run0 : Option (Grid 12) := box26376_13_gram15_run0Rows.map Grid.ofRows
private theorem box26376_13_gram15_run0_eq : (box26376_13_gram14_left.bind (run row26376Orientation.signs 19 0xa972a2b192b1b261a95121402130321092a7a29742b632b6a1b5b9a563b4ba81ba51b431b210)) = box26376_13_gram15_run0 := by decide +kernel

private theorem box26376_13_gram15_run : box26376_13_gram14_left.bind (run row26376Orientation.signs 19 0xa972a2b192b1b261a95121402130321092a7a29742b632b6a1b5b9a563b4ba81ba51b431b210) = box26376_13_gram15_run0 :=
  box26376_13_gram15_run0_eq

def box26376_13_gram15 : Tree 12 := .close 19 0xa972a2b192b1b261a95121402130321092a7a29742b632b6a1b5b9a563b4ba81ba51b431b210
private theorem box26376_13_gram15_checked : box26376_13_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram15_run (by decide +kernel)

private def box26376_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram14_right.bind (run row26376Orientation.signs 32 0x321032b921b992a7a297b9a591a5a9b192b1b2a1ba81b261a261ba51a62121b0a297a1b5619496b38143a9b1a6b192b1ba81b26121b092a7a297a1b5b9a591a563b4619496b384b38143ba81b261ba51934121b0b490b21092a7a297a1b5b9a591a563b4619496b384b381b3a9b1ba51b431b031))).map Grid.toRows)
private def box26376_13_gram16_run0 : Option (Grid 12) := box26376_13_gram16_run0Rows.map Grid.ofRows
private theorem box26376_13_gram16_run0_eq : (box26376_13_gram14_right.bind (run row26376Orientation.signs 32 0x321032b921b992a7a297b9a591a5a9b192b1b2a1ba81b261a261ba51a62121b0a297a1b5619496b38143a9b1a6b192b1ba81b26121b092a7a297a1b5b9a591a563b4619496b384b38143ba81b261ba51934121b0b490b21092a7a297a1b5b9a591a563b4619496b384b381b3a9b1ba51b431b031)) = box26376_13_gram16_run0 := by decide +kernel

private def box26376_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram16_run0.bind (run row26376Orientation.signs 26 0x321032b921b992a7a297b9a591a5a9b192b1b2a1ba81b261a261ba51a62121b0a297a1b5619496b38143a9b1a6b192b1ba81b261))).map Grid.toRows)
private def box26376_13_gram16_run32 : Option (Grid 12) := box26376_13_gram16_run32Rows.map Grid.ofRows
private theorem box26376_13_gram16_run32_eq : (box26376_13_gram16_run0.bind (run row26376Orientation.signs 26 0x321032b921b992a7a297b9a591a5a9b192b1b2a1ba81b261a261ba51a62121b0a297a1b5619496b38143a9b1a6b192b1ba81b261)) = box26376_13_gram16_run32 := by decide +kernel

private theorem box26376_13_gram16_run : box26376_13_gram14_right.bind (run row26376Orientation.signs 58 0x321032b921b992a7a297b9a591a5a9b192b1b2a1ba81b261a261ba51a62121b0a297a1b5619496b38143a9b1a6b192b1ba81b26121b092a7a297a1b5b9a591a563b4619496b384b38143ba81b261ba51934121b0b490b21092a7a297a1b5b9a591a563b4619496b384b381b3a9b1ba51b431b031) = box26376_13_gram16_run32 :=
  run_from_eq row26376Orientation.signs 32 26 0x321032b921b992a7a297b9a591a5a9b192b1b2a1ba81b261a261ba51a62121b0a297a1b5619496b38143a9b1a6b192b1ba81b26121b092a7a297a1b5b9a591a563b4619496b384b38143ba81b261ba51934121b0b490b21092a7a297a1b5b9a591a563b4619496b384b381b3a9b1ba51b431b031 box26376_13_gram16_run0_eq (box26376_13_gram16_run32_eq)

def box26376_13_gram16 : Tree 12 := .close 58 0x321032b921b992a7a297b9a591a5a9b192b1b2a1ba81b261a261ba51a62121b0a297a1b5619496b38143a9b1a6b192b1ba81b26121b092a7a297a1b5b9a591a563b4619496b384b38143ba81b261ba51934121b0b490b21092a7a297a1b5b9a591a563b4619496b384b381b3a9b1ba51b431b031
private theorem box26376_13_gram16_checked : box26376_13_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram16_run (by decide +kernel)

def box26376_13_gram14 : Tree 12 := .split 20 0xa1b5b9a563b4a9b1ba81814384b3b490904191a5b093a9b1ba51a1b5ba81814384b3b493b431b031 1 11 (75381283537344) box26376_13_gram15 box26376_13_gram16
private theorem box26376_13_gram14_checked : box26376_13_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram14_run box26376_13_gram14_left_eq box26376_13_gram14_right_eq box26376_13_gram15_checked box26376_13_gram16_checked

private def box26376_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram13_right.bind (run row26376Orientation.signs 31 0xa297a972a2b1b26192402140923042302130b210321092a7a29742b632b690b4619496b3b943a9b121b0b4909140b21093b463b490b4b094b493b431b031))).map Grid.toRows)
private def box26376_13_gram17_run0 : Option (Grid 12) := box26376_13_gram17_run0Rows.map Grid.ofRows
private theorem box26376_13_gram17_run0_eq : (box26376_13_gram13_right.bind (run row26376Orientation.signs 31 0xa297a972a2b1b26192402140923042302130b210321092a7a29742b632b690b4619496b3b943a9b121b0b4909140b21093b463b490b4b094b493b431b031)) = box26376_13_gram17_run0 := by decide +kernel

private theorem box26376_13_gram17_run : box26376_13_gram13_right.bind (run row26376Orientation.signs 31 0xa297a972a2b1b26192402140923042302130b210321092a7a29742b632b690b4619496b3b943a9b121b0b4909140b21093b463b490b4b094b493b431b031) = box26376_13_gram17_run0 :=
  box26376_13_gram17_run0_eq

def box26376_13_gram17 : Tree 12 := .close 31 0xa297a972a2b1b26192402140923042302130b210321092a7a29742b632b690b4619496b3b943a9b121b0b4909140b21093b463b490b4b094b493b431b031
private theorem box26376_13_gram17_checked : box26376_13_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram17_run (by decide +kernel)

def box26376_13_gram13 : Tree 12 := .split 5 0x9041216091b3ba516031 3 11 (-46822927659181) box26376_13_gram14 box26376_13_gram17
private theorem box26376_13_gram13_checked : box26376_13_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram13_run box26376_13_gram13_left_eq box26376_13_gram13_right_eq box26376_13_gram14_checked box26376_13_gram17_checked

def box26376_13_gram11 : Tree 12 := .split 0 0x0 1 11 (63154163858791) box26376_13_gram12 box26376_13_gram13
private theorem box26376_13_gram11_checked : box26376_13_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram11_run box26376_13_gram11_left_eq box26376_13_gram11_right_eq box26376_13_gram12_checked box26376_13_gram13_checked

def box26376_13_gram5 : Tree 12 := .split 7 0xb061a6b8b1a5a395a9b186b1ba81 3 11 (-65963563216034) box26376_13_gram6 box26376_13_gram11
theorem box26376_13_gram5_checked : box26376_13_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram5_run box26376_13_gram5_left_eq box26376_13_gram5_right_eq box26376_13_gram6_checked box26376_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
