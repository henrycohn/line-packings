module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14.Bounds

/-! # Gram checks for row 26376 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram4_left.bind (run row26376Orientation.signs 6 0xa395a9b1b06191b5b1a5ba81))).map Grid.toRows)
private def box26376_14_gram5_run0 : Option (Grid 12) := box26376_14_gram5_run0Rows.map Grid.ofRows
private theorem box26376_14_gram5_run0_eq : (box26376_14_gram4_left.bind (run row26376Orientation.signs 6 0xa395a9b1b06191b5b1a5ba81)) = box26376_14_gram5_run0 := by decide +kernel

private theorem box26376_14_gram5_run : box26376_14_gram4_left.bind (run row26376Orientation.signs 6 0xa395a9b1b06191b5b1a5ba81) = box26376_14_gram5_run0 :=
  box26376_14_gram5_run0_eq

private def box26376_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram5_run0 0 0 3 11 (-66546350142046) false).map Grid.toRows)
private def box26376_14_gram5_left : Option (Grid 12) := box26376_14_gram5_leftRows.map Grid.ofRows
private theorem box26376_14_gram5_left_eq : splitChild? row26376Orientation.signs box26376_14_gram5_run0 0 0 3 11 (-66546350142046) false = box26376_14_gram5_left := by decide +kernel

private def box26376_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram5_run0 0 0 3 11 (-66546350142046) true).map Grid.toRows)
private def box26376_14_gram5_right : Option (Grid 12) := box26376_14_gram5_rightRows.map Grid.ofRows
private theorem box26376_14_gram5_right_eq : splitChild? row26376Orientation.signs box26376_14_gram5_run0 0 0 3 11 (-66546350142046) true = box26376_14_gram5_right := by decide +kernel

private theorem box26376_14_gram6_run : box26376_14_gram5_left.bind (run row26376Orientation.signs 0 0x0) = box26376_14_gram5_left :=
  run_from_zero row26376Orientation.signs 0 box26376_14_gram5_left

private def box26376_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram5_left 0 0 1 11 (64667797158057) false).map Grid.toRows)
private def box26376_14_gram6_left : Option (Grid 12) := box26376_14_gram6_leftRows.map Grid.ofRows
private theorem box26376_14_gram6_left_eq : splitChild? row26376Orientation.signs box26376_14_gram5_left 0 0 1 11 (64667797158057) false = box26376_14_gram6_left := by decide +kernel

private def box26376_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram5_left 0 0 1 11 (64667797158057) true).map Grid.toRows)
private def box26376_14_gram6_right : Option (Grid 12) := box26376_14_gram6_rightRows.map Grid.ofRows
private theorem box26376_14_gram6_right_eq : splitChild? row26376Orientation.signs box26376_14_gram5_left 0 0 1 11 (64667797158057) true = box26376_14_gram6_right := by decide +kernel

private def box26376_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51))).map Grid.toRows)
private def box26376_14_gram7_run0 : Option (Grid 12) := box26376_14_gram7_run0Rows.map Grid.ofRows
private theorem box26376_14_gram7_run0_eq : (box26376_14_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51)) = box26376_14_gram7_run0 := by decide +kernel

private theorem box26376_14_gram7_run : box26376_14_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51) = box26376_14_gram7_run0 :=
  box26376_14_gram7_run0_eq

def box26376_14_gram7 : Tree 12 := .close 6 0xb3a9a3b8b3a8b9a5ba81ba51
private theorem box26376_14_gram7_checked : box26376_14_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram7_run (by decide +kernel)

private def box26376_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram6_right.bind (run row26376Orientation.signs 2 0xa3b8ba51))).map Grid.toRows)
private def box26376_14_gram8_run0 : Option (Grid 12) := box26376_14_gram8_run0Rows.map Grid.ofRows
private theorem box26376_14_gram8_run0_eq : (box26376_14_gram6_right.bind (run row26376Orientation.signs 2 0xa3b8ba51)) = box26376_14_gram8_run0 := by decide +kernel

private theorem box26376_14_gram8_run : box26376_14_gram6_right.bind (run row26376Orientation.signs 2 0xa3b8ba51) = box26376_14_gram8_run0 :=
  box26376_14_gram8_run0_eq

private def box26376_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram8_run0 0 0 3 11 (-85430344083714) false).map Grid.toRows)
private def box26376_14_gram8_left : Option (Grid 12) := box26376_14_gram8_leftRows.map Grid.ofRows
private theorem box26376_14_gram8_left_eq : splitChild? row26376Orientation.signs box26376_14_gram8_run0 0 0 3 11 (-85430344083714) false = box26376_14_gram8_left := by decide +kernel

private def box26376_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram8_run0 0 0 3 11 (-85430344083714) true).map Grid.toRows)
private def box26376_14_gram8_right : Option (Grid 12) := box26376_14_gram8_rightRows.map Grid.ofRows
private theorem box26376_14_gram8_right_eq : splitChild? row26376Orientation.signs box26376_14_gram8_run0 0 0 3 11 (-85430344083714) true = box26376_14_gram8_right := by decide +kernel

private def box26376_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram8_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8b9a5a9b3ba83ba53))).map Grid.toRows)
private def box26376_14_gram9_run0 : Option (Grid 12) := box26376_14_gram9_run0Rows.map Grid.ofRows
private theorem box26376_14_gram9_run0_eq : (box26376_14_gram8_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8b9a5a9b3ba83ba53)) = box26376_14_gram9_run0 := by decide +kernel

private theorem box26376_14_gram9_run : box26376_14_gram8_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8b9a5a9b3ba83ba53) = box26376_14_gram9_run0 :=
  box26376_14_gram9_run0_eq

def box26376_14_gram9 : Tree 12 := .close 7 0xb3a9a3b8b3a8b9a5a9b3ba83ba53
private theorem box26376_14_gram9_checked : box26376_14_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram9_run (by decide +kernel)

private def box26376_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram8_right.bind (run row26376Orientation.signs 32 0xb3a9a9b8a3b898b3ba93ba8398ba93baa3b8b9a5a395a9b398b3ba93ba8393baa3b8a9b3ba93ba839341a3b8b9a591a5a395a9b3ba83ba519341a3b8a1b5b9a591a5a9b3ba83ba51a3b8a1b5ba83ba51a1b5a395ba8353b1))).map Grid.toRows)
private def box26376_14_gram10_run0 : Option (Grid 12) := box26376_14_gram10_run0Rows.map Grid.ofRows
private theorem box26376_14_gram10_run0_eq : (box26376_14_gram8_right.bind (run row26376Orientation.signs 32 0xb3a9a9b8a3b898b3ba93ba8398ba93baa3b8b9a5a395a9b398b3ba93ba8393baa3b8a9b3ba93ba839341a3b8b9a591a5a395a9b3ba83ba519341a3b8a1b5b9a591a5a9b3ba83ba51a3b8a1b5ba83ba51a1b5a395ba8353b1)) = box26376_14_gram10_run0 := by decide +kernel

private def box26376_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram10_run0.bind (run row26376Orientation.signs 12 0xb3a9a9b8a3b898b3ba93ba8398ba93baa3b8b9a5a395a9b3))).map Grid.toRows)
private def box26376_14_gram10_run32 : Option (Grid 12) := box26376_14_gram10_run32Rows.map Grid.ofRows
private theorem box26376_14_gram10_run32_eq : (box26376_14_gram10_run0.bind (run row26376Orientation.signs 12 0xb3a9a9b8a3b898b3ba93ba8398ba93baa3b8b9a5a395a9b3)) = box26376_14_gram10_run32 := by decide +kernel

private theorem box26376_14_gram10_run : box26376_14_gram8_right.bind (run row26376Orientation.signs 44 0xb3a9a9b8a3b898b3ba93ba8398ba93baa3b8b9a5a395a9b398b3ba93ba8393baa3b8a9b3ba93ba839341a3b8b9a591a5a395a9b3ba83ba519341a3b8a1b5b9a591a5a9b3ba83ba51a3b8a1b5ba83ba51a1b5a395ba8353b1) = box26376_14_gram10_run32 :=
  run_from_eq row26376Orientation.signs 32 12 0xb3a9a9b8a3b898b3ba93ba8398ba93baa3b8b9a5a395a9b398b3ba93ba8393baa3b8a9b3ba93ba839341a3b8b9a591a5a395a9b3ba83ba519341a3b8a1b5b9a591a5a9b3ba83ba51a3b8a1b5ba83ba51a1b5a395ba8353b1 box26376_14_gram10_run0_eq (box26376_14_gram10_run32_eq)

def box26376_14_gram10 : Tree 12 := .close 44 0xb3a9a9b8a3b898b3ba93ba8398ba93baa3b8b9a5a395a9b398b3ba93ba8393baa3b8a9b3ba93ba839341a3b8b9a591a5a395a9b3ba83ba519341a3b8a1b5b9a591a5a9b3ba83ba51a3b8a1b5ba83ba51a1b5a395ba8353b1
private theorem box26376_14_gram10_checked : box26376_14_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram10_run (by decide +kernel)

def box26376_14_gram8 : Tree 12 := .split 2 0xa3b8ba51 3 11 (-85430344083714) box26376_14_gram9 box26376_14_gram10
private theorem box26376_14_gram8_checked : box26376_14_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram8_run box26376_14_gram8_left_eq box26376_14_gram8_right_eq box26376_14_gram9_checked box26376_14_gram10_checked

def box26376_14_gram6 : Tree 12 := .split 0 0x0 1 11 (64667797158057) box26376_14_gram7 box26376_14_gram8
private theorem box26376_14_gram6_checked : box26376_14_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram6_run box26376_14_gram6_left_eq box26376_14_gram6_right_eq box26376_14_gram7_checked box26376_14_gram8_checked

private def box26376_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram5_right.bind (run row26376Orientation.signs 1 0x91b3))).map Grid.toRows)
private def box26376_14_gram11_run0 : Option (Grid 12) := box26376_14_gram11_run0Rows.map Grid.ofRows
private theorem box26376_14_gram11_run0_eq : (box26376_14_gram5_right.bind (run row26376Orientation.signs 1 0x91b3)) = box26376_14_gram11_run0 := by decide +kernel

private theorem box26376_14_gram11_run : box26376_14_gram5_right.bind (run row26376Orientation.signs 1 0x91b3) = box26376_14_gram11_run0 :=
  box26376_14_gram11_run0_eq

private def box26376_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram11_run0 0 0 1 11 (61557314920769) false).map Grid.toRows)
private def box26376_14_gram11_left : Option (Grid 12) := box26376_14_gram11_leftRows.map Grid.ofRows
private theorem box26376_14_gram11_left_eq : splitChild? row26376Orientation.signs box26376_14_gram11_run0 0 0 1 11 (61557314920769) false = box26376_14_gram11_left := by decide +kernel

private def box26376_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram11_run0 0 0 1 11 (61557314920769) true).map Grid.toRows)
private def box26376_14_gram11_right : Option (Grid 12) := box26376_14_gram11_rightRows.map Grid.ofRows
private theorem box26376_14_gram11_right_eq : splitChild? row26376Orientation.signs box26376_14_gram11_run0 0 0 1 11 (61557314920769) true = box26376_14_gram11_right := by decide +kernel

private def box26376_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram11_left.bind (run row26376Orientation.signs 14 0xa031a3b8a1b5a0b5b394b0949043a3b193b150b1ba81ba51b431b031))).map Grid.toRows)
private def box26376_14_gram12_run0 : Option (Grid 12) := box26376_14_gram12_run0Rows.map Grid.ofRows
private theorem box26376_14_gram12_run0_eq : (box26376_14_gram11_left.bind (run row26376Orientation.signs 14 0xa031a3b8a1b5a0b5b394b0949043a3b193b150b1ba81ba51b431b031)) = box26376_14_gram12_run0 := by decide +kernel

private theorem box26376_14_gram12_run : box26376_14_gram11_left.bind (run row26376Orientation.signs 14 0xa031a3b8a1b5a0b5b394b0949043a3b193b150b1ba81ba51b431b031) = box26376_14_gram12_run0 :=
  box26376_14_gram12_run0_eq

def box26376_14_gram12 : Tree 12 := .close 14 0xa031a3b8a1b5a0b5b394b0949043a3b193b150b1ba81ba51b431b031
private theorem box26376_14_gram12_checked : box26376_14_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram12_run (by decide +kernel)

private def box26376_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram11_right.bind (run row26376Orientation.signs 4 0xa0b59041ba51b031))).map Grid.toRows)
private def box26376_14_gram13_run0 : Option (Grid 12) := box26376_14_gram13_run0Rows.map Grid.ofRows
private theorem box26376_14_gram13_run0_eq : (box26376_14_gram11_right.bind (run row26376Orientation.signs 4 0xa0b59041ba51b031)) = box26376_14_gram13_run0 := by decide +kernel

private theorem box26376_14_gram13_run : box26376_14_gram11_right.bind (run row26376Orientation.signs 4 0xa0b59041ba51b031) = box26376_14_gram13_run0 :=
  box26376_14_gram13_run0_eq

private def box26376_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram13_run0 0 0 3 11 (-47662356200378) false).map Grid.toRows)
private def box26376_14_gram13_left : Option (Grid 12) := box26376_14_gram13_leftRows.map Grid.ofRows
private theorem box26376_14_gram13_left_eq : splitChild? row26376Orientation.signs box26376_14_gram13_run0 0 0 3 11 (-47662356200378) false = box26376_14_gram13_left := by decide +kernel

private def box26376_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram13_run0 0 0 3 11 (-47662356200378) true).map Grid.toRows)
private def box26376_14_gram13_right : Option (Grid 12) := box26376_14_gram13_rightRows.map Grid.ofRows
private theorem box26376_14_gram13_right_eq : splitChild? row26376Orientation.signs box26376_14_gram13_run0 0 0 3 11 (-47662356200378) true = box26376_14_gram13_right := by decide +kernel

private def box26376_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram13_left.bind (run row26376Orientation.signs 11 0xb9a5b093a9b1a1b5ba81814363b484b391b3b493b431))).map Grid.toRows)
private def box26376_14_gram14_run0 : Option (Grid 12) := box26376_14_gram14_run0Rows.map Grid.ofRows
private theorem box26376_14_gram14_run0_eq : (box26376_14_gram13_left.bind (run row26376Orientation.signs 11 0xb9a5b093a9b1a1b5ba81814363b484b391b3b493b431)) = box26376_14_gram14_run0 := by decide +kernel

private theorem box26376_14_gram14_run : box26376_14_gram13_left.bind (run row26376Orientation.signs 11 0xb9a5b093a9b1a1b5ba81814363b484b391b3b493b431) = box26376_14_gram14_run0 :=
  box26376_14_gram14_run0_eq

private def box26376_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram14_run0 0 0 1 11 (74832909896588) false).map Grid.toRows)
private def box26376_14_gram14_left : Option (Grid 12) := box26376_14_gram14_leftRows.map Grid.ofRows
private theorem box26376_14_gram14_left_eq : splitChild? row26376Orientation.signs box26376_14_gram14_run0 0 0 1 11 (74832909896588) false = box26376_14_gram14_left := by decide +kernel

private def box26376_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram14_run0 0 0 1 11 (74832909896588) true).map Grid.toRows)
private def box26376_14_gram14_right : Option (Grid 12) := box26376_14_gram14_rightRows.map Grid.ofRows
private theorem box26376_14_gram14_right_eq : splitChild? row26376Orientation.signs box26376_14_gram14_run0 0 0 1 11 (74832909896588) true = box26376_14_gram14_right := by decide +kernel

private def box26376_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram14_left.bind (run row26376Orientation.signs 32 0x9320321092a7a29732b693b463b490b4a2b192b1b261ba51a95121b0b490b21092a7a297a1b591b5b9a590b46194b09496b363b1ba81ba51b431b03121b0b210))).map Grid.toRows)
private def box26376_14_gram15_run0 : Option (Grid 12) := box26376_14_gram15_run0Rows.map Grid.ofRows
private theorem box26376_14_gram15_run0_eq : (box26376_14_gram14_left.bind (run row26376Orientation.signs 32 0x9320321092a7a29732b693b463b490b4a2b192b1b261ba51a95121b0b490b21092a7a297a1b591b5b9a590b46194b09496b363b1ba81ba51b431b03121b0b210)) = box26376_14_gram15_run0 := by decide +kernel

private theorem box26376_14_gram15_run : box26376_14_gram14_left.bind (run row26376Orientation.signs 32 0x9320321092a7a29732b693b463b490b4a2b192b1b261ba51a95121b0b490b21092a7a297a1b591b5b9a590b46194b09496b363b1ba81ba51b431b03121b0b210) = box26376_14_gram15_run0 :=
  box26376_14_gram15_run0_eq

def box26376_14_gram15 : Tree 12 := .close 32 0x9320321092a7a29732b693b463b490b4a2b192b1b261ba51a95121b0b490b21092a7a297a1b591b5b9a590b46194b09496b363b1ba81ba51b431b03121b0b210
private theorem box26376_14_gram15_checked : box26376_14_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram15_run (by decide +kernel)

private def box26376_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram14_right.bind (run row26376Orientation.signs 32 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b092a7a297b9a591a5619496b3a9b1b261ba51934121b092a7a297a1b5b9a591a5a9b1ba81b261ba5121b0a1b5619496b38143ba81b26121b063b4619496b384b38143b261b490b9a563b4619496b384b3a9b193419041b490a3b8b9a591a5a9b1ba519041a1b591a5ba81a1b58143ba8121b0b21063b484b381b353b1b431b031))).map Grid.toRows)
private def box26376_14_gram16_run0 : Option (Grid 12) := box26376_14_gram16_run0Rows.map Grid.ofRows
private theorem box26376_14_gram16_run0_eq : (box26376_14_gram14_right.bind (run row26376Orientation.signs 32 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b092a7a297b9a591a5619496b3a9b1b261ba51934121b092a7a297a1b5b9a591a5a9b1ba81b261ba5121b0a1b5619496b38143ba81b26121b063b4619496b384b38143b261b490b9a563b4619496b384b3a9b193419041b490a3b8b9a591a5a9b1ba519041a1b591a5ba81a1b58143ba8121b0b21063b484b381b353b1b431b031)) = box26376_14_gram16_run0 := by decide +kernel

private def box26376_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram16_run0.bind (run row26376Orientation.signs 32 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b092a7a297b9a591a5619496b3a9b1b261ba51934121b092a7a297a1b5b9a591a5a9b1ba81b261ba5121b0a1b5619496b38143ba81b26121b063b4619496b384b3))).map Grid.toRows)
private def box26376_14_gram16_run32 : Option (Grid 12) := box26376_14_gram16_run32Rows.map Grid.ofRows
private theorem box26376_14_gram16_run32_eq : (box26376_14_gram16_run0.bind (run row26376Orientation.signs 32 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b092a7a297b9a591a5619496b3a9b1b261ba51934121b092a7a297a1b5b9a591a5a9b1ba81b261ba5121b0a1b5619496b38143ba81b26121b063b4619496b384b3)) = box26376_14_gram16_run32 := by decide +kernel

private def box26376_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram16_run32.bind (run row26376Orientation.signs 13 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b0))).map Grid.toRows)
private def box26376_14_gram16_run64 : Option (Grid 12) := box26376_14_gram16_run64Rows.map Grid.ofRows
private theorem box26376_14_gram16_run64_eq : (box26376_14_gram16_run32.bind (run row26376Orientation.signs 13 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b0)) = box26376_14_gram16_run64 := by decide +kernel

private theorem box26376_14_gram16_run : box26376_14_gram14_right.bind (run row26376Orientation.signs 77 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b092a7a297b9a591a5619496b3a9b1b261ba51934121b092a7a297a1b5b9a591a5a9b1ba81b261ba5121b0a1b5619496b38143ba81b26121b063b4619496b384b38143b261b490b9a563b4619496b384b3a9b193419041b490a3b8b9a591a5a9b1ba519041a1b591a5ba81a1b58143ba8121b0b21063b484b381b353b1b431b031) = box26376_14_gram16_run64 :=
  run_from_eq row26376Orientation.signs 32 45 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b092a7a297b9a591a5619496b3a9b1b261ba51934121b092a7a297a1b5b9a591a5a9b1ba81b261ba5121b0a1b5619496b38143ba81b26121b063b4619496b384b38143b261b490b9a563b4619496b384b3a9b193419041b490a3b8b9a591a5a9b1ba519041a1b591a5ba81a1b58143ba8121b0b21063b484b381b353b1b431b031 box26376_14_gram16_run0_eq (run_from_eq row26376Orientation.signs 32 13 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b092a7a297b9a591a5619496b3a9b1b261ba51934121b092a7a297a1b5b9a591a5a9b1ba81b261ba5121b0a1b5619496b38143ba81b26121b063b4619496b384b3 box26376_14_gram16_run32_eq (box26376_14_gram16_run64_eq))

private def box26376_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram16_run64 0 0 3 11 (-57104353171212) false).map Grid.toRows)
private def box26376_14_gram16_left : Option (Grid 12) := box26376_14_gram16_leftRows.map Grid.ofRows
private theorem box26376_14_gram16_left_eq : splitChild? row26376Orientation.signs box26376_14_gram16_run64 0 0 3 11 (-57104353171212) false = box26376_14_gram16_left := by decide +kernel

private def box26376_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram16_run64 0 0 3 11 (-57104353171212) true).map Grid.toRows)
private def box26376_14_gram16_right : Option (Grid 12) := box26376_14_gram16_rightRows.map Grid.ofRows
private theorem box26376_14_gram16_right_eq : splitChild? row26376Orientation.signs box26376_14_gram16_run64 0 0 3 11 (-57104353171212) true = box26376_14_gram16_right := by decide +kernel

private def box26376_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram16_left.bind (run row26376Orientation.signs 27 0xb06460a2a062a6b1a2b1a0b1b2a1ba81b2616031a62121b0a6b8a297a1b563b46194a9b396b386b381b3ba8392b1b261b431b03121b0))).map Grid.toRows)
private def box26376_14_gram17_run0 : Option (Grid 12) := box26376_14_gram17_run0Rows.map Grid.ofRows
private theorem box26376_14_gram17_run0_eq : (box26376_14_gram16_left.bind (run row26376Orientation.signs 27 0xb06460a2a062a6b1a2b1a0b1b2a1ba81b2616031a62121b0a6b8a297a1b563b46194a9b396b386b381b3ba8392b1b261b431b03121b0)) = box26376_14_gram17_run0 := by decide +kernel

private theorem box26376_14_gram17_run : box26376_14_gram16_left.bind (run row26376Orientation.signs 27 0xb06460a2a062a6b1a2b1a0b1b2a1ba81b2616031a62121b0a6b8a297a1b563b46194a9b396b386b381b3ba8392b1b261b431b03121b0) = box26376_14_gram17_run0 :=
  box26376_14_gram17_run0_eq

def box26376_14_gram17 : Tree 12 := .close 27 0xb06460a2a062a6b1a2b1a0b1b2a1ba81b2616031a62121b0a6b8a297a1b563b46194a9b396b386b381b3ba8392b1b261b431b03121b0
private theorem box26376_14_gram17_checked : box26376_14_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box26376_14_gram17_run (by decide +kernel)

private def box26376_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram16_right.bind (run row26376Orientation.signs 13 0x321032b921b992a7a2b1ba81b26121b0b21081b3b261b03121b0))).map Grid.toRows)
private def box26376_14_gram18_run0 : Option (Grid 12) := box26376_14_gram18_run0Rows.map Grid.ofRows
private theorem box26376_14_gram18_run0_eq : (box26376_14_gram16_right.bind (run row26376Orientation.signs 13 0x321032b921b992a7a2b1ba81b26121b0b21081b3b261b03121b0)) = box26376_14_gram18_run0 := by decide +kernel

private theorem box26376_14_gram18_run : box26376_14_gram16_right.bind (run row26376Orientation.signs 13 0x321032b921b992a7a2b1ba81b26121b0b21081b3b261b03121b0) = box26376_14_gram18_run0 :=
  box26376_14_gram18_run0_eq

def box26376_14_gram18 : Tree 12 := .close 13 0x321032b921b992a7a2b1ba81b26121b0b21081b3b261b03121b0
private theorem box26376_14_gram18_checked : box26376_14_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram18_run (by decide +kernel)

def box26376_14_gram16 : Tree 12 := .split 77 0xb26121b0b26121b0b9a5a395619496b3a9b1b261a651934121b092a7a297b9a591a5619496b3a9b1b261ba51934121b092a7a297a1b5b9a591a5a9b1ba81b261ba5121b0a1b5619496b38143ba81b26121b063b4619496b384b38143b261b490b9a563b4619496b384b3a9b193419041b490a3b8b9a591a5a9b1ba519041a1b591a5ba81a1b58143ba8121b0b21063b484b381b353b1b431b031 3 11 (-57104353171212) box26376_14_gram17 box26376_14_gram18
private theorem box26376_14_gram16_checked : box26376_14_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram16_run box26376_14_gram16_left_eq box26376_14_gram16_right_eq box26376_14_gram17_checked box26376_14_gram18_checked

def box26376_14_gram14 : Tree 12 := .split 11 0xb9a5b093a9b1a1b5ba81814363b484b391b3b493b431 1 11 (74832909896588) box26376_14_gram15 box26376_14_gram16
private theorem box26376_14_gram14_checked : box26376_14_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram14_run box26376_14_gram14_left_eq box26376_14_gram14_right_eq box26376_14_gram15_checked box26376_14_gram16_checked

private def box26376_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram13_right.bind (run row26376Orientation.signs 32 0x32909240324092304230321092a742b693b4a9b1a2b132b1b26121402130b21042b632b663b490b4619496b391b3b493b94321b0b21093b463b4b493b431b031))).map Grid.toRows)
private def box26376_14_gram19_run0 : Option (Grid 12) := box26376_14_gram19_run0Rows.map Grid.ofRows
private theorem box26376_14_gram19_run0_eq : (box26376_14_gram13_right.bind (run row26376Orientation.signs 32 0x32909240324092304230321092a742b693b4a9b1a2b132b1b26121402130b21042b632b663b490b4619496b391b3b493b94321b0b21093b463b4b493b431b031)) = box26376_14_gram19_run0 := by decide +kernel

private theorem box26376_14_gram19_run : box26376_14_gram13_right.bind (run row26376Orientation.signs 32 0x32909240324092304230321092a742b693b4a9b1a2b132b1b26121402130b21042b632b663b490b4619496b391b3b493b94321b0b21093b463b4b493b431b031) = box26376_14_gram19_run0 :=
  box26376_14_gram19_run0_eq

def box26376_14_gram19 : Tree 12 := .close 32 0x32909240324092304230321092a742b693b4a9b1a2b132b1b26121402130b21042b632b663b490b4619496b391b3b493b94321b0b21093b463b4b493b431b031
private theorem box26376_14_gram19_checked : box26376_14_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box26376_14_gram19_run (by decide +kernel)

def box26376_14_gram13 : Tree 12 := .split 4 0xa0b59041ba51b031 3 11 (-47662356200378) box26376_14_gram14 box26376_14_gram19
private theorem box26376_14_gram13_checked : box26376_14_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram13_run box26376_14_gram13_left_eq box26376_14_gram13_right_eq box26376_14_gram14_checked box26376_14_gram19_checked

def box26376_14_gram11 : Tree 12 := .split 1 0x91b3 1 11 (61557314920769) box26376_14_gram12 box26376_14_gram13
private theorem box26376_14_gram11_checked : box26376_14_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box26376_14_gram11_run box26376_14_gram11_left_eq box26376_14_gram11_right_eq box26376_14_gram12_checked box26376_14_gram13_checked

def box26376_14_gram5 : Tree 12 := .split 6 0xa395a9b1b06191b5b1a5ba81 3 11 (-66546350142046) box26376_14_gram6 box26376_14_gram11
theorem box26376_14_gram5_checked : box26376_14_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_14_gram5_run box26376_14_gram5_left_eq box26376_14_gram5_right_eq box26376_14_gram6_checked box26376_14_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
