module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

/-! # Gram checks for row 26376 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram4_left.bind (run row26376Orientation.signs 7 0xb061ba51a1b5b1a5a395a9b1ba81))).map Grid.toRows)
private def box26376_11_gram5_run0 : Option (Grid 12) := box26376_11_gram5_run0Rows.map Grid.ofRows
private theorem box26376_11_gram5_run0_eq : (box26376_11_gram4_left.bind (run row26376Orientation.signs 7 0xb061ba51a1b5b1a5a395a9b1ba81)) = box26376_11_gram5_run0 := by decide +kernel

private theorem box26376_11_gram5_run : box26376_11_gram4_left.bind (run row26376Orientation.signs 7 0xb061ba51a1b5b1a5a395a9b1ba81) = box26376_11_gram5_run0 :=
  box26376_11_gram5_run0_eq

private def box26376_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram5_run0 0 0 3 11 (-61129148327641) false).map Grid.toRows)
private def box26376_11_gram5_left : Option (Grid 12) := box26376_11_gram5_leftRows.map Grid.ofRows
private theorem box26376_11_gram5_left_eq : splitChild? row26376Orientation.signs box26376_11_gram5_run0 0 0 3 11 (-61129148327641) false = box26376_11_gram5_left := by decide +kernel

private def box26376_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram5_run0 0 0 3 11 (-61129148327641) true).map Grid.toRows)
private def box26376_11_gram5_right : Option (Grid 12) := box26376_11_gram5_rightRows.map Grid.ofRows
private theorem box26376_11_gram5_right_eq : splitChild? row26376Orientation.signs box26376_11_gram5_run0 0 0 3 11 (-61129148327641) true = box26376_11_gram5_right := by decide +kernel

private def box26376_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram5_left.bind (run row26376Orientation.signs 1 0xb3a8))).map Grid.toRows)
private def box26376_11_gram6_run0 : Option (Grid 12) := box26376_11_gram6_run0Rows.map Grid.ofRows
private theorem box26376_11_gram6_run0_eq : (box26376_11_gram5_left.bind (run row26376Orientation.signs 1 0xb3a8)) = box26376_11_gram6_run0 := by decide +kernel

private theorem box26376_11_gram6_run : box26376_11_gram5_left.bind (run row26376Orientation.signs 1 0xb3a8) = box26376_11_gram6_run0 :=
  box26376_11_gram6_run0_eq

private def box26376_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram6_run0 0 0 1 11 (67202779969689) false).map Grid.toRows)
private def box26376_11_gram6_left : Option (Grid 12) := box26376_11_gram6_leftRows.map Grid.ofRows
private theorem box26376_11_gram6_left_eq : splitChild? row26376Orientation.signs box26376_11_gram6_run0 0 0 1 11 (67202779969689) false = box26376_11_gram6_left := by decide +kernel

private def box26376_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram6_run0 0 0 1 11 (67202779969689) true).map Grid.toRows)
private def box26376_11_gram6_right : Option (Grid 12) := box26376_11_gram6_rightRows.map Grid.ofRows
private theorem box26376_11_gram6_right_eq : splitChild? row26376Orientation.signs box26376_11_gram6_run0 0 0 1 11 (67202779969689) true = box26376_11_gram6_right := by decide +kernel

private def box26376_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51))).map Grid.toRows)
private def box26376_11_gram7_run0 : Option (Grid 12) := box26376_11_gram7_run0Rows.map Grid.ofRows
private theorem box26376_11_gram7_run0_eq : (box26376_11_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51)) = box26376_11_gram7_run0 := by decide +kernel

private theorem box26376_11_gram7_run : box26376_11_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51) = box26376_11_gram7_run0 :=
  box26376_11_gram7_run0_eq

def box26376_11_gram7 : Tree 12 := .close 6 0xb3a9a3b8b3a8b9a5ba81ba51
private theorem box26376_11_gram7_checked : box26376_11_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram7_run (by decide +kernel)

private def box26376_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram6_right.bind (run row26376Orientation.signs 20 0xb3a9a3b8ba93a95393baa3b8b9a5a9b3ba83ba51b3a8a1b5a395ba8353b1a3b8b3a8a39553b1ba51))).map Grid.toRows)
private def box26376_11_gram8_run0 : Option (Grid 12) := box26376_11_gram8_run0Rows.map Grid.ofRows
private theorem box26376_11_gram8_run0_eq : (box26376_11_gram6_right.bind (run row26376Orientation.signs 20 0xb3a9a3b8ba93a95393baa3b8b9a5a9b3ba83ba51b3a8a1b5a395ba8353b1a3b8b3a8a39553b1ba51)) = box26376_11_gram8_run0 := by decide +kernel

private theorem box26376_11_gram8_run : box26376_11_gram6_right.bind (run row26376Orientation.signs 20 0xb3a9a3b8ba93a95393baa3b8b9a5a9b3ba83ba51b3a8a1b5a395ba8353b1a3b8b3a8a39553b1ba51) = box26376_11_gram8_run0 :=
  box26376_11_gram8_run0_eq

def box26376_11_gram8 : Tree 12 := .close 20 0xb3a9a3b8ba93a95393baa3b8b9a5a9b3ba83ba51b3a8a1b5a395ba8353b1a3b8b3a8a39553b1ba51
private theorem box26376_11_gram8_checked : box26376_11_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram8_run (by decide +kernel)

def box26376_11_gram6 : Tree 12 := .split 1 0xb3a8 1 11 (67202779969689) box26376_11_gram7 box26376_11_gram8
private theorem box26376_11_gram6_checked : box26376_11_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram6_run box26376_11_gram6_left_eq box26376_11_gram6_right_eq box26376_11_gram7_checked box26376_11_gram8_checked

private def box26376_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram5_right.bind (run row26376Orientation.signs 9 0xb9a5a9b12160b9a5a9b163b491b3b493b431))).map Grid.toRows)
private def box26376_11_gram9_run0 : Option (Grid 12) := box26376_11_gram9_run0Rows.map Grid.ofRows
private theorem box26376_11_gram9_run0_eq : (box26376_11_gram5_right.bind (run row26376Orientation.signs 9 0xb9a5a9b12160b9a5a9b163b491b3b493b431)) = box26376_11_gram9_run0 := by decide +kernel

private theorem box26376_11_gram9_run : box26376_11_gram5_right.bind (run row26376Orientation.signs 9 0xb9a5a9b12160b9a5a9b163b491b3b493b431) = box26376_11_gram9_run0 :=
  box26376_11_gram9_run0_eq

private def box26376_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram9_run0 0 0 1 11 (66051908547584) false).map Grid.toRows)
private def box26376_11_gram9_left : Option (Grid 12) := box26376_11_gram9_leftRows.map Grid.ofRows
private theorem box26376_11_gram9_left_eq : splitChild? row26376Orientation.signs box26376_11_gram9_run0 0 0 1 11 (66051908547584) false = box26376_11_gram9_left := by decide +kernel

private def box26376_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram9_run0 0 0 1 11 (66051908547584) true).map Grid.toRows)
private def box26376_11_gram9_right : Option (Grid 12) := box26376_11_gram9_rightRows.map Grid.ofRows
private theorem box26376_11_gram9_right_eq : splitChild? row26376Orientation.signs box26376_11_gram9_run0 0 0 1 11 (66051908547584) true = box26376_11_gram9_right := by decide +kernel

private def box26376_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram9_left.bind (run row26376Orientation.signs 10 0xb3a9a3b893b4b394b493a9b193b1ba81ba51b431))).map Grid.toRows)
private def box26376_11_gram10_run0 : Option (Grid 12) := box26376_11_gram10_run0Rows.map Grid.ofRows
private theorem box26376_11_gram10_run0_eq : (box26376_11_gram9_left.bind (run row26376Orientation.signs 10 0xb3a9a3b893b4b394b493a9b193b1ba81ba51b431)) = box26376_11_gram10_run0 := by decide +kernel

private theorem box26376_11_gram10_run : box26376_11_gram9_left.bind (run row26376Orientation.signs 10 0xb3a9a3b893b4b394b493a9b193b1ba81ba51b431) = box26376_11_gram10_run0 :=
  box26376_11_gram10_run0_eq

def box26376_11_gram10 : Tree 12 := .close 10 0xb3a9a3b893b4b394b493a9b193b1ba81ba51b431
private theorem box26376_11_gram10_checked : box26376_11_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram10_run (by decide +kernel)

private def box26376_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram9_right.bind (run row26376Orientation.signs 9 0x321092a7a297b9a5a9b1b21063b1ba51b031))).map Grid.toRows)
private def box26376_11_gram11_run0 : Option (Grid 12) := box26376_11_gram11_run0Rows.map Grid.ofRows
private theorem box26376_11_gram11_run0_eq : (box26376_11_gram9_right.bind (run row26376Orientation.signs 9 0x321092a7a297b9a5a9b1b21063b1ba51b031)) = box26376_11_gram11_run0 := by decide +kernel

private theorem box26376_11_gram11_run : box26376_11_gram9_right.bind (run row26376Orientation.signs 9 0x321092a7a297b9a5a9b1b21063b1ba51b031) = box26376_11_gram11_run0 :=
  box26376_11_gram11_run0_eq

private def box26376_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram11_run0 0 0 3 11 (-43312559366370) false).map Grid.toRows)
private def box26376_11_gram11_left : Option (Grid 12) := box26376_11_gram11_leftRows.map Grid.ofRows
private theorem box26376_11_gram11_left_eq : splitChild? row26376Orientation.signs box26376_11_gram11_run0 0 0 3 11 (-43312559366370) false = box26376_11_gram11_left := by decide +kernel

private def box26376_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram11_run0 0 0 3 11 (-43312559366370) true).map Grid.toRows)
private def box26376_11_gram11_right : Option (Grid 12) := box26376_11_gram11_rightRows.map Grid.ofRows
private theorem box26376_11_gram11_right_eq : splitChild? row26376Orientation.signs box26376_11_gram11_run0 0 0 3 11 (-43312559366370) true = box26376_11_gram11_right := by decide +kernel

private def box26376_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram11_left.bind (run row26376Orientation.signs 16 0xa297a9b1a2b192b1ba81b2612140213042b632b663b4619496b381b3b493b431))).map Grid.toRows)
private def box26376_11_gram12_run0 : Option (Grid 12) := box26376_11_gram12_run0Rows.map Grid.ofRows
private theorem box26376_11_gram12_run0_eq : (box26376_11_gram11_left.bind (run row26376Orientation.signs 16 0xa297a9b1a2b192b1ba81b2612140213042b632b663b4619496b381b3b493b431)) = box26376_11_gram12_run0 := by decide +kernel

private theorem box26376_11_gram12_run : box26376_11_gram11_left.bind (run row26376Orientation.signs 16 0xa297a9b1a2b192b1ba81b2612140213042b632b663b4619496b381b3b493b431) = box26376_11_gram12_run0 :=
  box26376_11_gram12_run0_eq

def box26376_11_gram12 : Tree 12 := .close 16 0xa297a9b1a2b192b1ba81b2612140213042b632b663b4619496b381b3b493b431
private theorem box26376_11_gram12_checked : box26376_11_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram12_run (by decide +kernel)

private def box26376_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram11_right.bind (run row26376Orientation.signs 14 0xa297a9b1a2b1b261914021409230213042b632b690b463b1b431b031))).map Grid.toRows)
private def box26376_11_gram13_run0 : Option (Grid 12) := box26376_11_gram13_run0Rows.map Grid.ofRows
private theorem box26376_11_gram13_run0_eq : (box26376_11_gram11_right.bind (run row26376Orientation.signs 14 0xa297a9b1a2b1b261914021409230213042b632b690b463b1b431b031)) = box26376_11_gram13_run0 := by decide +kernel

private theorem box26376_11_gram13_run : box26376_11_gram11_right.bind (run row26376Orientation.signs 14 0xa297a9b1a2b1b261914021409230213042b632b690b463b1b431b031) = box26376_11_gram13_run0 :=
  box26376_11_gram13_run0_eq

def box26376_11_gram13 : Tree 12 := .close 14 0xa297a9b1a2b1b261914021409230213042b632b690b463b1b431b031
private theorem box26376_11_gram13_checked : box26376_11_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram13_run (by decide +kernel)

def box26376_11_gram11 : Tree 12 := .split 9 0x321092a7a297b9a5a9b1b21063b1ba51b031 3 11 (-43312559366370) box26376_11_gram12 box26376_11_gram13
private theorem box26376_11_gram11_checked : box26376_11_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram11_run box26376_11_gram11_left_eq box26376_11_gram11_right_eq box26376_11_gram12_checked box26376_11_gram13_checked

def box26376_11_gram9 : Tree 12 := .split 9 0xb9a5a9b12160b9a5a9b163b491b3b493b431 1 11 (66051908547584) box26376_11_gram10 box26376_11_gram11
private theorem box26376_11_gram9_checked : box26376_11_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram9_run box26376_11_gram9_left_eq box26376_11_gram9_right_eq box26376_11_gram10_checked box26376_11_gram11_checked

def box26376_11_gram5 : Tree 12 := .split 7 0xb061ba51a1b5b1a5a395a9b1ba81 3 11 (-61129148327641) box26376_11_gram6 box26376_11_gram9
theorem box26376_11_gram5_checked : box26376_11_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram5_run box26376_11_gram5_left_eq box26376_11_gram5_right_eq box26376_11_gram6_checked box26376_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
