module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08.Bounds

/-! # Gram checks for row 26376 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram4_left.bind (run row26376Orientation.signs 20 0x2160b3a892a7a297b9a5a3959341904191a5a083a9b1ba51b041a6b5a1b591b5b1a5a395a9b1ba81))).map Grid.toRows)
private def box26376_8_gram5_run0 : Option (Grid 12) := box26376_8_gram5_run0Rows.map Grid.ofRows
private theorem box26376_8_gram5_run0_eq : (box26376_8_gram4_left.bind (run row26376Orientation.signs 20 0x2160b3a892a7a297b9a5a3959341904191a5a083a9b1ba51b041a6b5a1b591b5b1a5a395a9b1ba81)) = box26376_8_gram5_run0 := by decide +kernel

private theorem box26376_8_gram5_run : box26376_8_gram4_left.bind (run row26376Orientation.signs 20 0x2160b3a892a7a297b9a5a3959341904191a5a083a9b1ba51b041a6b5a1b591b5b1a5a395a9b1ba81) = box26376_8_gram5_run0 :=
  box26376_8_gram5_run0_eq

private def box26376_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram5_run0 0 0 3 11 (-52821374518315) false).map Grid.toRows)
private def box26376_8_gram5_left : Option (Grid 12) := box26376_8_gram5_leftRows.map Grid.ofRows
private theorem box26376_8_gram5_left_eq : splitChild? row26376Orientation.signs box26376_8_gram5_run0 0 0 3 11 (-52821374518315) false = box26376_8_gram5_left := by decide +kernel

private def box26376_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram5_run0 0 0 3 11 (-52821374518315) true).map Grid.toRows)
private def box26376_8_gram5_right : Option (Grid 12) := box26376_8_gram5_rightRows.map Grid.ofRows
private theorem box26376_8_gram5_right_eq : splitChild? row26376Orientation.signs box26376_8_gram5_run0 0 0 3 11 (-52821374518315) true = box26376_8_gram5_right := by decide +kernel

private def box26376_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram5_left.bind (run row26376Orientation.signs 13 0x92a7a29792a7a29792a7a29792a7a297a9b3a031a0b9a3b8b093))).map Grid.toRows)
private def box26376_8_gram6_run0 : Option (Grid 12) := box26376_8_gram6_run0Rows.map Grid.ofRows
private theorem box26376_8_gram6_run0_eq : (box26376_8_gram5_left.bind (run row26376Orientation.signs 13 0x92a7a29792a7a29792a7a29792a7a297a9b3a031a0b9a3b8b093)) = box26376_8_gram6_run0 := by decide +kernel

private theorem box26376_8_gram6_run : box26376_8_gram5_left.bind (run row26376Orientation.signs 13 0x92a7a29792a7a29792a7a29792a7a297a9b3a031a0b9a3b8b093) = box26376_8_gram6_run0 :=
  box26376_8_gram6_run0_eq

private def box26376_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram6_run0 0 0 1 11 (69005406845206) false).map Grid.toRows)
private def box26376_8_gram6_left : Option (Grid 12) := box26376_8_gram6_leftRows.map Grid.ofRows
private theorem box26376_8_gram6_left_eq : splitChild? row26376Orientation.signs box26376_8_gram6_run0 0 0 1 11 (69005406845206) false = box26376_8_gram6_left := by decide +kernel

private def box26376_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_8_gram6_run0 0 0 1 11 (69005406845206) true).map Grid.toRows)
private def box26376_8_gram6_right : Option (Grid 12) := box26376_8_gram6_rightRows.map Grid.ofRows
private theorem box26376_8_gram6_right_eq : splitChild? row26376Orientation.signs box26376_8_gram6_run0 0 0 1 11 (69005406845206) true = box26376_8_gram6_right := by decide +kernel

private def box26376_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram6_left.bind (run row26376Orientation.signs 3 0xb3a9a3b8ba51))).map Grid.toRows)
private def box26376_8_gram7_run0 : Option (Grid 12) := box26376_8_gram7_run0Rows.map Grid.ofRows
private theorem box26376_8_gram7_run0_eq : (box26376_8_gram6_left.bind (run row26376Orientation.signs 3 0xb3a9a3b8ba51)) = box26376_8_gram7_run0 := by decide +kernel

private theorem box26376_8_gram7_run : box26376_8_gram6_left.bind (run row26376Orientation.signs 3 0xb3a9a3b8ba51) = box26376_8_gram7_run0 :=
  box26376_8_gram7_run0_eq

def box26376_8_gram7 : Tree 12 := .close 3 0xb3a9a3b8ba51
private theorem box26376_8_gram7_checked : box26376_8_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_8_gram7_run (by decide +kernel)

private def box26376_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram6_right.bind (run row26376Orientation.signs 32 0xa062a042a6b1a2b1a0b1b261ba51ba31a431b031b2902130a620a3b8b3a842b632b6a1b5b9a5a39563b46194609496b3a4b3ba93b293ba83a95363b153b1a0b1b431a431b031a03132a0a3b8b3a8b9a5a39563b4a95353b1a0b1ba51b431b031))).map Grid.toRows)
private def box26376_8_gram8_run0 : Option (Grid 12) := box26376_8_gram8_run0Rows.map Grid.ofRows
private theorem box26376_8_gram8_run0_eq : (box26376_8_gram6_right.bind (run row26376Orientation.signs 32 0xa062a042a6b1a2b1a0b1b261ba51ba31a431b031b2902130a620a3b8b3a842b632b6a1b5b9a5a39563b46194609496b3a4b3ba93b293ba83a95363b153b1a0b1b431a431b031a03132a0a3b8b3a8b9a5a39563b4a95353b1a0b1ba51b431b031)) = box26376_8_gram8_run0 := by decide +kernel

private def box26376_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram8_run0.bind (run row26376Orientation.signs 16 0xa062a042a6b1a2b1a0b1b261ba51ba31a431b031b2902130a620a3b8b3a842b6))).map Grid.toRows)
private def box26376_8_gram8_run32 : Option (Grid 12) := box26376_8_gram8_run32Rows.map Grid.ofRows
private theorem box26376_8_gram8_run32_eq : (box26376_8_gram8_run0.bind (run row26376Orientation.signs 16 0xa062a042a6b1a2b1a0b1b261ba51ba31a431b031b2902130a620a3b8b3a842b6)) = box26376_8_gram8_run32 := by decide +kernel

private theorem box26376_8_gram8_run : box26376_8_gram6_right.bind (run row26376Orientation.signs 48 0xa062a042a6b1a2b1a0b1b261ba51ba31a431b031b2902130a620a3b8b3a842b632b6a1b5b9a5a39563b46194609496b3a4b3ba93b293ba83a95363b153b1a0b1b431a431b031a03132a0a3b8b3a8b9a5a39563b4a95353b1a0b1ba51b431b031) = box26376_8_gram8_run32 :=
  run_from_eq row26376Orientation.signs 32 16 0xa062a042a6b1a2b1a0b1b261ba51ba31a431b031b2902130a620a3b8b3a842b632b6a1b5b9a5a39563b46194609496b3a4b3ba93b293ba83a95363b153b1a0b1b431a431b031a03132a0a3b8b3a8b9a5a39563b4a95353b1a0b1ba51b431b031 box26376_8_gram8_run0_eq (box26376_8_gram8_run32_eq)

def box26376_8_gram8 : Tree 12 := .close 48 0xa062a042a6b1a2b1a0b1b261ba51ba31a431b031b2902130a620a3b8b3a842b632b6a1b5b9a5a39563b46194609496b3a4b3ba93b293ba83a95363b153b1a0b1b431a431b031a03132a0a3b8b3a8b9a5a39563b4a95353b1a0b1ba51b431b031
private theorem box26376_8_gram8_checked : box26376_8_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box26376_8_gram8_run (by decide +kernel)

def box26376_8_gram6 : Tree 12 := .split 13 0x92a7a29792a7a29792a7a29792a7a297a9b3a031a0b9a3b8b093 1 11 (69005406845206) box26376_8_gram7 box26376_8_gram8
private theorem box26376_8_gram6_checked : box26376_8_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box26376_8_gram6_run box26376_8_gram6_left_eq box26376_8_gram6_right_eq box26376_8_gram7_checked box26376_8_gram8_checked

private def box26376_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_8_gram5_right.bind (run row26376Orientation.signs 14 0xa972a2b1b26192302130321032b6619496b363b1b21063b4b431b031))).map Grid.toRows)
private def box26376_8_gram9_run0 : Option (Grid 12) := box26376_8_gram9_run0Rows.map Grid.ofRows
private theorem box26376_8_gram9_run0_eq : (box26376_8_gram5_right.bind (run row26376Orientation.signs 14 0xa972a2b1b26192302130321032b6619496b363b1b21063b4b431b031)) = box26376_8_gram9_run0 := by decide +kernel

private theorem box26376_8_gram9_run : box26376_8_gram5_right.bind (run row26376Orientation.signs 14 0xa972a2b1b26192302130321032b6619496b363b1b21063b4b431b031) = box26376_8_gram9_run0 :=
  box26376_8_gram9_run0_eq

def box26376_8_gram9 : Tree 12 := .close 14 0xa972a2b1b26192302130321032b6619496b363b1b21063b4b431b031
private theorem box26376_8_gram9_checked : box26376_8_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box26376_8_gram9_run (by decide +kernel)

def box26376_8_gram5 : Tree 12 := .split 20 0x2160b3a892a7a297b9a5a3959341904191a5a083a9b1ba51b041a6b5a1b591b5b1a5a395a9b1ba81 3 11 (-52821374518315) box26376_8_gram6 box26376_8_gram9
theorem box26376_8_gram5_checked : box26376_8_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_8_gram5_run box26376_8_gram5_left_eq box26376_8_gram5_right_eq box26376_8_gram6_checked box26376_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
