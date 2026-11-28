module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram653_right.bind (run row30328Orientation.signs 9 0x72b5b2a072a0a0b5b0a565a7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_30_gram661_run0 : Option (Grid 12) := box30328_30_gram661_run0Rows.map Grid.ofRows
private theorem box30328_30_gram661_run0_eq : (box30328_30_gram653_right.bind (run row30328Orientation.signs 9 0x72b5b2a072a0a0b5b0a565a7b0a7a0b5ba75)) = box30328_30_gram661_run0 := by decide +kernel

private theorem box30328_30_gram661_run : box30328_30_gram653_right.bind (run row30328Orientation.signs 9 0x72b5b2a072a0a0b5b0a565a7b0a7a0b5ba75) = box30328_30_gram661_run0 :=
  box30328_30_gram661_run0_eq

private def box30328_30_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram661_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram661_left : Option (Grid 12) := box30328_30_gram661_leftRows.map Grid.ofRows
private theorem box30328_30_gram661_left_eq : splitChild? row30328Orientation.signs box30328_30_gram661_run0 0 0 0 7 (108467895340888) false = box30328_30_gram661_left := by decide +kernel

private def box30328_30_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram661_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram661_right : Option (Grid 12) := box30328_30_gram661_rightRows.map Grid.ofRows
private theorem box30328_30_gram661_right_eq : splitChild? row30328Orientation.signs box30328_30_gram661_run0 0 0 0 7 (108467895340888) true = box30328_30_gram661_right := by decide +kernel

private def box30328_30_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram661_left.bind (run row30328Orientation.signs 4 0x6372b05272a03270))).map Grid.toRows)
private def box30328_30_gram662_run0 : Option (Grid 12) := box30328_30_gram662_run0Rows.map Grid.ofRows
private theorem box30328_30_gram662_run0_eq : (box30328_30_gram661_left.bind (run row30328Orientation.signs 4 0x6372b05272a03270)) = box30328_30_gram662_run0 := by decide +kernel

private theorem box30328_30_gram662_run : box30328_30_gram661_left.bind (run row30328Orientation.signs 4 0x6372b05272a03270) = box30328_30_gram662_run0 :=
  box30328_30_gram662_run0_eq

private def box30328_30_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram662_run0 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram662_left : Option (Grid 12) := box30328_30_gram662_leftRows.map Grid.ofRows
private theorem box30328_30_gram662_left_eq : splitChild? row30328Orientation.signs box30328_30_gram662_run0 0 0 0 5 (175832058244277) false = box30328_30_gram662_left := by decide +kernel

private def box30328_30_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram662_run0 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram662_right : Option (Grid 12) := box30328_30_gram662_rightRows.map Grid.ofRows
private theorem box30328_30_gram662_right_eq : splitChild? row30328Orientation.signs box30328_30_gram662_run0 0 0 0 5 (175832058244277) true = box30328_30_gram662_right := by decide +kernel

private def box30328_30_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram662_left.bind (run row30328Orientation.signs 5 0xb052b2a0a0b5b0522150))).map Grid.toRows)
private def box30328_30_gram663_run0 : Option (Grid 12) := box30328_30_gram663_run0Rows.map Grid.ofRows
private theorem box30328_30_gram663_run0_eq : (box30328_30_gram662_left.bind (run row30328Orientation.signs 5 0xb052b2a0a0b5b0522150)) = box30328_30_gram663_run0 := by decide +kernel

private theorem box30328_30_gram663_run : box30328_30_gram662_left.bind (run row30328Orientation.signs 5 0xb052b2a0a0b5b0522150) = box30328_30_gram663_run0 :=
  box30328_30_gram663_run0_eq

private def box30328_30_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram663_run0 0 0 5 7 (-140103213958555) false).map Grid.toRows)
private def box30328_30_gram663_left : Option (Grid 12) := box30328_30_gram663_leftRows.map Grid.ofRows
private theorem box30328_30_gram663_left_eq : splitChild? row30328Orientation.signs box30328_30_gram663_run0 0 0 5 7 (-140103213958555) false = box30328_30_gram663_left := by decide +kernel

private def box30328_30_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram663_run0 0 0 5 7 (-140103213958555) true).map Grid.toRows)
private def box30328_30_gram663_right : Option (Grid 12) := box30328_30_gram663_rightRows.map Grid.ofRows
private theorem box30328_30_gram663_right_eq : splitChild? row30328Orientation.signs box30328_30_gram663_run0 0 0 5 7 (-140103213958555) true = box30328_30_gram663_right := by decide +kernel

private def box30328_30_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram663_left.bind (run row30328Orientation.signs 32 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b88673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b310a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a063a2a2b572b5a0b5b1a571a5a875b052a1b0b2a03270a8b7b3a7a2b572b5a0b5b0a5ba758753b052b2a05370))).map Grid.toRows)
private def box30328_30_gram664_run0 : Option (Grid 12) := box30328_30_gram664_run0Rows.map Grid.ofRows
private theorem box30328_30_gram664_run0_eq : (box30328_30_gram663_left.bind (run row30328Orientation.signs 32 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b88673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b310a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a063a2a2b572b5a0b5b1a571a5a875b052a1b0b2a03270a8b7b3a7a2b572b5a0b5b0a5ba758753b052b2a05370)) = box30328_30_gram664_run0 := by decide +kernel

private def box30328_30_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram664_run0.bind (run row30328Orientation.signs 32 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b88673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b310a2b5a0b5b1a5b0a5))).map Grid.toRows)
private def box30328_30_gram664_run32 : Option (Grid 12) := box30328_30_gram664_run32Rows.map Grid.ofRows
private theorem box30328_30_gram664_run32_eq : (box30328_30_gram664_run0.bind (run row30328Orientation.signs 32 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b88673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b310a2b5a0b5b1a5b0a5)) = box30328_30_gram664_run32 := by decide +kernel

private def box30328_30_gram664_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram664_run32.bind (run row30328Orientation.signs 21 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b8867380733172))).map Grid.toRows)
private def box30328_30_gram664_run64 : Option (Grid 12) := box30328_30_gram664_run64Rows.map Grid.ofRows
private theorem box30328_30_gram664_run64_eq : (box30328_30_gram664_run32.bind (run row30328Orientation.signs 21 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b8867380733172)) = box30328_30_gram664_run64 := by decide +kernel

private theorem box30328_30_gram664_run : box30328_30_gram663_left.bind (run row30328Orientation.signs 85 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b88673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b310a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a063a2a2b572b5a0b5b1a571a5a875b052a1b0b2a03270a8b7b3a7a2b572b5a0b5b0a5ba758753b052b2a05370) = box30328_30_gram664_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b88673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b310a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a063a2a2b572b5a0b5b1a571a5a875b052a1b0b2a03270a8b7b3a7a2b572b5a0b5b0a5ba758753b052b2a05370 box30328_30_gram664_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b88673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b310a2b5a0b5b1a5b0a5 box30328_30_gram664_run32_eq (box30328_30_gram664_run64_eq))

private def box30328_30_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram664_run64 0 0 0 5 (170218378002328) false).map Grid.toRows)
private def box30328_30_gram664_left : Option (Grid 12) := box30328_30_gram664_leftRows.map Grid.ofRows
private theorem box30328_30_gram664_left_eq : splitChild? row30328Orientation.signs box30328_30_gram664_run64 0 0 0 5 (170218378002328) false = box30328_30_gram664_left := by decide +kernel

private def box30328_30_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram664_run64 0 0 0 5 (170218378002328) true).map Grid.toRows)
private def box30328_30_gram664_right : Option (Grid 12) := box30328_30_gram664_rightRows.map Grid.ofRows
private theorem box30328_30_gram664_right_eq : splitChild? row30328Orientation.signs box30328_30_gram664_run64 0 0 0 5 (170218378002328) true = box30328_30_gram664_right := by decide +kernel

private def box30328_30_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram664_left.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b686538253653282a0b370b3105310321063b882b6b1a5b0a5a17586738073b052a05187b0a1b0b2a031707120b310b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram665_run0 : Option (Grid 12) := box30328_30_gram665_run0Rows.map Grid.ofRows
private theorem box30328_30_gram665_run0_eq : (box30328_30_gram664_left.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b686538253653282a0b370b3105310321063b882b6b1a5b0a5a17586738073b052a05187b0a1b0b2a031707120b310b0a5b052a0512150)) = box30328_30_gram665_run0 := by decide +kernel

private def box30328_30_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram665_run0.bind (run row30328Orientation.signs 4 0x2065658360738653))).map Grid.toRows)
private def box30328_30_gram665_run32 : Option (Grid 12) := box30328_30_gram665_run32Rows.map Grid.ofRows
private theorem box30328_30_gram665_run32_eq : (box30328_30_gram665_run0.bind (run row30328Orientation.signs 4 0x2065658360738653)) = box30328_30_gram665_run32 := by decide +kernel

private theorem box30328_30_gram665_run : box30328_30_gram664_left.bind (run row30328Orientation.signs 36 0x206565836073865353828532653263b882b686538253653282a0b370b3105310321063b882b6b1a5b0a5a17586738073b052a05187b0a1b0b2a031707120b310b0a5b052a0512150) = box30328_30_gram665_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x206565836073865353828532653263b882b686538253653282a0b370b3105310321063b882b6b1a5b0a5a17586738073b052a05187b0a1b0b2a031707120b310b0a5b052a0512150 box30328_30_gram665_run0_eq (box30328_30_gram665_run32_eq)

def box30328_30_gram665 : Tree 12 := .close 36 0x206565836073865353828532653263b882b686538253653282a0b370b3105310321063b882b6b1a5b0a5a17586738073b052a05187b0a1b0b2a031707120b310b0a5b052a0512150
private theorem box30328_30_gram665_checked : box30328_30_gram665.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram664_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram665_run (by decide +kernel)

private def box30328_30_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram664_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b6b3a58675825365728732653282a072a0b3708730b3105310321063b8a8b782b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b0a586738073a8538753a37231726072b2a072a0637053702150b310))).map Grid.toRows)
private def box30328_30_gram666_run0 : Option (Grid 12) := box30328_30_gram666_run0Rows.map Grid.ofRows
private theorem box30328_30_gram666_run0_eq : (box30328_30_gram664_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b6b3a58675825365728732653282a072a0b3708730b3105310321063b8a8b782b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b0a586738073a8538753a37231726072b2a072a0637053702150b310)) = box30328_30_gram666_run0 := by decide +kernel

private def box30328_30_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram666_run0.bind (run row30328Orientation.signs 23 0x76535382653263b882b6b3a58675825365728732653282a072a0b3708730b3105310321063b8a8b782b6a2b5a0b5))).map Grid.toRows)
private def box30328_30_gram666_run32 : Option (Grid 12) := box30328_30_gram666_run32Rows.map Grid.ofRows
private theorem box30328_30_gram666_run32_eq : (box30328_30_gram666_run0.bind (run row30328Orientation.signs 23 0x76535382653263b882b6b3a58675825365728732653282a072a0b3708730b3105310321063b8a8b782b6a2b5a0b5)) = box30328_30_gram666_run32 := by decide +kernel

private theorem box30328_30_gram666_run : box30328_30_gram664_right.bind (run row30328Orientation.signs 55 0x76535382653263b882b6b3a58675825365728732653282a072a0b3708730b3105310321063b8a8b782b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b0a586738073a8538753a37231726072b2a072a0637053702150b310) = box30328_30_gram666_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x76535382653263b882b6b3a58675825365728732653282a072a0b3708730b3105310321063b8a8b782b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b0a586738073a8538753a37231726072b2a072a0637053702150b310 box30328_30_gram666_run0_eq (box30328_30_gram666_run32_eq)

def box30328_30_gram666 : Tree 12 := .close 55 0x76535382653263b882b6b3a58675825365728732653282a072a0b3708730b3105310321063b8a8b782b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b0a586738073a8538753a37231726072b2a072a0637053702150b310
private theorem box30328_30_gram666_checked : box30328_30_gram666.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram664_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram666_run (by decide +kernel)

def box30328_30_gram664 : Tree 12 := .split 85 0x63b8a2b5b1a5867331726072a05187b0a1b072a063703270b31063b8b0a58673b31063b88673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b310a2b5a0b5b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a063a2a2b572b5a0b5b1a571a5a875b052a1b0b2a03270a8b7b3a7a2b572b5a0b5b0a5ba758753b052b2a05370 0 5 (170218378002328) box30328_30_gram665 box30328_30_gram666
private theorem box30328_30_gram664_checked : box30328_30_gram664.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram663_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram664_run box30328_30_gram664_left_eq box30328_30_gram664_right_eq box30328_30_gram665_checked box30328_30_gram666_checked

private def box30328_30_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram663_right.bind (run row30328Orientation.signs 32 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b3105310321063b8a2b5b1a5b275a17586736072b052b071a05187b071b072a063703170b31063b8b1a58675b275a17580733172a0726072b052b071a05171b03270b3107210a2b5b1a571a5b275a17587653172b05272a032707120a2b572b571a5b275a1b072a065b765a7b3a7b2a6a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0))).map Grid.toRows)
private def box30328_30_gram667_run0 : Option (Grid 12) := box30328_30_gram667_run0Rows.map Grid.ofRows
private theorem box30328_30_gram667_run0_eq : (box30328_30_gram663_right.bind (run row30328Orientation.signs 32 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b3105310321063b8a2b5b1a5b275a17586736072b052b071a05187b071b072a063703170b31063b8b1a58675b275a17580733172a0726072b052b071a05171b03270b3107210a2b5b1a571a5b275a17587653172b05272a032707120a2b572b571a5b275a1b072a065b765a7b3a7b2a6a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0)) = box30328_30_gram667_run0 := by decide +kernel

private def box30328_30_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram667_run0.bind (run row30328Orientation.signs 32 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b3105310321063b8a2b5b1a5b275a17586736072b052b071a05187b071b072a063703170b31063b8b1a58675b275a17580733172a0726072b052b071a05171b03270))).map Grid.toRows)
private def box30328_30_gram667_run32 : Option (Grid 12) := box30328_30_gram667_run32Rows.map Grid.ofRows
private theorem box30328_30_gram667_run32_eq : (box30328_30_gram667_run0.bind (run row30328Orientation.signs 32 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b3105310321063b8a2b5b1a5b275a17586736072b052b071a05187b071b072a063703170b31063b8b1a58675b275a17580733172a0726072b052b071a05171b03270)) = box30328_30_gram667_run32 := by decide +kernel

private def box30328_30_gram667_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram667_run32.bind (run row30328Orientation.signs 32 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b310))).map Grid.toRows)
private def box30328_30_gram667_run64 : Option (Grid 12) := box30328_30_gram667_run64Rows.map Grid.ofRows
private theorem box30328_30_gram667_run64_eq : (box30328_30_gram667_run32.bind (run row30328Orientation.signs 32 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b310)) = box30328_30_gram667_run64 := by decide +kernel

private def box30328_30_gram667_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram667_run64.bind (run row30328Orientation.signs 1 0x2076))).map Grid.toRows)
private def box30328_30_gram667_run96 : Option (Grid 12) := box30328_30_gram667_run96Rows.map Grid.ofRows
private theorem box30328_30_gram667_run96_eq : (box30328_30_gram667_run64.bind (run row30328Orientation.signs 1 0x2076)) = box30328_30_gram667_run96 := by decide +kernel

private theorem box30328_30_gram667_run : box30328_30_gram663_right.bind (run row30328Orientation.signs 97 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b3105310321063b8a2b5b1a5b275a17586736072b052b071a05187b071b072a063703170b31063b8b1a58675b275a17580733172a0726072b052b071a05171b03270b3107210a2b5b1a571a5b275a17587653172b05272a032707120a2b572b571a5b275a1b072a065b765a7b3a7b2a6a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0) = box30328_30_gram667_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b3105310321063b8a2b5b1a5b275a17586736072b052b071a05187b071b072a063703170b31063b8b1a58675b275a17580733172a0726072b052b071a05171b03270b3107210a2b5b1a571a5b275a17587653172b05272a032707120a2b572b571a5b275a1b072a065b765a7b3a7b2a6a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0 box30328_30_gram667_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b3105310321063b8a2b5b1a5b275a17586736072b052b071a05187b071b072a063703170b31063b8b1a58675b275a17580733172a0726072b052b071a05171b03270 box30328_30_gram667_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b310 box30328_30_gram667_run64_eq (box30328_30_gram667_run96_eq)))

def box30328_30_gram667 : Tree 12 := .close 97 0x207676857285867582758765607387637263607287327632653272a063708730763063b882b680b6a2b5b2758073607387538653657260726532a05172a06370b3105310321063b8a2b5b1a5b275a17586736072b052b071a05187b071b072a063703170b31063b8b1a58675b275a17580733172a0726072b052b071a05171b03270b3107210a2b5b1a571a5b275a17587653172b05272a032707120a2b572b571a5b275a1b072a065b765a7b3a7b2a6a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0
private theorem box30328_30_gram667_checked : box30328_30_gram667.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram663_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram667_run (by decide +kernel)

def box30328_30_gram663 : Tree 12 := .split 5 0xb052b2a0a0b5b0522150 5 7 (-140103213958555) box30328_30_gram664 box30328_30_gram667
private theorem box30328_30_gram663_checked : box30328_30_gram663.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram662_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram663_run box30328_30_gram663_left_eq box30328_30_gram663_right_eq box30328_30_gram664_checked box30328_30_gram667_checked

private def box30328_30_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram662_right.bind (run row30328Orientation.signs 27 0xa1b071303120b376a2b5867363a2b05287b0b2a072a063703270a2b5a0b56072b052b2a072a0a2b572b5a0b5b052b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_30_gram668_run0 : Option (Grid 12) := box30328_30_gram668_run0Rows.map Grid.ofRows
private theorem box30328_30_gram668_run0_eq : (box30328_30_gram662_right.bind (run row30328Orientation.signs 27 0xa1b071303120b376a2b5867363a2b05287b0b2a072a063703270a2b5a0b56072b052b2a072a0a2b572b5a0b5b052b2a0a0b5b0a52150)) = box30328_30_gram668_run0 := by decide +kernel

private theorem box30328_30_gram668_run : box30328_30_gram662_right.bind (run row30328Orientation.signs 27 0xa1b071303120b376a2b5867363a2b05287b0b2a072a063703270a2b5a0b56072b052b2a072a0a2b572b5a0b5b052b2a0a0b5b0a52150) = box30328_30_gram668_run0 :=
  box30328_30_gram668_run0_eq

private def box30328_30_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram668_run0 0 0 5 7 (-140103213958555) false).map Grid.toRows)
private def box30328_30_gram668_left : Option (Grid 12) := box30328_30_gram668_leftRows.map Grid.ofRows
private theorem box30328_30_gram668_left_eq : splitChild? row30328Orientation.signs box30328_30_gram668_run0 0 0 5 7 (-140103213958555) false = box30328_30_gram668_left := by decide +kernel

private def box30328_30_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram668_run0 0 0 5 7 (-140103213958555) true).map Grid.toRows)
private def box30328_30_gram668_right : Option (Grid 12) := box30328_30_gram668_rightRows.map Grid.ofRows
private theorem box30328_30_gram668_right_eq : splitChild? row30328Orientation.signs box30328_30_gram668_run0 0 0 5 7 (-140103213958555) true = box30328_30_gram668_right := by decide +kernel

private def box30328_30_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram668_left.bind (run row30328Orientation.signs 32 0x706360526532637063b86587b3a586756073653287b08730b3105310321063b8b1a58673807365a2b052805287b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a8538753a37260725370327072507150))).map Grid.toRows)
private def box30328_30_gram669_run0 : Option (Grid 12) := box30328_30_gram669_run0Rows.map Grid.ofRows
private theorem box30328_30_gram669_run0_eq : (box30328_30_gram668_left.bind (run row30328Orientation.signs 32 0x706360526532637063b86587b3a586756073653287b08730b3105310321063b8b1a58673807365a2b052805287b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a8538753a37260725370327072507150)) = box30328_30_gram669_run0 := by decide +kernel

private def box30328_30_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram669_run0.bind (run row30328Orientation.signs 32 0x706360526532637063b86587b3a586756073653287b08730b3105310321063b8b1a58673807365a2b052805287b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b1a58673b3a26572))).map Grid.toRows)
private def box30328_30_gram669_run32 : Option (Grid 12) := box30328_30_gram669_run32Rows.map Grid.ofRows
private theorem box30328_30_gram669_run32_eq : (box30328_30_gram669_run0.bind (run row30328Orientation.signs 32 0x706360526532637063b86587b3a586756073653287b08730b3105310321063b8b1a58673807365a2b052805287b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b1a58673b3a26572)) = box30328_30_gram669_run32 := by decide +kernel

private def box30328_30_gram669_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram669_run32.bind (run row30328Orientation.signs 5 0x706360526532637063b8))).map Grid.toRows)
private def box30328_30_gram669_run64 : Option (Grid 12) := box30328_30_gram669_run64Rows.map Grid.ofRows
private theorem box30328_30_gram669_run64_eq : (box30328_30_gram669_run32.bind (run row30328Orientation.signs 5 0x706360526532637063b8)) = box30328_30_gram669_run64 := by decide +kernel

private theorem box30328_30_gram669_run : box30328_30_gram668_left.bind (run row30328Orientation.signs 69 0x706360526532637063b86587b3a586756073653287b08730b3105310321063b8b1a58673807365a2b052805287b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a8538753a37260725370327072507150) = box30328_30_gram669_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x706360526532637063b86587b3a586756073653287b08730b3105310321063b8b1a58673807365a2b052805287b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a8538753a37260725370327072507150 box30328_30_gram669_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x706360526532637063b86587b3a586756073653287b08730b3105310321063b8b1a58673807365a2b052805287b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b1a58673b3a26572 box30328_30_gram669_run32_eq (box30328_30_gram669_run64_eq))

def box30328_30_gram669 : Tree 12 := .close 69 0x706360526532637063b86587b3a586756073653287b08730b3105310321063b8b1a58673807365a2b052805287b0a1b0b2a082a063703170b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a8538753a37260725370327072507150
private theorem box30328_30_gram669_checked : box30328_30_gram669.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram668_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram669_run (by decide +kernel)

private def box30328_30_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram668_right.bind (run row30328Orientation.signs 32 0x708676858675876580736073876365726072875282a0637072608730652063b882b6a0b5867380736073a853805287b072a0b310531063b882b6a2b5b1a5867331726072b0528052a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370))).map Grid.toRows)
private def box30328_30_gram670_run0 : Option (Grid 12) := box30328_30_gram670_run0Rows.map Grid.ofRows
private theorem box30328_30_gram670_run0_eq : (box30328_30_gram668_right.bind (run row30328Orientation.signs 32 0x708676858675876580736073876365726072875282a0637072608730652063b882b6a0b5867380736073a853805287b072a0b310531063b882b6a2b5b1a5867331726072b0528052a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370)) = box30328_30_gram670_run0 := by decide +kernel

private def box30328_30_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram670_run0.bind (run row30328Orientation.signs 32 0x708676858675876580736073876365726072875282a0637072608730652063b882b6a0b5867380736073a853805287b072a0b310531063b882b6a2b5b1a5867331726072b0528052a1b0b2a082a072a06370))).map Grid.toRows)
private def box30328_30_gram670_run32 : Option (Grid 12) := box30328_30_gram670_run32Rows.map Grid.ofRows
private theorem box30328_30_gram670_run32_eq : (box30328_30_gram670_run0.bind (run row30328Orientation.signs 32 0x708676858675876580736073876365726072875282a0637072608730652063b882b6a0b5867380736073a853805287b072a0b310531063b882b6a2b5b1a5867331726072b0528052a1b0b2a082a072a06370)) = box30328_30_gram670_run32 := by decide +kernel

private def box30328_30_gram670_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram670_run32.bind (run row30328Orientation.signs 9 0x708676858675876580736073876365726072))).map Grid.toRows)
private def box30328_30_gram670_run64 : Option (Grid 12) := box30328_30_gram670_run64Rows.map Grid.ofRows
private theorem box30328_30_gram670_run64_eq : (box30328_30_gram670_run32.bind (run row30328Orientation.signs 9 0x708676858675876580736073876365726072)) = box30328_30_gram670_run64 := by decide +kernel

private theorem box30328_30_gram670_run : box30328_30_gram668_right.bind (run row30328Orientation.signs 73 0x708676858675876580736073876365726072875282a0637072608730652063b882b6a0b5867380736073a853805287b072a0b310531063b882b6a2b5b1a5867331726072b0528052a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370) = box30328_30_gram670_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x708676858675876580736073876365726072875282a0637072608730652063b882b6a0b5867380736073a853805287b072a0b310531063b882b6a2b5b1a5867331726072b0528052a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370 box30328_30_gram670_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x708676858675876580736073876365726072875282a0637072608730652063b882b6a0b5867380736073a853805287b072a0b310531063b882b6a2b5b1a5867331726072b0528052a1b0b2a082a072a06370 box30328_30_gram670_run32_eq (box30328_30_gram670_run64_eq))

def box30328_30_gram670 : Tree 12 := .close 73 0x708676858675876580736073876365726072875282a0637072608730652063b882b6a0b5867380736073a853805287b072a0b310531063b882b6a2b5b1a5867331726072b0528052a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370
private theorem box30328_30_gram670_checked : box30328_30_gram670.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram668_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram670_run (by decide +kernel)

def box30328_30_gram668 : Tree 12 := .split 27 0xa1b071303120b376a2b5867363a2b05287b0b2a072a063703270a2b5a0b56072b052b2a072a0a2b572b5a0b5b052b2a0a0b5b0a52150 5 7 (-140103213958555) box30328_30_gram669 box30328_30_gram670
private theorem box30328_30_gram668_checked : box30328_30_gram668.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram662_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram668_run box30328_30_gram668_left_eq box30328_30_gram668_right_eq box30328_30_gram669_checked box30328_30_gram670_checked

def box30328_30_gram662 : Tree 12 := .split 4 0x6372b05272a03270 0 5 (175832058244277) box30328_30_gram663 box30328_30_gram668
private theorem box30328_30_gram662_checked : box30328_30_gram662.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram661_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram662_run box30328_30_gram662_left_eq box30328_30_gram662_right_eq box30328_30_gram663_checked box30328_30_gram668_checked

private def box30328_30_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram661_right.bind (run row30328Orientation.signs 12 0x637063a2607272a0a2b5b2a0b0a7b0a5a073637232707230))).map Grid.toRows)
private def box30328_30_gram671_run0 : Option (Grid 12) := box30328_30_gram671_run0Rows.map Grid.ofRows
private theorem box30328_30_gram671_run0_eq : (box30328_30_gram661_right.bind (run row30328Orientation.signs 12 0x637063a2607272a0a2b5b2a0b0a7b0a5a073637232707230)) = box30328_30_gram671_run0 := by decide +kernel

private theorem box30328_30_gram671_run : box30328_30_gram661_right.bind (run row30328Orientation.signs 12 0x637063a2607272a0a2b5b2a0b0a7b0a5a073637232707230) = box30328_30_gram671_run0 :=
  box30328_30_gram671_run0_eq

private def box30328_30_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram671_run0 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram671_left : Option (Grid 12) := box30328_30_gram671_leftRows.map Grid.ofRows
private theorem box30328_30_gram671_left_eq : splitChild? row30328Orientation.signs box30328_30_gram671_run0 0 0 0 5 (175832058244277) false = box30328_30_gram671_left := by decide +kernel

private def box30328_30_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram671_run0 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram671_right : Option (Grid 12) := box30328_30_gram671_rightRows.map Grid.ofRows
private theorem box30328_30_gram671_right_eq : splitChild? row30328Orientation.signs box30328_30_gram671_run0 0 0 0 5 (175832058244277) true = box30328_30_gram671_right := by decide +kernel

private def box30328_30_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram671_left.bind (run row30328Orientation.signs 32 0x8073a853a672a37231726072b05287b0a1b0b2a072a032a0637071305310a8b7a2b5a0b58073a37231726072b05287b0b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b05253702150))).map Grid.toRows)
private def box30328_30_gram672_run0 : Option (Grid 12) := box30328_30_gram672_run0Rows.map Grid.ofRows
private theorem box30328_30_gram672_run0_eq : (box30328_30_gram671_left.bind (run row30328Orientation.signs 32 0x8073a853a672a37231726072b05287b0a1b0b2a072a032a0637071305310a8b7a2b5a0b58073a37231726072b05287b0b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b05253702150)) = box30328_30_gram672_run0 := by decide +kernel

private def box30328_30_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram672_run0.bind (run row30328Orientation.signs 10 0x8073a853a672a37231726072b05287b0a1b0b2a0))).map Grid.toRows)
private def box30328_30_gram672_run32 : Option (Grid 12) := box30328_30_gram672_run32Rows.map Grid.ofRows
private theorem box30328_30_gram672_run32_eq : (box30328_30_gram672_run0.bind (run row30328Orientation.signs 10 0x8073a853a672a37231726072b05287b0a1b0b2a0)) = box30328_30_gram672_run32 := by decide +kernel

private theorem box30328_30_gram672_run : box30328_30_gram671_left.bind (run row30328Orientation.signs 42 0x8073a853a672a37231726072b05287b0a1b0b2a072a032a0637071305310a8b7a2b5a0b58073a37231726072b05287b0b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b05253702150) = box30328_30_gram672_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x8073a853a672a37231726072b05287b0a1b0b2a072a032a0637071305310a8b7a2b5a0b58073a37231726072b05287b0b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b05253702150 box30328_30_gram672_run0_eq (box30328_30_gram672_run32_eq)

private def box30328_30_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram672_run32 0 0 5 7 (-140103213958555) false).map Grid.toRows)
private def box30328_30_gram672_left : Option (Grid 12) := box30328_30_gram672_leftRows.map Grid.ofRows
private theorem box30328_30_gram672_left_eq : splitChild? row30328Orientation.signs box30328_30_gram672_run32 0 0 5 7 (-140103213958555) false = box30328_30_gram672_left := by decide +kernel

private def box30328_30_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram672_run32 0 0 5 7 (-140103213958555) true).map Grid.toRows)
private def box30328_30_gram672_right : Option (Grid 12) := box30328_30_gram672_rightRows.map Grid.ofRows
private theorem box30328_30_gram672_right_eq : splitChild? row30328Orientation.signs box30328_30_gram672_run32 0 0 5 7 (-140103213958555) true = box30328_30_gram672_right := by decide +kernel

private def box30328_30_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram672_left.bind (run row30328Orientation.signs 32 0x87608730763063b8867587658073607380526052653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a853a372b052805287b0a1b0b2a082a072a032a063703170b31063b882b6a2b5a0b5b1a586738073a8536572a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7580738753a37286a0b3a032a053707150))).map Grid.toRows)
private def box30328_30_gram673_run0 : Option (Grid 12) := box30328_30_gram673_run0Rows.map Grid.ofRows
private theorem box30328_30_gram673_run0_eq : (box30328_30_gram672_left.bind (run row30328Orientation.signs 32 0x87608730763063b8867587658073607380526052653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a853a372b052805287b0a1b0b2a082a072a032a063703170b31063b882b6a2b5a0b5b1a586738073a8536572a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7580738753a37286a0b3a032a053707150)) = box30328_30_gram673_run0 := by decide +kernel

private def box30328_30_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram673_run0.bind (run row30328Orientation.signs 32 0x87608730763063b8867587658073607380526052653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a853a372b052805287b0a1b0b2a082a072a032a063703170b31063b882b6a2b5a0b5))).map Grid.toRows)
private def box30328_30_gram673_run32 : Option (Grid 12) := box30328_30_gram673_run32Rows.map Grid.ofRows
private theorem box30328_30_gram673_run32_eq : (box30328_30_gram673_run0.bind (run row30328Orientation.signs 32 0x87608730763063b8867587658073607380526052653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a853a372b052805287b0a1b0b2a082a072a032a063703170b31063b882b6a2b5a0b5)) = box30328_30_gram673_run32 := by decide +kernel

private def box30328_30_gram673_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram673_run32.bind (run row30328Orientation.signs 9 0x87608730763063b886758765807360738052))).map Grid.toRows)
private def box30328_30_gram673_run64 : Option (Grid 12) := box30328_30_gram673_run64Rows.map Grid.ofRows
private theorem box30328_30_gram673_run64_eq : (box30328_30_gram673_run32.bind (run row30328Orientation.signs 9 0x87608730763063b886758765807360738052)) = box30328_30_gram673_run64 := by decide +kernel

private theorem box30328_30_gram673_run : box30328_30_gram672_left.bind (run row30328Orientation.signs 73 0x87608730763063b8867587658073607380526052653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a853a372b052805287b0a1b0b2a082a072a032a063703170b31063b882b6a2b5a0b5b1a586738073a8536572a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7580738753a37286a0b3a032a053707150) = box30328_30_gram673_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x87608730763063b8867587658073607380526052653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a853a372b052805287b0a1b0b2a082a072a032a063703170b31063b882b6a2b5a0b5b1a586738073a8536572a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7580738753a37286a0b3a032a053707150 box30328_30_gram673_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x87608730763063b8867587658073607380526052653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a853a372b052805287b0a1b0b2a082a072a032a063703170b31063b882b6a2b5a0b5 box30328_30_gram673_run32_eq (box30328_30_gram673_run64_eq))

def box30328_30_gram673 : Tree 12 := .close 73 0x87608730763063b8867587658073607380526052653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a853a372b052805287b0a1b0b2a082a072a032a063703170b31063b882b6a2b5a0b5b1a586738073a8536572a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7580738753a37286a0b3a032a053707150
private theorem box30328_30_gram673_checked : box30328_30_gram673.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram672_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram673_run (by decide +kernel)

private def box30328_30_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram672_right.bind (run row30328Orientation.signs 32 0x827676857285867582758765726387327632653232a063708730531063b882b6a2b5a0b5b275607386536572a372b0528052653282a072a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673b3a2a37231726072b05287b0a1b072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b2756572a3723172b3a032a07130))).map Grid.toRows)
private def box30328_30_gram674_run0 : Option (Grid 12) := box30328_30_gram674_run0Rows.map Grid.ofRows
private theorem box30328_30_gram674_run0_eq : (box30328_30_gram672_right.bind (run row30328Orientation.signs 32 0x827676857285867582758765726387327632653232a063708730531063b882b6a2b5a0b5b275607386536572a372b0528052653282a072a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673b3a2a37231726072b05287b0a1b072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b2756572a3723172b3a032a07130)) = box30328_30_gram674_run0 := by decide +kernel

private def box30328_30_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram674_run0.bind (run row30328Orientation.signs 32 0x827676857285867582758765726387327632653232a063708730531063b882b6a2b5a0b5b275607386536572a372b0528052653282a072a032a063703170b310531063b853a782b6))).map Grid.toRows)
private def box30328_30_gram674_run32 : Option (Grid 12) := box30328_30_gram674_run32Rows.map Grid.ofRows
private theorem box30328_30_gram674_run32_eq : (box30328_30_gram674_run0.bind (run row30328Orientation.signs 32 0x827676857285867582758765726387327632653232a063708730531063b882b6a2b5a0b5b275607386536572a372b0528052653282a072a032a063703170b310531063b853a782b6)) = box30328_30_gram674_run32 := by decide +kernel

private def box30328_30_gram674_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram674_run32.bind (run row30328Orientation.signs 4 0x8276768572858675))).map Grid.toRows)
private def box30328_30_gram674_run64 : Option (Grid 12) := box30328_30_gram674_run64Rows.map Grid.ofRows
private theorem box30328_30_gram674_run64_eq : (box30328_30_gram674_run32.bind (run row30328Orientation.signs 4 0x8276768572858675)) = box30328_30_gram674_run64 := by decide +kernel

private theorem box30328_30_gram674_run : box30328_30_gram672_right.bind (run row30328Orientation.signs 68 0x827676857285867582758765726387327632653232a063708730531063b882b6a2b5a0b5b275607386536572a372b0528052653282a072a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673b3a2a37231726072b05287b0a1b072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b2756572a3723172b3a032a07130) = box30328_30_gram674_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x827676857285867582758765726387327632653232a063708730531063b882b6a2b5a0b5b275607386536572a372b0528052653282a072a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673b3a2a37231726072b05287b0a1b072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b2756572a3723172b3a032a07130 box30328_30_gram674_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x827676857285867582758765726387327632653232a063708730531063b882b6a2b5a0b5b275607386536572a372b0528052653282a072a032a063703170b310531063b853a782b6 box30328_30_gram674_run32_eq (box30328_30_gram674_run64_eq))

def box30328_30_gram674 : Tree 12 := .close 68 0x827676857285867582758765726387327632653232a063708730531063b882b6a2b5a0b5b275607386536572a372b0528052653282a072a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673b3a2a37231726072b05287b0a1b072a032a0713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b2756572a3723172b3a032a07130
private theorem box30328_30_gram674_checked : box30328_30_gram674.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram672_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram674_run (by decide +kernel)

def box30328_30_gram672 : Tree 12 := .split 42 0x8073a853a672a37231726072b05287b0a1b0b2a072a032a0637071305310a8b7a2b5a0b58073a37231726072b05287b0b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b05253702150 5 7 (-140103213958555) box30328_30_gram673 box30328_30_gram674
private theorem box30328_30_gram672_checked : box30328_30_gram672.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram671_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram672_run box30328_30_gram672_left_eq box30328_30_gram672_right_eq box30328_30_gram673_checked box30328_30_gram674_checked

private def box30328_30_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram671_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b086b08670873082b680736072b052805287b086a0b2a082a072a0a8b782b6a2b5a0b5b0a586738073a853a672b05287b0b2a0a0b5b0a5a0755370))).map Grid.toRows)
private def box30328_30_gram675_run0 : Option (Grid 12) := box30328_30_gram675_run0Rows.map Grid.ofRows
private theorem box30328_30_gram675_run0_eq : (box30328_30_gram671_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b086b08670873082b680736072b052805287b086a0b2a082a072a0a8b782b6a2b5a0b5b0a586738073a853a672b05287b0b2a0a0b5b0a5a0755370)) = box30328_30_gram675_run0 := by decide +kernel

private def box30328_30_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram675_run0.bind (run row30328Orientation.signs 4 0x52808250852082b6))).map Grid.toRows)
private def box30328_30_gram675_run32 : Option (Grid 12) := box30328_30_gram675_run32Rows.map Grid.ofRows
private theorem box30328_30_gram675_run32_eq : (box30328_30_gram675_run0.bind (run row30328Orientation.signs 4 0x52808250852082b6)) = box30328_30_gram675_run32 := by decide +kernel

private theorem box30328_30_gram675_run : box30328_30_gram671_right.bind (run row30328Orientation.signs 36 0x52808250852082b68073805287b086b08670873082b680736072b052805287b086a0b2a082a072a0a8b782b6a2b5a0b5b0a586738073a853a672b05287b0b2a0a0b5b0a5a0755370) = box30328_30_gram675_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x52808250852082b68073805287b086b08670873082b680736072b052805287b086a0b2a082a072a0a8b782b6a2b5a0b5b0a586738073a853a672b05287b0b2a0a0b5b0a5a0755370 box30328_30_gram675_run0_eq (box30328_30_gram675_run32_eq)

def box30328_30_gram675 : Tree 12 := .close 36 0x52808250852082b68073805287b086b08670873082b680736072b052805287b086a0b2a082a072a0a8b782b6a2b5a0b5b0a586738073a853a672b05287b0b2a0a0b5b0a5a0755370
private theorem box30328_30_gram675_checked : box30328_30_gram675.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram671_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram675_run (by decide +kernel)

def box30328_30_gram671 : Tree 12 := .split 12 0x637063a2607272a0a2b5b2a0b0a7b0a5a073637232707230 0 5 (175832058244277) box30328_30_gram672 box30328_30_gram675
private theorem box30328_30_gram671_checked : box30328_30_gram671.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram661_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram671_run box30328_30_gram671_left_eq box30328_30_gram671_right_eq box30328_30_gram672_checked box30328_30_gram675_checked

def box30328_30_gram661 : Tree 12 := .split 9 0x72b5b2a072a0a0b5b0a565a7b0a7a0b5ba75 0 7 (108467895340888) box30328_30_gram662 box30328_30_gram671
theorem box30328_30_gram661_checked : box30328_30_gram661.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram653_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram661_run box30328_30_gram661_left_eq box30328_30_gram661_right_eq box30328_30_gram662_checked box30328_30_gram671_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
