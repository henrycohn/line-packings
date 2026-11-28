module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box1373_0_start : Option (Grid 12) := box1373_0_startRows.map Grid.ofRows
private theorem box1373_0_start_eq : (some (angleStart row1373Pattern row1373Cuts (203787883138514, 204157319045446))) = box1373_0_start := by decide +kernel

private theorem box1373_0_gram0_run : box1373_0_start.bind (run row1373Orientation.signs 0 0x0) = box1373_0_start :=
  run_from_zero row1373Orientation.signs 0 box1373_0_start

private def box1373_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_start 0 0 0 5 (108883598559678) false).map Grid.toRows)
private def box1373_0_gram0_left : Option (Grid 12) := box1373_0_gram0_leftRows.map Grid.ofRows
private theorem box1373_0_gram0_left_eq : splitChild? row1373Orientation.signs box1373_0_start 0 0 0 5 (108883598559678) false = box1373_0_gram0_left := by decide +kernel

private def box1373_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_start 0 0 0 5 (108883598559678) true).map Grid.toRows)
private def box1373_0_gram0_right : Option (Grid 12) := box1373_0_gram0_rightRows.map Grid.ofRows
private theorem box1373_0_gram0_right_eq : splitChild? row1373Orientation.signs box1373_0_start 0 0 0 5 (108883598559678) true = box1373_0_gram0_right := by decide +kernel

private theorem box1373_0_gram1_run : box1373_0_gram0_left.bind (run row1373Orientation.signs 0 0x0) = box1373_0_gram0_left :=
  run_from_zero row1373Orientation.signs 0 box1373_0_gram0_left

private def box1373_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram0_left 0 0 3 5 (-111320701832466) false).map Grid.toRows)
private def box1373_0_gram1_left : Option (Grid 12) := box1373_0_gram1_leftRows.map Grid.ofRows
private theorem box1373_0_gram1_left_eq : splitChild? row1373Orientation.signs box1373_0_gram0_left 0 0 3 5 (-111320701832466) false = box1373_0_gram1_left := by decide +kernel

private def box1373_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram0_left 0 0 3 5 (-111320701832466) true).map Grid.toRows)
private def box1373_0_gram1_right : Option (Grid 12) := box1373_0_gram1_rightRows.map Grid.ofRows
private theorem box1373_0_gram1_right_eq : splitChild? row1373Orientation.signs box1373_0_gram0_left 0 0 3 5 (-111320701832466) true = box1373_0_gram1_right := by decide +kernel

private def box1373_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram1_left.bind (run row1373Orientation.signs 2 0x4031a365))).map Grid.toRows)
private def box1373_0_gram2_run0 : Option (Grid 12) := box1373_0_gram2_run0Rows.map Grid.ofRows
private theorem box1373_0_gram2_run0_eq : (box1373_0_gram1_left.bind (run row1373Orientation.signs 2 0x4031a365)) = box1373_0_gram2_run0 := by decide +kernel

private theorem box1373_0_gram2_run : box1373_0_gram1_left.bind (run row1373Orientation.signs 2 0x4031a365) = box1373_0_gram2_run0 :=
  box1373_0_gram2_run0_eq

private def box1373_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram2_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box1373_0_gram2_left : Option (Grid 12) := box1373_0_gram2_leftRows.map Grid.ofRows
private theorem box1373_0_gram2_left_eq : splitChild? row1373Orientation.signs box1373_0_gram2_run0 0 0 0 5 (61246738316794) false = box1373_0_gram2_left := by decide +kernel

private def box1373_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram2_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box1373_0_gram2_right : Option (Grid 12) := box1373_0_gram2_rightRows.map Grid.ofRows
private theorem box1373_0_gram2_right_eq : splitChild? row1373Orientation.signs box1373_0_gram2_run0 0 0 0 5 (61246738316794) true = box1373_0_gram2_right := by decide +kernel

private def box1373_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram2_left.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a0656032547150213250715021506530643040315021315021507120a063605350212150))).map Grid.toRows)
private def box1373_0_gram3_run0 : Option (Grid 12) := box1373_0_gram3_run0Rows.map Grid.ofRows
private theorem box1373_0_gram3_run0_eq : (box1373_0_gram2_left.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a0656032547150213250715021506530643040315021315021507120a063605350212150)) = box1373_0_gram3_run0 := by decide +kernel

private def box1373_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram3_run0.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a065603254715021325071502150653064304031))).map Grid.toRows)
private def box1373_0_gram3_run8 : Option (Grid 12) := box1373_0_gram3_run8Rows.map Grid.ofRows
private theorem box1373_0_gram3_run8_eq : (box1373_0_gram3_run0.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a065603254715021325071502150653064304031)) = box1373_0_gram3_run8 := by decide +kernel

private def box1373_0_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram3_run8.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a0656032))).map Grid.toRows)
private def box1373_0_gram3_run16 : Option (Grid 12) := box1373_0_gram3_run16Rows.map Grid.ofRows
private theorem box1373_0_gram3_run16_eq : (box1373_0_gram3_run8.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a0656032)) = box1373_0_gram3_run16 := by decide +kernel

private def box1373_0_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram3_run16.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a4503250))).map Grid.toRows)
private def box1373_0_gram3_run24 : Option (Grid 12) := box1373_0_gram3_run24Rows.map Grid.ofRows
private theorem box1373_0_gram3_run24_eq : (box1373_0_gram3_run16.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a4503250)) = box1373_0_gram3_run24 := by decide +kernel

private def box1373_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram3_run24.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a174))).map Grid.toRows)
private def box1373_0_gram3_run32 : Option (Grid 12) := box1373_0_gram3_run32Rows.map Grid.ofRows
private theorem box1373_0_gram3_run32_eq : (box1373_0_gram3_run24.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a174)) = box1373_0_gram3_run32 := by decide +kernel

private def box1373_0_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram3_run32.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a4507150))).map Grid.toRows)
private def box1373_0_gram3_run40 : Option (Grid 12) := box1373_0_gram3_run40Rows.map Grid.ofRows
private theorem box1373_0_gram3_run40_eq : (box1373_0_gram3_run32.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a4507150)) = box1373_0_gram3_run40 := by decide +kernel

private def box1373_0_gram3_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram3_run40.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054))).map Grid.toRows)
private def box1373_0_gram3_run48 : Option (Grid 12) := box1373_0_gram3_run48Rows.map Grid.ofRows
private theorem box1373_0_gram3_run48_eq : (box1373_0_gram3_run40.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a05165315021a174a054)) = box1373_0_gram3_run48 := by decide +kernel

private def box1373_0_gram3_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram3_run48.bind (run row1373Orientation.signs 4 0xa65165a0a560a150))).map Grid.toRows)
private def box1373_0_gram3_run56 : Option (Grid 12) := box1373_0_gram3_run56Rows.map Grid.ofRows
private theorem box1373_0_gram3_run56_eq : (box1373_0_gram3_run48.bind (run row1373Orientation.signs 4 0xa65165a0a560a150)) = box1373_0_gram3_run56 := by decide +kernel

private theorem box1373_0_gram3_run : box1373_0_gram2_left.bind (run row1373Orientation.signs 60 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a0656032547150213250715021506530643040315021315021507120a063605350212150) = box1373_0_gram3_run56 :=
  run_from_eq row1373Orientation.signs 8 52 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a0656032547150213250715021506530643040315021315021507120a063605350212150 box1373_0_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 44 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a065603254715021325071502150653064304031 box1373_0_gram3_run8_eq (run_from_eq row1373Orientation.signs 8 36 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a0656032 box1373_0_gram3_run16_eq (run_from_eq row1373Orientation.signs 8 28 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a4503250 box1373_0_gram3_run24_eq (run_from_eq row1373Orientation.signs 8 20 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a174 box1373_0_gram3_run32_eq (run_from_eq row1373Orientation.signs 8 12 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a4507150 box1373_0_gram3_run40_eq (run_from_eq row1373Orientation.signs 8 4 0xa65165a0a560a1506520612060a5a05165315021a174a054 box1373_0_gram3_run48_eq (box1373_0_gram3_run56_eq)))))))

def box1373_0_gram3 : Tree 12 := .close 60 0xa65165a0a560a1506520612060a5a05165315021a174a054a1634063a0525471a2515431a45071502150612064a7a1863175a865a065a17460325471653140315021a170a450325071502150762061203175a075a0656032547150213250715021506530643040315021315021507120a063605350212150
private theorem box1373_0_gram3_checked : box1373_0_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_0_gram3_run (by decide +kernel)

private def box1373_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram2_right.bind (run row1373Orientation.signs 5 0x64307120a06360532150))).map Grid.toRows)
private def box1373_0_gram4_run0 : Option (Grid 12) := box1373_0_gram4_run0Rows.map Grid.ofRows
private theorem box1373_0_gram4_run0_eq : (box1373_0_gram2_right.bind (run row1373Orientation.signs 5 0x64307120a06360532150)) = box1373_0_gram4_run0 := by decide +kernel

private theorem box1373_0_gram4_run : box1373_0_gram2_right.bind (run row1373Orientation.signs 5 0x64307120a06360532150) = box1373_0_gram4_run0 :=
  box1373_0_gram4_run0_eq

private def box1373_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram4_run0 0 0 3 5 (-144311640902288) false).map Grid.toRows)
private def box1373_0_gram4_left : Option (Grid 12) := box1373_0_gram4_leftRows.map Grid.ofRows
private theorem box1373_0_gram4_left_eq : splitChild? row1373Orientation.signs box1373_0_gram4_run0 0 0 3 5 (-144311640902288) false = box1373_0_gram4_left := by decide +kernel

private def box1373_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram4_run0 0 0 3 5 (-144311640902288) true).map Grid.toRows)
private def box1373_0_gram4_right : Option (Grid 12) := box1373_0_gram4_rightRows.map Grid.ofRows
private theorem box1373_0_gram4_right_eq : splitChild? row1373Orientation.signs box1373_0_gram4_run0 0 0 3 5 (-144311640902288) true = box1373_0_gram4_right := by decide +kernel

private def box1373_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram4_left.bind (run row1373Orientation.signs 1 0x6053))).map Grid.toRows)
private def box1373_0_gram5_run0 : Option (Grid 12) := box1373_0_gram5_run0Rows.map Grid.ofRows
private theorem box1373_0_gram5_run0_eq : (box1373_0_gram4_left.bind (run row1373Orientation.signs 1 0x6053)) = box1373_0_gram5_run0 := by decide +kernel

private theorem box1373_0_gram5_run : box1373_0_gram4_left.bind (run row1373Orientation.signs 1 0x6053) = box1373_0_gram5_run0 :=
  box1373_0_gram5_run0_eq

def box1373_0_gram5 : Tree 12 := .close 1 0x6053
private theorem box1373_0_gram5_checked : box1373_0_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box1373_0_gram5_run (by decide +kernel)

private def box1373_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram4_right.bind (run row1373Orientation.signs 5 0x76206120875361536053))).map Grid.toRows)
private def box1373_0_gram6_run0 : Option (Grid 12) := box1373_0_gram6_run0Rows.map Grid.ofRows
private theorem box1373_0_gram6_run0_eq : (box1373_0_gram4_right.bind (run row1373Orientation.signs 5 0x76206120875361536053)) = box1373_0_gram6_run0 := by decide +kernel

private theorem box1373_0_gram6_run : box1373_0_gram4_right.bind (run row1373Orientation.signs 5 0x76206120875361536053) = box1373_0_gram6_run0 :=
  box1373_0_gram6_run0_eq

private def box1373_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram6_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box1373_0_gram6_left : Option (Grid 12) := box1373_0_gram6_leftRows.map Grid.ofRows
private theorem box1373_0_gram6_left_eq : splitChild? row1373Orientation.signs box1373_0_gram6_run0 0 0 0 5 (85065168438236) false = box1373_0_gram6_left := by decide +kernel

private def box1373_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram6_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box1373_0_gram6_right : Option (Grid 12) := box1373_0_gram6_rightRows.map Grid.ofRows
private theorem box1373_0_gram6_right_eq : splitChild? row1373Orientation.signs box1373_0_gram6_run0 0 0 0 5 (85065168438236) true = box1373_0_gram6_right := by decide +kernel

private def box1373_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram6_left.bind (run row1373Orientation.signs 8 0x5410406364a7a4505410406364a7a4505486a865a265a0656481653184315431403181753175715071207685a07521506520))).map Grid.toRows)
private def box1373_0_gram7_run0 : Option (Grid 12) := box1373_0_gram7_run0Rows.map Grid.ofRows
private theorem box1373_0_gram7_run0_eq : (box1373_0_gram6_left.bind (run row1373Orientation.signs 8 0x5410406364a7a4505410406364a7a4505486a865a265a0656481653184315431403181753175715071207685a07521506520)) = box1373_0_gram7_run0 := by decide +kernel

private def box1373_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram7_run0.bind (run row1373Orientation.signs 8 0x5410406364a7a4505410406364a7a4505486a865a265a06564816531843154314031))).map Grid.toRows)
private def box1373_0_gram7_run8 : Option (Grid 12) := box1373_0_gram7_run8Rows.map Grid.ofRows
private theorem box1373_0_gram7_run8_eq : (box1373_0_gram7_run0.bind (run row1373Orientation.signs 8 0x5410406364a7a4505410406364a7a4505486a865a265a06564816531843154314031)) = box1373_0_gram7_run8 := by decide +kernel

private def box1373_0_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram7_run8.bind (run row1373Orientation.signs 8 0x5410406364a7a4505410406364a7a4505486))).map Grid.toRows)
private def box1373_0_gram7_run16 : Option (Grid 12) := box1373_0_gram7_run16Rows.map Grid.ofRows
private theorem box1373_0_gram7_run16_eq : (box1373_0_gram7_run8.bind (run row1373Orientation.signs 8 0x5410406364a7a4505410406364a7a4505486)) = box1373_0_gram7_run16 := by decide +kernel

private def box1373_0_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram7_run16.bind (run row1373Orientation.signs 1 0x5410))).map Grid.toRows)
private def box1373_0_gram7_run24 : Option (Grid 12) := box1373_0_gram7_run24Rows.map Grid.ofRows
private theorem box1373_0_gram7_run24_eq : (box1373_0_gram7_run16.bind (run row1373Orientation.signs 1 0x5410)) = box1373_0_gram7_run24 := by decide +kernel

private theorem box1373_0_gram7_run : box1373_0_gram6_left.bind (run row1373Orientation.signs 25 0x5410406364a7a4505410406364a7a4505486a865a265a0656481653184315431403181753175715071207685a07521506520) = box1373_0_gram7_run24 :=
  run_from_eq row1373Orientation.signs 8 17 0x5410406364a7a4505410406364a7a4505486a865a265a0656481653184315431403181753175715071207685a07521506520 box1373_0_gram7_run0_eq (run_from_eq row1373Orientation.signs 8 9 0x5410406364a7a4505410406364a7a4505486a865a265a06564816531843154314031 box1373_0_gram7_run8_eq (run_from_eq row1373Orientation.signs 8 1 0x5410406364a7a4505410406364a7a4505486 box1373_0_gram7_run16_eq (box1373_0_gram7_run24_eq)))

private def box1373_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram7_run24 0 0 3 5 (-127816171367377) false).map Grid.toRows)
private def box1373_0_gram7_left : Option (Grid 12) := box1373_0_gram7_leftRows.map Grid.ofRows
private theorem box1373_0_gram7_left_eq : splitChild? row1373Orientation.signs box1373_0_gram7_run24 0 0 3 5 (-127816171367377) false = box1373_0_gram7_left := by decide +kernel

private def box1373_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram7_run24 0 0 3 5 (-127816171367377) true).map Grid.toRows)
private def box1373_0_gram7_right : Option (Grid 12) := box1373_0_gram7_rightRows.map Grid.ofRows
private theorem box1373_0_gram7_right_eq : splitChild? row1373Orientation.signs box1373_0_gram7_run24 0 0 3 5 (-127816171367377) true = box1373_0_gram7_right := by decide +kernel

private def box1373_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram7_left.bind (run row1373Orientation.signs 8 0xa051a1868175a865a065a174718387536153a4506530))).map Grid.toRows)
private def box1373_0_gram8_run0 : Option (Grid 12) := box1373_0_gram8_run0Rows.map Grid.ofRows
private theorem box1373_0_gram8_run0_eq : (box1373_0_gram7_left.bind (run row1373Orientation.signs 8 0xa051a1868175a865a065a174718387536153a4506530)) = box1373_0_gram8_run0 := by decide +kernel

private def box1373_0_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram8_run0.bind (run row1373Orientation.signs 3 0xa051a1868175))).map Grid.toRows)
private def box1373_0_gram8_run8 : Option (Grid 12) := box1373_0_gram8_run8Rows.map Grid.ofRows
private theorem box1373_0_gram8_run8_eq : (box1373_0_gram8_run0.bind (run row1373Orientation.signs 3 0xa051a1868175)) = box1373_0_gram8_run8 := by decide +kernel

private theorem box1373_0_gram8_run : box1373_0_gram7_left.bind (run row1373Orientation.signs 11 0xa051a1868175a865a065a174718387536153a4506530) = box1373_0_gram8_run8 :=
  run_from_eq row1373Orientation.signs 8 3 0xa051a1868175a865a065a174718387536153a4506530 box1373_0_gram8_run0_eq (box1373_0_gram8_run8_eq)

def box1373_0_gram8 : Tree 12 := .close 11 0xa051a1868175a865a065a174718387536153a4506530
private theorem box1373_0_gram8_checked : box1373_0_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box1373_0_gram8_run (by decide +kernel)

private def box1373_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram7_right.bind (run row1373Orientation.signs 8 0xa062605265a1a251a05161a8a186a1858175a17471838753a450))).map Grid.toRows)
private def box1373_0_gram9_run0 : Option (Grid 12) := box1373_0_gram9_run0Rows.map Grid.ofRows
private theorem box1373_0_gram9_run0_eq : (box1373_0_gram7_right.bind (run row1373Orientation.signs 8 0xa062605265a1a251a05161a8a186a1858175a17471838753a450)) = box1373_0_gram9_run0 := by decide +kernel

private def box1373_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram9_run0.bind (run row1373Orientation.signs 5 0xa062605265a1a251a051))).map Grid.toRows)
private def box1373_0_gram9_run8 : Option (Grid 12) := box1373_0_gram9_run8Rows.map Grid.ofRows
private theorem box1373_0_gram9_run8_eq : (box1373_0_gram9_run0.bind (run row1373Orientation.signs 5 0xa062605265a1a251a051)) = box1373_0_gram9_run8 := by decide +kernel

private theorem box1373_0_gram9_run : box1373_0_gram7_right.bind (run row1373Orientation.signs 13 0xa062605265a1a251a05161a8a186a1858175a17471838753a450) = box1373_0_gram9_run8 :=
  run_from_eq row1373Orientation.signs 8 5 0xa062605265a1a251a05161a8a186a1858175a17471838753a450 box1373_0_gram9_run0_eq (box1373_0_gram9_run8_eq)

def box1373_0_gram9 : Tree 12 := .close 13 0xa062605265a1a251a05161a8a186a1858175a17471838753a450
private theorem box1373_0_gram9_checked : box1373_0_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box1373_0_gram9_run (by decide +kernel)

def box1373_0_gram7 : Tree 12 := .split 25 0x5410406364a7a4505410406364a7a4505486a865a265a0656481653184315431403181753175715071207685a07521506520 3 5 (-127816171367377) box1373_0_gram8 box1373_0_gram9
private theorem box1373_0_gram7_checked : box1373_0_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box1373_0_gram7_run box1373_0_gram7_left_eq box1373_0_gram7_right_eq box1373_0_gram8_checked box1373_0_gram9_checked

private def box1373_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram6_right.bind (run row1373Orientation.signs 8 0x654154a05470541064a740a7a065a084405184315431a45076206520612076853175a075a865a06580536053405154317150315021506530))).map Grid.toRows)
private def box1373_0_gram10_run0 : Option (Grid 12) := box1373_0_gram10_run0Rows.map Grid.ofRows
private theorem box1373_0_gram10_run0_eq : (box1373_0_gram6_right.bind (run row1373Orientation.signs 8 0x654154a05470541064a740a7a065a084405184315431a45076206520612076853175a075a865a06580536053405154317150315021506530)) = box1373_0_gram10_run0 := by decide +kernel

private def box1373_0_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram10_run0.bind (run row1373Orientation.signs 8 0x654154a05470541064a740a7a065a084405184315431a45076206520612076853175a075a865a065))).map Grid.toRows)
private def box1373_0_gram10_run8 : Option (Grid 12) := box1373_0_gram10_run8Rows.map Grid.ofRows
private theorem box1373_0_gram10_run8_eq : (box1373_0_gram10_run0.bind (run row1373Orientation.signs 8 0x654154a05470541064a740a7a065a084405184315431a45076206520612076853175a075a865a065)) = box1373_0_gram10_run8 := by decide +kernel

private def box1373_0_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram10_run8.bind (run row1373Orientation.signs 8 0x654154a05470541064a740a7a065a084405184315431a450))).map Grid.toRows)
private def box1373_0_gram10_run16 : Option (Grid 12) := box1373_0_gram10_run16Rows.map Grid.ofRows
private theorem box1373_0_gram10_run16_eq : (box1373_0_gram10_run8.bind (run row1373Orientation.signs 8 0x654154a05470541064a740a7a065a084405184315431a450)) = box1373_0_gram10_run16 := by decide +kernel

private def box1373_0_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram10_run16.bind (run row1373Orientation.signs 4 0x654154a054705410))).map Grid.toRows)
private def box1373_0_gram10_run24 : Option (Grid 12) := box1373_0_gram10_run24Rows.map Grid.ofRows
private theorem box1373_0_gram10_run24_eq : (box1373_0_gram10_run16.bind (run row1373Orientation.signs 4 0x654154a054705410)) = box1373_0_gram10_run24 := by decide +kernel

private theorem box1373_0_gram10_run : box1373_0_gram6_right.bind (run row1373Orientation.signs 28 0x654154a05470541064a740a7a065a084405184315431a45076206520612076853175a075a865a06580536053405154317150315021506530) = box1373_0_gram10_run24 :=
  run_from_eq row1373Orientation.signs 8 20 0x654154a05470541064a740a7a065a084405184315431a45076206520612076853175a075a865a06580536053405154317150315021506530 box1373_0_gram10_run0_eq (run_from_eq row1373Orientation.signs 8 12 0x654154a05470541064a740a7a065a084405184315431a45076206520612076853175a075a865a065 box1373_0_gram10_run8_eq (run_from_eq row1373Orientation.signs 8 4 0x654154a05470541064a740a7a065a084405184315431a450 box1373_0_gram10_run16_eq (box1373_0_gram10_run24_eq)))

def box1373_0_gram10 : Tree 12 := .close 28 0x654154a05470541064a740a7a065a084405184315431a45076206520612076853175a075a865a06580536053405154317150315021506530
private theorem box1373_0_gram10_checked : box1373_0_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box1373_0_gram10_run (by decide +kernel)

def box1373_0_gram6 : Tree 12 := .split 5 0x76206120875361536053 0 5 (85065168438236) box1373_0_gram7 box1373_0_gram10
private theorem box1373_0_gram6_checked : box1373_0_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box1373_0_gram6_run box1373_0_gram6_left_eq box1373_0_gram6_right_eq box1373_0_gram7_checked box1373_0_gram10_checked

def box1373_0_gram4 : Tree 12 := .split 5 0x64307120a06360532150 3 5 (-144311640902288) box1373_0_gram5 box1373_0_gram6
private theorem box1373_0_gram4_checked : box1373_0_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box1373_0_gram4_run box1373_0_gram4_left_eq box1373_0_gram4_right_eq box1373_0_gram5_checked box1373_0_gram6_checked

def box1373_0_gram2 : Tree 12 := .split 2 0x4031a365 0 5 (61246738316794) box1373_0_gram3 box1373_0_gram4
private theorem box1373_0_gram2_checked : box1373_0_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_0_gram2_run box1373_0_gram2_left_eq box1373_0_gram2_right_eq box1373_0_gram3_checked box1373_0_gram4_checked

private def box1373_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram1_right.bind (run row1373Orientation.signs 4 0xa385538454738753))).map Grid.toRows)
private def box1373_0_gram11_run0 : Option (Grid 12) := box1373_0_gram11_run0Rows.map Grid.ofRows
private theorem box1373_0_gram11_run0_eq : (box1373_0_gram1_right.bind (run row1373Orientation.signs 4 0xa385538454738753)) = box1373_0_gram11_run0 := by decide +kernel

private theorem box1373_0_gram11_run : box1373_0_gram1_right.bind (run row1373Orientation.signs 4 0xa385538454738753) = box1373_0_gram11_run0 :=
  box1373_0_gram11_run0_eq

private def box1373_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram11_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box1373_0_gram11_left : Option (Grid 12) := box1373_0_gram11_leftRows.map Grid.ofRows
private theorem box1373_0_gram11_left_eq : splitChild? row1373Orientation.signs box1373_0_gram11_run0 0 0 0 5 (61246738316794) false = box1373_0_gram11_left := by decide +kernel

private def box1373_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram11_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box1373_0_gram11_right : Option (Grid 12) := box1373_0_gram11_rightRows.map Grid.ofRows
private theorem box1373_0_gram11_right_eq : splitChild? row1373Orientation.signs box1373_0_gram11_run0 0 0 0 5 (61246738316794) true = box1373_0_gram11_right := by decide +kernel

private def box1373_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram11_left.bind (run row1373Orientation.signs 8 0x5021317071502150502121507120807550212150))).map Grid.toRows)
private def box1373_0_gram12_run0 : Option (Grid 12) := box1373_0_gram12_run0Rows.map Grid.ofRows
private theorem box1373_0_gram12_run0_eq : (box1373_0_gram11_left.bind (run row1373Orientation.signs 8 0x5021317071502150502121507120807550212150)) = box1373_0_gram12_run0 := by decide +kernel

private def box1373_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram12_run0.bind (run row1373Orientation.signs 2 0x50213170))).map Grid.toRows)
private def box1373_0_gram12_run8 : Option (Grid 12) := box1373_0_gram12_run8Rows.map Grid.ofRows
private theorem box1373_0_gram12_run8_eq : (box1373_0_gram12_run0.bind (run row1373Orientation.signs 2 0x50213170)) = box1373_0_gram12_run8 := by decide +kernel

private theorem box1373_0_gram12_run : box1373_0_gram11_left.bind (run row1373Orientation.signs 10 0x5021317071502150502121507120807550212150) = box1373_0_gram12_run8 :=
  run_from_eq row1373Orientation.signs 8 2 0x5021317071502150502121507120807550212150 box1373_0_gram12_run0_eq (box1373_0_gram12_run8_eq)

private def box1373_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram12_run8 0 0 3 5 (-68426998372666) false).map Grid.toRows)
private def box1373_0_gram12_left : Option (Grid 12) := box1373_0_gram12_leftRows.map Grid.ofRows
private theorem box1373_0_gram12_left_eq : splitChild? row1373Orientation.signs box1373_0_gram12_run8 0 0 3 5 (-68426998372666) false = box1373_0_gram12_left := by decide +kernel

private def box1373_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram12_run8 0 0 3 5 (-68426998372666) true).map Grid.toRows)
private def box1373_0_gram12_right : Option (Grid 12) := box1373_0_gram12_rightRows.map Grid.ofRows
private theorem box1373_0_gram12_right_eq : splitChild? row1373Orientation.signs box1373_0_gram12_run8 0 0 3 5 (-68426998372666) true = box1373_0_gram12_right := by decide +kernel

private def box1373_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram12_left.bind (run row1373Orientation.signs 8 0x321031a6a174a354a453a351325154317150315061203175a1747083a4536032547180315021715021503210317570838053502171502150))).map Grid.toRows)
private def box1373_0_gram13_run0 : Option (Grid 12) := box1373_0_gram13_run0Rows.map Grid.ofRows
private theorem box1373_0_gram13_run0_eq : (box1373_0_gram12_left.bind (run row1373Orientation.signs 8 0x321031a6a174a354a453a351325154317150315061203175a1747083a4536032547180315021715021503210317570838053502171502150)) = box1373_0_gram13_run0 := by decide +kernel

private def box1373_0_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram13_run0.bind (run row1373Orientation.signs 8 0x321031a6a174a354a453a351325154317150315061203175a1747083a45360325471803150217150))).map Grid.toRows)
private def box1373_0_gram13_run8 : Option (Grid 12) := box1373_0_gram13_run8Rows.map Grid.ofRows
private theorem box1373_0_gram13_run8_eq : (box1373_0_gram13_run0.bind (run row1373Orientation.signs 8 0x321031a6a174a354a453a351325154317150315061203175a1747083a45360325471803150217150)) = box1373_0_gram13_run8 := by decide +kernel

private def box1373_0_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram13_run8.bind (run row1373Orientation.signs 8 0x321031a6a174a354a453a351325154317150315061203175))).map Grid.toRows)
private def box1373_0_gram13_run16 : Option (Grid 12) := box1373_0_gram13_run16Rows.map Grid.ofRows
private theorem box1373_0_gram13_run16_eq : (box1373_0_gram13_run8.bind (run row1373Orientation.signs 8 0x321031a6a174a354a453a351325154317150315061203175)) = box1373_0_gram13_run16 := by decide +kernel

private def box1373_0_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram13_run16.bind (run row1373Orientation.signs 4 0x321031a6a174a354))).map Grid.toRows)
private def box1373_0_gram13_run24 : Option (Grid 12) := box1373_0_gram13_run24Rows.map Grid.ofRows
private theorem box1373_0_gram13_run24_eq : (box1373_0_gram13_run16.bind (run row1373Orientation.signs 4 0x321031a6a174a354)) = box1373_0_gram13_run24 := by decide +kernel

private theorem box1373_0_gram13_run : box1373_0_gram12_left.bind (run row1373Orientation.signs 28 0x321031a6a174a354a453a351325154317150315061203175a1747083a4536032547180315021715021503210317570838053502171502150) = box1373_0_gram13_run24 :=
  run_from_eq row1373Orientation.signs 8 20 0x321031a6a174a354a453a351325154317150315061203175a1747083a4536032547180315021715021503210317570838053502171502150 box1373_0_gram13_run0_eq (run_from_eq row1373Orientation.signs 8 12 0x321031a6a174a354a453a351325154317150315061203175a1747083a45360325471803150217150 box1373_0_gram13_run8_eq (run_from_eq row1373Orientation.signs 8 4 0x321031a6a174a354a453a351325154317150315061203175 box1373_0_gram13_run16_eq (box1373_0_gram13_run24_eq)))

def box1373_0_gram13 : Tree 12 := .close 28 0x321031a6a174a354a453a351325154317150315061203175a1747083a4536032547180315021715021503210317570838053502171502150
private theorem box1373_0_gram13_checked : box1373_0_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box1373_0_gram13_run (by decide +kernel)

private def box1373_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram12_right.bind (run row1373Orientation.signs 3 0x547354313150))).map Grid.toRows)
private def box1373_0_gram14_run0 : Option (Grid 12) := box1373_0_gram14_run0Rows.map Grid.ofRows
private theorem box1373_0_gram14_run0_eq : (box1373_0_gram12_right.bind (run row1373Orientation.signs 3 0x547354313150)) = box1373_0_gram14_run0 := by decide +kernel

private theorem box1373_0_gram14_run : box1373_0_gram12_right.bind (run row1373Orientation.signs 3 0x547354313150) = box1373_0_gram14_run0 :=
  box1373_0_gram14_run0_eq

def box1373_0_gram14 : Tree 12 := .close 3 0x547354313150
private theorem box1373_0_gram14_checked : box1373_0_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box1373_0_gram14_run (by decide +kernel)

def box1373_0_gram12 : Tree 12 := .split 10 0x5021317071502150502121507120807550212150 3 5 (-68426998372666) box1373_0_gram13 box1373_0_gram14
private theorem box1373_0_gram12_checked : box1373_0_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box1373_0_gram12_run box1373_0_gram12_left_eq box1373_0_gram12_right_eq box1373_0_gram13_checked box1373_0_gram14_checked

private def box1373_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram11_right.bind (run row1373Orientation.signs 2 0x71202150))).map Grid.toRows)
private def box1373_0_gram15_run0 : Option (Grid 12) := box1373_0_gram15_run0Rows.map Grid.ofRows
private theorem box1373_0_gram15_run0_eq : (box1373_0_gram11_right.bind (run row1373Orientation.signs 2 0x71202150)) = box1373_0_gram15_run0 := by decide +kernel

private theorem box1373_0_gram15_run : box1373_0_gram11_right.bind (run row1373Orientation.signs 2 0x71202150) = box1373_0_gram15_run0 :=
  box1373_0_gram15_run0_eq

private def box1373_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram15_run0 0 0 3 5 (-68426998372666) false).map Grid.toRows)
private def box1373_0_gram15_left : Option (Grid 12) := box1373_0_gram15_leftRows.map Grid.ofRows
private theorem box1373_0_gram15_left_eq : splitChild? row1373Orientation.signs box1373_0_gram15_run0 0 0 3 5 (-68426998372666) false = box1373_0_gram15_left := by decide +kernel

private def box1373_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram15_run0 0 0 3 5 (-68426998372666) true).map Grid.toRows)
private def box1373_0_gram15_right : Option (Grid 12) := box1373_0_gram15_rightRows.map Grid.ofRows
private theorem box1373_0_gram15_right_eq : splitChild? row1373Orientation.signs box1373_0_gram15_run0 0 0 3 5 (-68426998372666) true = box1373_0_gram15_right := by decide +kernel

private def box1373_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram15_left.bind (run row1373Orientation.signs 8 0x643064a7403176a8a4873184847387536053))).map Grid.toRows)
private def box1373_0_gram16_run0 : Option (Grid 12) := box1373_0_gram16_run0Rows.map Grid.ofRows
private theorem box1373_0_gram16_run0_eq : (box1373_0_gram15_left.bind (run row1373Orientation.signs 8 0x643064a7403176a8a4873184847387536053)) = box1373_0_gram16_run0 := by decide +kernel

private def box1373_0_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram16_run0.bind (run row1373Orientation.signs 1 0x6430))).map Grid.toRows)
private def box1373_0_gram16_run8 : Option (Grid 12) := box1373_0_gram16_run8Rows.map Grid.ofRows
private theorem box1373_0_gram16_run8_eq : (box1373_0_gram16_run0.bind (run row1373Orientation.signs 1 0x6430)) = box1373_0_gram16_run8 := by decide +kernel

private theorem box1373_0_gram16_run : box1373_0_gram15_left.bind (run row1373Orientation.signs 9 0x643064a7403176a8a4873184847387536053) = box1373_0_gram16_run8 :=
  run_from_eq row1373Orientation.signs 8 1 0x643064a7403176a8a4873184847387536053 box1373_0_gram16_run0_eq (box1373_0_gram16_run8_eq)

private def box1373_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram16_run8 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box1373_0_gram16_left : Option (Grid 12) := box1373_0_gram16_leftRows.map Grid.ofRows
private theorem box1373_0_gram16_left_eq : splitChild? row1373Orientation.signs box1373_0_gram16_run8 0 0 0 5 (85065168438236) false = box1373_0_gram16_left := by decide +kernel

private def box1373_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram16_run8 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box1373_0_gram16_right : Option (Grid 12) := box1373_0_gram16_rightRows.map Grid.ofRows
private theorem box1373_0_gram16_right_eq : splitChild? row1373Orientation.signs box1373_0_gram16_run8 0 0 0 5 (85065168438236) true = box1373_0_gram16_right := by decide +kernel

private def box1373_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram16_left.bind (run row1373Orientation.signs 3 0x7120a0752150))).map Grid.toRows)
private def box1373_0_gram17_run0 : Option (Grid 12) := box1373_0_gram17_run0Rows.map Grid.ofRows
private theorem box1373_0_gram17_run0_eq : (box1373_0_gram16_left.bind (run row1373Orientation.signs 3 0x7120a0752150)) = box1373_0_gram17_run0 := by decide +kernel

private theorem box1373_0_gram17_run : box1373_0_gram16_left.bind (run row1373Orientation.signs 3 0x7120a0752150) = box1373_0_gram17_run0 :=
  box1373_0_gram17_run0_eq

private def box1373_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram17_run0 0 0 3 5 (-89873850102566) false).map Grid.toRows)
private def box1373_0_gram17_left : Option (Grid 12) := box1373_0_gram17_leftRows.map Grid.ofRows
private theorem box1373_0_gram17_left_eq : splitChild? row1373Orientation.signs box1373_0_gram17_run0 0 0 3 5 (-89873850102566) false = box1373_0_gram17_left := by decide +kernel

private def box1373_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram17_run0 0 0 3 5 (-89873850102566) true).map Grid.toRows)
private def box1373_0_gram17_right : Option (Grid 12) := box1373_0_gram17_rightRows.map Grid.ofRows
private theorem box1373_0_gram17_right_eq : splitChild? row1373Orientation.signs box1373_0_gram17_run0 0 0 3 5 (-89873850102566) true = box1373_0_gram17_right := by decide +kernel

private def box1373_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram17_left.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a7317570838673a06380537150612076a8a487a875a3758175807587537653615370536053))).map Grid.toRows)
private def box1373_0_gram18_run0 : Option (Grid 12) := box1373_0_gram18_run0Rows.map Grid.ofRows
private theorem box1373_0_gram18_run0_eq : (box1373_0_gram17_left.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a7317570838673a06380537150612076a8a487a875a3758175807587537653615370536053)) = box1373_0_gram18_run0 := by decide +kernel

private def box1373_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run0.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a7317570838673a06380537150612076a8a487a875))).map Grid.toRows)
private def box1373_0_gram18_run8 : Option (Grid 12) := box1373_0_gram18_run8Rows.map Grid.ofRows
private theorem box1373_0_gram18_run8_eq : (box1373_0_gram18_run0.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a7317570838673a06380537150612076a8a487a875)) = box1373_0_gram18_run8 := by decide +kernel

private def box1373_0_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run8.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a731757083))).map Grid.toRows)
private def box1373_0_gram18_run16 : Option (Grid 12) := box1373_0_gram18_run16Rows.map Grid.ofRows
private theorem box1373_0_gram18_run16_eq : (box1373_0_gram18_run8.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a731757083)) = box1373_0_gram18_run16 := by decide +kernel

private def box1373_0_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run16.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175))).map Grid.toRows)
private def box1373_0_gram18_run24 : Option (Grid 12) := box1373_0_gram18_run24Rows.map Grid.ofRows
private theorem box1373_0_gram18_run24_eq : (box1373_0_gram18_run16.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175)) = box1373_0_gram18_run24 := by decide +kernel

private def box1373_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run24.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a0635410))).map Grid.toRows)
private def box1373_0_gram18_run32 : Option (Grid 12) := box1373_0_gram18_run32Rows.map Grid.ofRows
private theorem box1373_0_gram18_run32_eq : (box1373_0_gram18_run24.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a0635410)) = box1373_0_gram18_run32 := by decide +kernel

private def box1373_0_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run32.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186))).map Grid.toRows)
private def box1373_0_gram18_run40 : Option (Grid 12) := box1373_0_gram18_run40Rows.map Grid.ofRows
private theorem box1373_0_gram18_run40_eq : (box1373_0_gram18_run32.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186)) = box1373_0_gram18_run40 := by decide +kernel

private def box1373_0_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run40.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7))).map Grid.toRows)
private def box1373_0_gram18_run48 : Option (Grid 12) := box1373_0_gram18_run48Rows.map Grid.ofRows
private theorem box1373_0_gram18_run48_eq : (box1373_0_gram18_run40.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7)) = box1373_0_gram18_run48 := by decide +kernel

private def box1373_0_gram18_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run48.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a7))).map Grid.toRows)
private def box1373_0_gram18_run56 : Option (Grid 12) := box1373_0_gram18_run56Rows.map Grid.ofRows
private theorem box1373_0_gram18_run56_eq : (box1373_0_gram18_run48.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a7)) = box1373_0_gram18_run56 := by decide +kernel

private def box1373_0_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run56.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861))).map Grid.toRows)
private def box1373_0_gram18_run64 : Option (Grid 12) := box1373_0_gram18_run64Rows.map Grid.ofRows
private theorem box1373_0_gram18_run64_eq : (box1373_0_gram18_run56.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861)) = box1373_0_gram18_run64 := by decide +kernel

private def box1373_0_gram18_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run64.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7))).map Grid.toRows)
private def box1373_0_gram18_run72 : Option (Grid 12) := box1373_0_gram18_run72Rows.map Grid.ofRows
private theorem box1373_0_gram18_run72_eq : (box1373_0_gram18_run64.bind (run row1373Orientation.signs 8 0x654165a0547065206120a51064a884a760a740a7)) = box1373_0_gram18_run72 := by decide +kernel

private def box1373_0_gram18_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram18_run72.bind (run row1373Orientation.signs 2 0x654165a0))).map Grid.toRows)
private def box1373_0_gram18_run80 : Option (Grid 12) := box1373_0_gram18_run80Rows.map Grid.ofRows
private theorem box1373_0_gram18_run80_eq : (box1373_0_gram18_run72.bind (run row1373Orientation.signs 2 0x654165a0)) = box1373_0_gram18_run80 := by decide +kernel

private theorem box1373_0_gram18_run : box1373_0_gram17_left.bind (run row1373Orientation.signs 82 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a7317570838673a06380537150612076a8a487a875a3758175807587537653615370536053) = box1373_0_gram18_run80 :=
  run_from_eq row1373Orientation.signs 8 74 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a7317570838673a06380537150612076a8a487a875a3758175807587537653615370536053 box1373_0_gram18_run0_eq (run_from_eq row1373Orientation.signs 8 66 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a7317570838673a06380537150612076a8a487a875 box1373_0_gram18_run8_eq (run_from_eq row1373Orientation.signs 8 58 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a731757083 box1373_0_gram18_run16_eq (run_from_eq row1373Orientation.signs 8 50 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175 box1373_0_gram18_run24_eq (run_from_eq row1373Orientation.signs 8 42 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a0635410 box1373_0_gram18_run32_eq (run_from_eq row1373Orientation.signs 8 34 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186 box1373_0_gram18_run40_eq (run_from_eq row1373Orientation.signs 8 26 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7 box1373_0_gram18_run48_eq (run_from_eq row1373Orientation.signs 8 18 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a7 box1373_0_gram18_run56_eq (run_from_eq row1373Orientation.signs 8 10 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861 box1373_0_gram18_run64_eq (run_from_eq row1373Orientation.signs 8 2 0x654165a0547065206120a51064a884a760a740a7 box1373_0_gram18_run72_eq (box1373_0_gram18_run80_eq))))))))))

def box1373_0_gram18 : Tree 12 := .close 82 0x654165a0547065206120a51064a884a760a740a7a08680a5a1748673a063a453a381a861a051a870a15076206120541060a740a780a5a174a354a063a453a051541040a7a354a054a063a072a251541040a7a186a354a873a063541040a7a354a063541040a7a354a072a25140315410a1863175a174406364814031715064a7317570838673a06380537150612076a8a487a875a3758175807587537653615370536053
private theorem box1373_0_gram18_checked : box1373_0_gram18.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box1373_0_gram18_run (by decide +kernel)

private def box1373_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram17_right.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a861a843a7a487a385a8758475a37580756184a1745483847354738753a4536153))).map Grid.toRows)
private def box1373_0_gram19_run0 : Option (Grid 12) := box1373_0_gram19_run0Rows.map Grid.ofRows
private theorem box1373_0_gram19_run0_eq : (box1373_0_gram17_right.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a861a843a7a487a385a8758475a37580756184a1745483847354738753a4536153)) = box1373_0_gram19_run0 := by decide +kernel

private def box1373_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram19_run0.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a861a843a7a487a385a8758475a3758075))).map Grid.toRows)
private def box1373_0_gram19_run8 : Option (Grid 12) := box1373_0_gram19_run8Rows.map Grid.ofRows
private theorem box1373_0_gram19_run8_eq : (box1373_0_gram19_run0.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a861a843a7a487a385a8758475a3758075)) = box1373_0_gram19_run8 := by decide +kernel

private def box1373_0_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram19_run8.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a8))).map Grid.toRows)
private def box1373_0_gram19_run16 : Option (Grid 12) := box1373_0_gram19_run16Rows.map Grid.ofRows
private theorem box1373_0_gram19_run16_eq : (box1373_0_gram19_run8.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a8)) = box1373_0_gram19_run16 := by decide +kernel

private def box1373_0_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram19_run16.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a0747083a8738673a063765380534053))).map Grid.toRows)
private def box1373_0_gram19_run24 : Option (Grid 12) := box1373_0_gram19_run24Rows.map Grid.ofRows
private theorem box1373_0_gram19_run24_eq : (box1373_0_gram19_run16.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a0747083a8738673a063765380534053)) = box1373_0_gram19_run24 := by decide +kernel

private def box1373_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram19_run24.bind (run row1373Orientation.signs 6 0xa08780a670a6a08680a56084))).map Grid.toRows)
private def box1373_0_gram19_run32 : Option (Grid 12) := box1373_0_gram19_run32Rows.map Grid.ofRows
private theorem box1373_0_gram19_run32_eq : (box1373_0_gram19_run24.bind (run row1373Orientation.signs 6 0xa08780a670a6a08680a56084)) = box1373_0_gram19_run32 := by decide +kernel

private theorem box1373_0_gram19_run : box1373_0_gram17_right.bind (run row1373Orientation.signs 38 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a861a843a7a487a385a8758475a37580756184a1745483847354738753a4536153) = box1373_0_gram19_run32 :=
  run_from_eq row1373Orientation.signs 8 30 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a861a843a7a487a385a8758475a37580756184a1745483847354738753a4536153 box1373_0_gram19_run0_eq (run_from_eq row1373Orientation.signs 8 22 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a861a843a7a487a385a8758475a3758075 box1373_0_gram19_run8_eq (run_from_eq row1373Orientation.signs 8 14 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a8 box1373_0_gram19_run16_eq (run_from_eq row1373Orientation.signs 8 6 0xa08780a670a6a08680a56084a0747083a8738673a063765380534053 box1373_0_gram19_run24_eq (box1373_0_gram19_run32_eq))))

def box1373_0_gram19 : Tree 12 := .close 38 0xa08780a670a6a08680a56084a0747083a8738673a0637653805340536543804364514051612076a865a864a861a843a7a487a385a8758475a37580756184a1745483847354738753a4536153
private theorem box1373_0_gram19_checked : box1373_0_gram19.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box1373_0_gram19_run (by decide +kernel)

def box1373_0_gram17 : Tree 12 := .split 3 0x7120a0752150 3 5 (-89873850102566) box1373_0_gram18 box1373_0_gram19
private theorem box1373_0_gram17_checked : box1373_0_gram17.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box1373_0_gram17_run box1373_0_gram17_left_eq box1373_0_gram17_right_eq box1373_0_gram18_checked box1373_0_gram19_checked

private def box1373_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram16_right.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354406340515470541064a782654063a45364305410a07540636053405171502150))).map Grid.toRows)
private def box1373_0_gram20_run0 : Option (Grid 12) := box1373_0_gram20_run0Rows.map Grid.ofRows
private theorem box1373_0_gram20_run0_eq : (box1373_0_gram16_right.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354406340515470541064a782654063a45364305410a07540636053405171502150)) = box1373_0_gram20_run0 := by decide +kernel

private def box1373_0_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram20_run0.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354406340515470541064a782654063a453))).map Grid.toRows)
private def box1373_0_gram20_run8 : Option (Grid 12) := box1373_0_gram20_run8Rows.map Grid.ofRows
private theorem box1373_0_gram20_run8_eq : (box1373_0_gram20_run0.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354406340515470541064a782654063a453)) = box1373_0_gram20_run8 := by decide +kernel

private def box1373_0_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram20_run8.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354))).map Grid.toRows)
private def box1373_0_gram20_run16 : Option (Grid 12) := box1373_0_gram20_run16Rows.map Grid.ofRows
private theorem box1373_0_gram20_run16_eq : (box1373_0_gram20_run8.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354)) = box1373_0_gram20_run16 := by decide +kernel

private def box1373_0_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram20_run16.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074))).map Grid.toRows)
private def box1373_0_gram20_run24 : Option (Grid 12) := box1373_0_gram20_run24Rows.map Grid.ofRows
private theorem box1373_0_gram20_run24_eq : (box1373_0_gram20_run16.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074)) = box1373_0_gram20_run24 := by decide +kernel

private def box1373_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram20_run24.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520))).map Grid.toRows)
private def box1373_0_gram20_run32 : Option (Grid 12) := box1373_0_gram20_run32Rows.map Grid.ofRows
private theorem box1373_0_gram20_run32_eq : (box1373_0_gram20_run24.bind (run row1373Orientation.signs 8 0x30a660a5a385a354a063a381a861a051a1506520)) = box1373_0_gram20_run32 := by decide +kernel

private def box1373_0_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram20_run32.bind (run row1373Orientation.signs 2 0x30a660a5))).map Grid.toRows)
private def box1373_0_gram20_run40 : Option (Grid 12) := box1373_0_gram20_run40Rows.map Grid.ofRows
private theorem box1373_0_gram20_run40_eq : (box1373_0_gram20_run32.bind (run row1373Orientation.signs 2 0x30a660a5)) = box1373_0_gram20_run40 := by decide +kernel

private theorem box1373_0_gram20_run : box1373_0_gram16_right.bind (run row1373Orientation.signs 42 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354406340515470541064a782654063a45364305410a07540636053405171502150) = box1373_0_gram20_run40 :=
  run_from_eq row1373Orientation.signs 8 34 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354406340515470541064a782654063a45364305410a07540636053405171502150 box1373_0_gram20_run0_eq (run_from_eq row1373Orientation.signs 8 26 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354406340515470541064a782654063a453 box1373_0_gram20_run8_eq (run_from_eq row1373Orientation.signs 8 18 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354 box1373_0_gram20_run16_eq (run_from_eq row1373Orientation.signs 8 10 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074 box1373_0_gram20_run24_eq (run_from_eq row1373Orientation.signs 8 2 0x30a660a5a385a354a063a381a861a051a1506520 box1373_0_gram20_run32_eq (box1373_0_gram20_run40_eq)))))

def box1373_0_gram20 : Tree 12 := .close 42 0x30a660a5a385a354a063a381a861a051a1506520a1206120541060a740a7a285a174a074a354a054a063a453405154705410a354406340515470541064a782654063a45364305410a07540636053405171502150
private theorem box1373_0_gram20_checked : box1373_0_gram20.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box1373_0_gram20_run (by decide +kernel)

def box1373_0_gram16 : Tree 12 := .split 9 0x643064a7403176a8a4873184847387536053 0 5 (85065168438236) box1373_0_gram17 box1373_0_gram20
private theorem box1373_0_gram16_checked : box1373_0_gram16.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box1373_0_gram16_run box1373_0_gram16_left_eq box1373_0_gram16_right_eq box1373_0_gram17_checked box1373_0_gram20_checked

private def box1373_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram15_right.bind (run row1373Orientation.signs 3 0x837484738753))).map Grid.toRows)
private def box1373_0_gram21_run0 : Option (Grid 12) := box1373_0_gram21_run0Rows.map Grid.ofRows
private theorem box1373_0_gram21_run0_eq : (box1373_0_gram15_right.bind (run row1373Orientation.signs 3 0x837484738753)) = box1373_0_gram21_run0 := by decide +kernel

private theorem box1373_0_gram21_run : box1373_0_gram15_right.bind (run row1373Orientation.signs 3 0x837484738753) = box1373_0_gram21_run0 :=
  box1373_0_gram21_run0_eq

def box1373_0_gram21 : Tree 12 := .close 3 0x837484738753
private theorem box1373_0_gram21_checked : box1373_0_gram21.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box1373_0_gram21_run (by decide +kernel)

def box1373_0_gram15 : Tree 12 := .split 2 0x71202150 3 5 (-68426998372666) box1373_0_gram16 box1373_0_gram21
private theorem box1373_0_gram15_checked : box1373_0_gram15.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box1373_0_gram15_run box1373_0_gram15_left_eq box1373_0_gram15_right_eq box1373_0_gram16_checked box1373_0_gram21_checked

def box1373_0_gram11 : Tree 12 := .split 4 0xa385538454738753 0 5 (61246738316794) box1373_0_gram12 box1373_0_gram15
private theorem box1373_0_gram11_checked : box1373_0_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_0_gram11_run box1373_0_gram11_left_eq box1373_0_gram11_right_eq box1373_0_gram12_checked box1373_0_gram15_checked

def box1373_0_gram1 : Tree 12 := .split 0 0x0 3 5 (-111320701832466) box1373_0_gram2 box1373_0_gram11
private theorem box1373_0_gram1_checked : box1373_0_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_0_gram1_run box1373_0_gram1_left_eq box1373_0_gram1_right_eq box1373_0_gram2_checked box1373_0_gram11_checked

private def box1373_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram0_right.bind (run row1373Orientation.signs 8 0x76436430a0755384608360528051405154705370))).map Grid.toRows)
private def box1373_0_gram22_run0 : Option (Grid 12) := box1373_0_gram22_run0Rows.map Grid.ofRows
private theorem box1373_0_gram22_run0_eq : (box1373_0_gram0_right.bind (run row1373Orientation.signs 8 0x76436430a0755384608360528051405154705370)) = box1373_0_gram22_run0 := by decide +kernel

private def box1373_0_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram22_run0.bind (run row1373Orientation.signs 2 0x76436430))).map Grid.toRows)
private def box1373_0_gram22_run8 : Option (Grid 12) := box1373_0_gram22_run8Rows.map Grid.ofRows
private theorem box1373_0_gram22_run8_eq : (box1373_0_gram22_run0.bind (run row1373Orientation.signs 2 0x76436430)) = box1373_0_gram22_run8 := by decide +kernel

private theorem box1373_0_gram22_run : box1373_0_gram0_right.bind (run row1373Orientation.signs 10 0x76436430a0755384608360528051405154705370) = box1373_0_gram22_run8 :=
  run_from_eq row1373Orientation.signs 8 2 0x76436430a0755384608360528051405154705370 box1373_0_gram22_run0_eq (box1373_0_gram22_run8_eq)

private def box1373_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram22_run8 0 0 3 5 (-96095871139801) false).map Grid.toRows)
private def box1373_0_gram22_left : Option (Grid 12) := box1373_0_gram22_leftRows.map Grid.ofRows
private theorem box1373_0_gram22_left_eq : splitChild? row1373Orientation.signs box1373_0_gram22_run8 0 0 3 5 (-96095871139801) false = box1373_0_gram22_left := by decide +kernel

private def box1373_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_0_gram22_run8 0 0 3 5 (-96095871139801) true).map Grid.toRows)
private def box1373_0_gram22_right : Option (Grid 12) := box1373_0_gram22_rightRows.map Grid.ofRows
private theorem box1373_0_gram22_right_eq : splitChild? row1373Orientation.signs box1373_0_gram22_run8 0 0 3 5 (-96095871139801) true = box1373_0_gram22_right := by decide +kernel

private def box1373_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram22_left.bind (run row1373Orientation.signs 8 0x40a7a487a065a084a0637063875380535062405184315360315076206520a865506360536530))).map Grid.toRows)
private def box1373_0_gram23_run0 : Option (Grid 12) := box1373_0_gram23_run0Rows.map Grid.ofRows
private theorem box1373_0_gram23_run0_eq : (box1373_0_gram22_left.bind (run row1373Orientation.signs 8 0x40a7a487a065a084a0637063875380535062405184315360315076206520a865506360536530)) = box1373_0_gram23_run0 := by decide +kernel

private def box1373_0_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram23_run0.bind (run row1373Orientation.signs 8 0x40a7a487a065a084a063706387538053506240518431))).map Grid.toRows)
private def box1373_0_gram23_run8 : Option (Grid 12) := box1373_0_gram23_run8Rows.map Grid.ofRows
private theorem box1373_0_gram23_run8_eq : (box1373_0_gram23_run0.bind (run row1373Orientation.signs 8 0x40a7a487a065a084a063706387538053506240518431)) = box1373_0_gram23_run8 := by decide +kernel

private def box1373_0_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram23_run8.bind (run row1373Orientation.signs 3 0x40a7a487a065))).map Grid.toRows)
private def box1373_0_gram23_run16 : Option (Grid 12) := box1373_0_gram23_run16Rows.map Grid.ofRows
private theorem box1373_0_gram23_run16_eq : (box1373_0_gram23_run8.bind (run row1373Orientation.signs 3 0x40a7a487a065)) = box1373_0_gram23_run16 := by decide +kernel

private theorem box1373_0_gram23_run : box1373_0_gram22_left.bind (run row1373Orientation.signs 19 0x40a7a487a065a084a0637063875380535062405184315360315076206520a865506360536530) = box1373_0_gram23_run16 :=
  run_from_eq row1373Orientation.signs 8 11 0x40a7a487a065a084a0637063875380535062405184315360315076206520a865506360536530 box1373_0_gram23_run0_eq (run_from_eq row1373Orientation.signs 8 3 0x40a7a487a065a084a063706387538053506240518431 box1373_0_gram23_run8_eq (box1373_0_gram23_run16_eq))

def box1373_0_gram23 : Tree 12 := .close 19 0x40a7a487a065a084a0637063875380535062405184315360315076206520a865506360536530
private theorem box1373_0_gram23_checked : box1373_0_gram23.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box1373_0_gram23_run (by decide +kernel)

private def box1373_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram22_right.bind (run row1373Orientation.signs 8 0xa08680a56084a074a873a063405164a7a487a385a375a084a873847354738753))).map Grid.toRows)
private def box1373_0_gram24_run0 : Option (Grid 12) := box1373_0_gram24_run0Rows.map Grid.ofRows
private theorem box1373_0_gram24_run0_eq : (box1373_0_gram22_right.bind (run row1373Orientation.signs 8 0xa08680a56084a074a873a063405164a7a487a385a375a084a873847354738753)) = box1373_0_gram24_run0 := by decide +kernel

private def box1373_0_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_0_gram24_run0.bind (run row1373Orientation.signs 8 0xa08680a56084a074a873a063405164a7))).map Grid.toRows)
private def box1373_0_gram24_run8 : Option (Grid 12) := box1373_0_gram24_run8Rows.map Grid.ofRows
private theorem box1373_0_gram24_run8_eq : (box1373_0_gram24_run0.bind (run row1373Orientation.signs 8 0xa08680a56084a074a873a063405164a7)) = box1373_0_gram24_run8 := by decide +kernel

private theorem box1373_0_gram24_run : box1373_0_gram22_right.bind (run row1373Orientation.signs 16 0xa08680a56084a074a873a063405164a7a487a385a375a084a873847354738753) = box1373_0_gram24_run8 :=
  run_from_eq row1373Orientation.signs 8 8 0xa08680a56084a074a873a063405164a7a487a385a375a084a873847354738753 box1373_0_gram24_run0_eq (box1373_0_gram24_run8_eq)

def box1373_0_gram24 : Tree 12 := .close 16 0xa08680a56084a074a873a063405164a7a487a385a375a084a873847354738753
private theorem box1373_0_gram24_checked : box1373_0_gram24.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box1373_0_gram24_run (by decide +kernel)

def box1373_0_gram22 : Tree 12 := .split 10 0x76436430a0755384608360528051405154705370 3 5 (-96095871139801) box1373_0_gram23 box1373_0_gram24
private theorem box1373_0_gram22_checked : box1373_0_gram22.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box1373_0_gram22_run box1373_0_gram22_left_eq box1373_0_gram22_right_eq box1373_0_gram23_checked box1373_0_gram24_checked

def box1373_0_gram0 : Tree 12 := .split 0 0x0 0 5 (108883598559678) box1373_0_gram1 box1373_0_gram22
private theorem box1373_0_gram0_checked : box1373_0_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_0_start = true :=
  Tree.checkToFrom_split_eq box1373_0_gram0_run box1373_0_gram0_left_eq box1373_0_gram0_right_eq box1373_0_gram1_checked box1373_0_gram22_checked

def box1373_0 : CoherenceTree 12 := .box box1373_0_gram0

theorem box1373_0_checked : box1373_0.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box1373_0_gram0)
    box1373_0_start_eq box1373_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
