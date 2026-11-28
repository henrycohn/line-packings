module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box1373_1_start : Option (Grid 12) := box1373_1_startRows.map Grid.ofRows
private theorem box1373_1_start_eq : (some (angleStart row1373Pattern row1373Cuts (204157319045446, 204526754952379))) = box1373_1_start := by decide +kernel

private def box1373_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_start.bind (run row1373Orientation.signs 2 0x95866582))).map Grid.toRows)
private def box1373_1_gram0_run0 : Option (Grid 12) := box1373_1_gram0_run0Rows.map Grid.ofRows
private theorem box1373_1_gram0_run0_eq : (box1373_1_start.bind (run row1373Orientation.signs 2 0x95866582)) = box1373_1_gram0_run0 := by decide +kernel

private theorem box1373_1_gram0_run : box1373_1_start.bind (run row1373Orientation.signs 2 0x95866582) = box1373_1_gram0_run0 :=
  box1373_1_gram0_run0_eq

private def box1373_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram0_run0 0 0 0 5 (109603744591009) false).map Grid.toRows)
private def box1373_1_gram0_left : Option (Grid 12) := box1373_1_gram0_leftRows.map Grid.ofRows
private theorem box1373_1_gram0_left_eq : splitChild? row1373Orientation.signs box1373_1_gram0_run0 0 0 0 5 (109603744591009) false = box1373_1_gram0_left := by decide +kernel

private def box1373_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram0_run0 0 0 0 5 (109603744591009) true).map Grid.toRows)
private def box1373_1_gram0_right : Option (Grid 12) := box1373_1_gram0_rightRows.map Grid.ofRows
private theorem box1373_1_gram0_right_eq : splitChild? row1373Orientation.signs box1373_1_gram0_run0 0 0 0 5 (109603744591009) true = box1373_1_gram0_right := by decide +kernel

private theorem box1373_1_gram1_run : box1373_1_gram0_left.bind (run row1373Orientation.signs 0 0x0) = box1373_1_gram0_left :=
  run_from_zero row1373Orientation.signs 0 box1373_1_gram0_left

private def box1373_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram0_left 0 0 3 5 (-112343550473023) false).map Grid.toRows)
private def box1373_1_gram1_left : Option (Grid 12) := box1373_1_gram1_leftRows.map Grid.ofRows
private theorem box1373_1_gram1_left_eq : splitChild? row1373Orientation.signs box1373_1_gram0_left 0 0 3 5 (-112343550473023) false = box1373_1_gram1_left := by decide +kernel

private def box1373_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram0_left 0 0 3 5 (-112343550473023) true).map Grid.toRows)
private def box1373_1_gram1_right : Option (Grid 12) := box1373_1_gram1_rightRows.map Grid.ofRows
private theorem box1373_1_gram1_right_eq : splitChild? row1373Orientation.signs box1373_1_gram0_left 0 0 3 5 (-112343550473023) true = box1373_1_gram1_right := by decide +kernel

private def box1373_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram1_left.bind (run row1373Orientation.signs 3 0x40313175a365))).map Grid.toRows)
private def box1373_1_gram2_run0 : Option (Grid 12) := box1373_1_gram2_run0Rows.map Grid.ofRows
private theorem box1373_1_gram2_run0_eq : (box1373_1_gram1_left.bind (run row1373Orientation.signs 3 0x40313175a365)) = box1373_1_gram2_run0 := by decide +kernel

private theorem box1373_1_gram2_run : box1373_1_gram1_left.bind (run row1373Orientation.signs 3 0x40313175a365) = box1373_1_gram2_run0 :=
  box1373_1_gram2_run0_eq

private def box1373_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram2_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box1373_1_gram2_left : Option (Grid 12) := box1373_1_gram2_leftRows.map Grid.ofRows
private theorem box1373_1_gram2_left_eq : splitChild? row1373Orientation.signs box1373_1_gram2_run0 0 0 0 5 (62142239410324) false = box1373_1_gram2_left := by decide +kernel

private def box1373_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram2_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box1373_1_gram2_right : Option (Grid 12) := box1373_1_gram2_rightRows.map Grid.ofRows
private theorem box1373_1_gram2_right_eq : splitChild? row1373Orientation.signs box1373_1_gram2_run0 0 0 0 5 (62142239410324) true = box1373_1_gram2_right := by decide +kernel

private def box1373_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram2_left.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a065603254714031502132507150215065305021315021507120a063605350212150))).map Grid.toRows)
private def box1373_1_gram3_run0 : Option (Grid 12) := box1373_1_gram3_run0Rows.map Grid.ofRows
private theorem box1373_1_gram3_run0_eq : (box1373_1_gram2_left.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a065603254714031502132507150215065305021315021507120a063605350212150)) = box1373_1_gram3_run0 := by decide +kernel

private def box1373_1_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram3_run0.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a06560325471403150213250715021506530))).map Grid.toRows)
private def box1373_1_gram3_run8 : Option (Grid 12) := box1373_1_gram3_run8Rows.map Grid.ofRows
private theorem box1373_1_gram3_run8_eq : (box1373_1_gram3_run0.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a06560325471403150213250715021506530)) = box1373_1_gram3_run8 := by decide +kernel

private def box1373_1_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram3_run8.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a065))).map Grid.toRows)
private def box1373_1_gram3_run16 : Option (Grid 12) := box1373_1_gram3_run16Rows.map Grid.ofRows
private theorem box1373_1_gram3_run16_eq : (box1373_1_gram3_run8.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a065)) = box1373_1_gram3_run16 := by decide +kernel

private def box1373_1_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram3_run16.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a450))).map Grid.toRows)
private def box1373_1_gram3_run24 : Option (Grid 12) := box1373_1_gram3_run24Rows.map Grid.ofRows
private theorem box1373_1_gram3_run24_eq : (box1373_1_gram3_run16.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a450)) = box1373_1_gram3_run24 := by decide +kernel

private def box1373_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram3_run24.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120))).map Grid.toRows)
private def box1373_1_gram3_run32 : Option (Grid 12) := box1373_1_gram3_run32Rows.map Grid.ofRows
private theorem box1373_1_gram3_run32_eq : (box1373_1_gram3_run24.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120)) = box1373_1_gram3_run32 := by decide +kernel

private def box1373_1_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram3_run32.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021))).map Grid.toRows)
private def box1373_1_gram3_run40 : Option (Grid 12) := box1373_1_gram3_run40Rows.map Grid.ofRows
private theorem box1373_1_gram3_run40_eq : (box1373_1_gram3_run32.bind (run row1373Orientation.signs 8 0xa65165a0a560a1506520612060a5a065a05165315021)) = box1373_1_gram3_run40 := by decide +kernel

private def box1373_1_gram3_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram3_run40.bind (run row1373Orientation.signs 3 0xa65165a0a560))).map Grid.toRows)
private def box1373_1_gram3_run48 : Option (Grid 12) := box1373_1_gram3_run48Rows.map Grid.ofRows
private theorem box1373_1_gram3_run48_eq : (box1373_1_gram3_run40.bind (run row1373Orientation.signs 3 0xa65165a0a560)) = box1373_1_gram3_run48 := by decide +kernel

private theorem box1373_1_gram3_run : box1373_1_gram2_left.bind (run row1373Orientation.signs 51 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a065603254714031502132507150215065305021315021507120a063605350212150) = box1373_1_gram3_run48 :=
  run_from_eq row1373Orientation.signs 8 43 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a065603254714031502132507150215065305021315021507120a063605350212150 box1373_1_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 35 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a06560325471403150213250715021506530 box1373_1_gram3_run8_eq (run_from_eq row1373Orientation.signs 8 27 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a065 box1373_1_gram3_run16_eq (run_from_eq row1373Orientation.signs 8 19 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a450 box1373_1_gram3_run24_eq (run_from_eq row1373Orientation.signs 8 11 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120 box1373_1_gram3_run32_eq (run_from_eq row1373Orientation.signs 8 3 0xa65165a0a560a1506520612060a5a065a05165315021 box1373_1_gram3_run40_eq (box1373_1_gram3_run48_eq))))))

def box1373_1_gram3 : Tree 12 := .close 51 0xa65165a0a560a1506520612060a5a065a05165315021a174a163a052a251a450715021506120a186a1746032547140315021a170a45032507150215061203175a075a865a065603254714031502132507150215065305021315021507120a063605350212150
private theorem box1373_1_gram3_checked : box1373_1_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_1_gram3_run (by decide +kernel)

private def box1373_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram2_right.bind (run row1373Orientation.signs 4 0x6430a06360532150))).map Grid.toRows)
private def box1373_1_gram4_run0 : Option (Grid 12) := box1373_1_gram4_run0Rows.map Grid.ofRows
private theorem box1373_1_gram4_run0_eq : (box1373_1_gram2_right.bind (run row1373Orientation.signs 4 0x6430a06360532150)) = box1373_1_gram4_run0 := by decide +kernel

private theorem box1373_1_gram4_run : box1373_1_gram2_right.bind (run row1373Orientation.signs 4 0x6430a06360532150) = box1373_1_gram4_run0 :=
  box1373_1_gram4_run0_eq

private def box1373_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram4_run0 0 0 3 5 (-142841022909110) false).map Grid.toRows)
private def box1373_1_gram4_left : Option (Grid 12) := box1373_1_gram4_leftRows.map Grid.ofRows
private theorem box1373_1_gram4_left_eq : splitChild? row1373Orientation.signs box1373_1_gram4_run0 0 0 3 5 (-142841022909110) false = box1373_1_gram4_left := by decide +kernel

private def box1373_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram4_run0 0 0 3 5 (-142841022909110) true).map Grid.toRows)
private def box1373_1_gram4_right : Option (Grid 12) := box1373_1_gram4_rightRows.map Grid.ofRows
private theorem box1373_1_gram4_right_eq : splitChild? row1373Orientation.signs box1373_1_gram4_run0 0 0 3 5 (-142841022909110) true = box1373_1_gram4_right := by decide +kernel

private def box1373_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram4_left.bind (run row1373Orientation.signs 1 0x6053))).map Grid.toRows)
private def box1373_1_gram5_run0 : Option (Grid 12) := box1373_1_gram5_run0Rows.map Grid.ofRows
private theorem box1373_1_gram5_run0_eq : (box1373_1_gram4_left.bind (run row1373Orientation.signs 1 0x6053)) = box1373_1_gram5_run0 := by decide +kernel

private theorem box1373_1_gram5_run : box1373_1_gram4_left.bind (run row1373Orientation.signs 1 0x6053) = box1373_1_gram5_run0 :=
  box1373_1_gram5_run0_eq

def box1373_1_gram5 : Tree 12 := .close 1 0x6053
private theorem box1373_1_gram5_checked : box1373_1_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box1373_1_gram5_run (by decide +kernel)

private def box1373_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram4_right.bind (run row1373Orientation.signs 8 0x64818431a265316565313165653176206120875361536053))).map Grid.toRows)
private def box1373_1_gram6_run0 : Option (Grid 12) := box1373_1_gram6_run0Rows.map Grid.ofRows
private theorem box1373_1_gram6_run0_eq : (box1373_1_gram4_right.bind (run row1373Orientation.signs 8 0x64818431a265316565313165653176206120875361536053)) = box1373_1_gram6_run0 := by decide +kernel

private def box1373_1_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram6_run0.bind (run row1373Orientation.signs 4 0x64818431a2653165))).map Grid.toRows)
private def box1373_1_gram6_run8 : Option (Grid 12) := box1373_1_gram6_run8Rows.map Grid.ofRows
private theorem box1373_1_gram6_run8_eq : (box1373_1_gram6_run0.bind (run row1373Orientation.signs 4 0x64818431a2653165)) = box1373_1_gram6_run8 := by decide +kernel

private theorem box1373_1_gram6_run : box1373_1_gram4_right.bind (run row1373Orientation.signs 12 0x64818431a265316565313165653176206120875361536053) = box1373_1_gram6_run8 :=
  run_from_eq row1373Orientation.signs 8 4 0x64818431a265316565313165653176206120875361536053 box1373_1_gram6_run0_eq (box1373_1_gram6_run8_eq)

private def box1373_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram6_run8 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box1373_1_gram6_left : Option (Grid 12) := box1373_1_gram6_leftRows.map Grid.ofRows
private theorem box1373_1_gram6_left_eq : splitChild? row1373Orientation.signs box1373_1_gram6_run8 0 0 0 5 (85872992000666) false = box1373_1_gram6_left := by decide +kernel

private def box1373_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram6_run8 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box1373_1_gram6_right : Option (Grid 12) := box1373_1_gram6_rightRows.map Grid.ofRows
private theorem box1373_1_gram6_right_eq : splitChild? row1373Orientation.signs box1373_1_gram6_run8 0 0 0 5 (85872992000666) true = box1373_1_gram6_right := by decide +kernel

private def box1373_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram6_left.bind (run row1373Orientation.signs 8 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450548676858175a865a065718364516531843154314031317571507120a0752150))).map Grid.toRows)
private def box1373_1_gram7_run0 : Option (Grid 12) := box1373_1_gram7_run0Rows.map Grid.ofRows
private theorem box1373_1_gram7_run0_eq : (box1373_1_gram6_left.bind (run row1373Orientation.signs 8 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450548676858175a865a065718364516531843154314031317571507120a0752150)) = box1373_1_gram7_run0 := by decide +kernel

private def box1373_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram7_run0.bind (run row1373Orientation.signs 8 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450548676858175a865a065718364516531))).map Grid.toRows)
private def box1373_1_gram7_run8 : Option (Grid 12) := box1373_1_gram7_run8Rows.map Grid.ofRows
private theorem box1373_1_gram7_run8_eq : (box1373_1_gram7_run0.bind (run row1373Orientation.signs 8 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450548676858175a865a065718364516531)) = box1373_1_gram7_run8 := by decide +kernel

private def box1373_1_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram7_run8.bind (run row1373Orientation.signs 8 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450))).map Grid.toRows)
private def box1373_1_gram7_run16 : Option (Grid 12) := box1373_1_gram7_run16Rows.map Grid.ofRows
private theorem box1373_1_gram7_run16_eq : (box1373_1_gram7_run8.bind (run row1373Orientation.signs 8 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450)) = box1373_1_gram7_run16 := by decide +kernel

private def box1373_1_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram7_run16.bind (run row1373Orientation.signs 8 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481))).map Grid.toRows)
private def box1373_1_gram7_run24 : Option (Grid 12) := box1373_1_gram7_run24Rows.map Grid.ofRows
private theorem box1373_1_gram7_run24_eq : (box1373_1_gram7_run16.bind (run row1373Orientation.signs 8 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481)) = box1373_1_gram7_run24 := by decide +kernel

private def box1373_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram7_run24.bind (run row1373Orientation.signs 7 0xa062605265a165a0a150612060a5))).map Grid.toRows)
private def box1373_1_gram7_run32 : Option (Grid 12) := box1373_1_gram7_run32Rows.map Grid.ofRows
private theorem box1373_1_gram7_run32_eq : (box1373_1_gram7_run24.bind (run row1373Orientation.signs 7 0xa062605265a165a0a150612060a5)) = box1373_1_gram7_run32 := by decide +kernel

private theorem box1373_1_gram7_run : box1373_1_gram6_left.bind (run row1373Orientation.signs 39 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450548676858175a865a065718364516531843154314031317571507120a0752150) = box1373_1_gram7_run32 :=
  run_from_eq row1373Orientation.signs 8 31 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450548676858175a865a065718364516531843154314031317571507120a0752150 box1373_1_gram7_run0_eq (run_from_eq row1373Orientation.signs 8 23 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450548676858175a865a065718364516531 box1373_1_gram7_run8_eq (run_from_eq row1373Orientation.signs 8 15 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450 box1373_1_gram7_run16_eq (run_from_eq row1373Orientation.signs 8 7 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481 box1373_1_gram7_run24_eq (box1373_1_gram7_run32_eq))))

def box1373_1_gram7 : Tree 12 := .close 39 0xa062605265a165a0a150612060a5a174a051a4505410a1744063a072a481a25164a7a1868175a1747183a170a450548676858175a865a065718364516531843154314031317571507120a0752150
private theorem box1373_1_gram7_checked : box1373_1_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box1373_1_gram7_run (by decide +kernel)

private def box1373_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram6_right.bind (run row1373Orientation.signs 8 0xa165a1747183a45071506520712061205486a186a865a0656053a152645140515431315021506530))).map Grid.toRows)
private def box1373_1_gram8_run0 : Option (Grid 12) := box1373_1_gram8_run0Rows.map Grid.ofRows
private theorem box1373_1_gram8_run0_eq : (box1373_1_gram6_right.bind (run row1373Orientation.signs 8 0xa165a1747183a45071506520712061205486a186a865a0656053a152645140515431315021506530)) = box1373_1_gram8_run0 := by decide +kernel

private def box1373_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram8_run0.bind (run row1373Orientation.signs 8 0xa165a1747183a45071506520712061205486a186a865a065))).map Grid.toRows)
private def box1373_1_gram8_run8 : Option (Grid 12) := box1373_1_gram8_run8Rows.map Grid.ofRows
private theorem box1373_1_gram8_run8_eq : (box1373_1_gram8_run0.bind (run row1373Orientation.signs 8 0xa165a1747183a45071506520712061205486a186a865a065)) = box1373_1_gram8_run8 := by decide +kernel

private def box1373_1_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram8_run8.bind (run row1373Orientation.signs 4 0xa165a1747183a450))).map Grid.toRows)
private def box1373_1_gram8_run16 : Option (Grid 12) := box1373_1_gram8_run16Rows.map Grid.ofRows
private theorem box1373_1_gram8_run16_eq : (box1373_1_gram8_run8.bind (run row1373Orientation.signs 4 0xa165a1747183a450)) = box1373_1_gram8_run16 := by decide +kernel

private theorem box1373_1_gram8_run : box1373_1_gram6_right.bind (run row1373Orientation.signs 20 0xa165a1747183a45071506520712061205486a186a865a0656053a152645140515431315021506530) = box1373_1_gram8_run16 :=
  run_from_eq row1373Orientation.signs 8 12 0xa165a1747183a45071506520712061205486a186a865a0656053a152645140515431315021506530 box1373_1_gram8_run0_eq (run_from_eq row1373Orientation.signs 8 4 0xa165a1747183a45071506520712061205486a186a865a065 box1373_1_gram8_run8_eq (box1373_1_gram8_run16_eq))

def box1373_1_gram8 : Tree 12 := .close 20 0xa165a1747183a45071506520712061205486a186a865a0656053a152645140515431315021506530
private theorem box1373_1_gram8_checked : box1373_1_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box1373_1_gram8_run (by decide +kernel)

def box1373_1_gram6 : Tree 12 := .split 12 0x64818431a265316565313165653176206120875361536053 0 5 (85872992000666) box1373_1_gram7 box1373_1_gram8
private theorem box1373_1_gram6_checked : box1373_1_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box1373_1_gram6_run box1373_1_gram6_left_eq box1373_1_gram6_right_eq box1373_1_gram7_checked box1373_1_gram8_checked

def box1373_1_gram4 : Tree 12 := .split 4 0x6430a06360532150 3 5 (-142841022909110) box1373_1_gram5 box1373_1_gram6
private theorem box1373_1_gram4_checked : box1373_1_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box1373_1_gram4_run box1373_1_gram4_left_eq box1373_1_gram4_right_eq box1373_1_gram5_checked box1373_1_gram6_checked

def box1373_1_gram2 : Tree 12 := .split 3 0x40313175a365 0 5 (62142239410324) box1373_1_gram3 box1373_1_gram4
private theorem box1373_1_gram2_checked : box1373_1_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_1_gram2_run box1373_1_gram2_left_eq box1373_1_gram2_right_eq box1373_1_gram3_checked box1373_1_gram4_checked

private def box1373_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram1_right.bind (run row1373Orientation.signs 4 0xa385538454738753))).map Grid.toRows)
private def box1373_1_gram9_run0 : Option (Grid 12) := box1373_1_gram9_run0Rows.map Grid.ofRows
private theorem box1373_1_gram9_run0_eq : (box1373_1_gram1_right.bind (run row1373Orientation.signs 4 0xa385538454738753)) = box1373_1_gram9_run0 := by decide +kernel

private theorem box1373_1_gram9_run : box1373_1_gram1_right.bind (run row1373Orientation.signs 4 0xa385538454738753) = box1373_1_gram9_run0 :=
  box1373_1_gram9_run0_eq

private def box1373_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram9_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box1373_1_gram9_left : Option (Grid 12) := box1373_1_gram9_leftRows.map Grid.ofRows
private theorem box1373_1_gram9_left_eq : splitChild? row1373Orientation.signs box1373_1_gram9_run0 0 0 0 5 (62142239410324) false = box1373_1_gram9_left := by decide +kernel

private def box1373_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram9_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box1373_1_gram9_right : Option (Grid 12) := box1373_1_gram9_rightRows.map Grid.ofRows
private theorem box1373_1_gram9_right_eq : splitChild? row1373Orientation.signs box1373_1_gram9_run0 0 0 0 5 (62142239410324) true = box1373_1_gram9_right := by decide +kernel

private def box1373_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram9_left.bind (run row1373Orientation.signs 8 0x502121505021215031745021715021505021215050212150502121507120807550212150))).map Grid.toRows)
private def box1373_1_gram10_run0 : Option (Grid 12) := box1373_1_gram10_run0Rows.map Grid.ofRows
private theorem box1373_1_gram10_run0_eq : (box1373_1_gram9_left.bind (run row1373Orientation.signs 8 0x502121505021215031745021715021505021215050212150502121507120807550212150)) = box1373_1_gram10_run0 := by decide +kernel

private def box1373_1_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram10_run0.bind (run row1373Orientation.signs 8 0x5021215050212150317450217150215050212150))).map Grid.toRows)
private def box1373_1_gram10_run8 : Option (Grid 12) := box1373_1_gram10_run8Rows.map Grid.ofRows
private theorem box1373_1_gram10_run8_eq : (box1373_1_gram10_run0.bind (run row1373Orientation.signs 8 0x5021215050212150317450217150215050212150)) = box1373_1_gram10_run8 := by decide +kernel

private def box1373_1_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram10_run8.bind (run row1373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box1373_1_gram10_run16 : Option (Grid 12) := box1373_1_gram10_run16Rows.map Grid.ofRows
private theorem box1373_1_gram10_run16_eq : (box1373_1_gram10_run8.bind (run row1373Orientation.signs 2 0x50212150)) = box1373_1_gram10_run16 := by decide +kernel

private theorem box1373_1_gram10_run : box1373_1_gram9_left.bind (run row1373Orientation.signs 18 0x502121505021215031745021715021505021215050212150502121507120807550212150) = box1373_1_gram10_run16 :=
  run_from_eq row1373Orientation.signs 8 10 0x502121505021215031745021715021505021215050212150502121507120807550212150 box1373_1_gram10_run0_eq (run_from_eq row1373Orientation.signs 8 2 0x5021215050212150317450217150215050212150 box1373_1_gram10_run8_eq (box1373_1_gram10_run16_eq))

private def box1373_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram10_run16 0 0 3 5 (-69870525767620) false).map Grid.toRows)
private def box1373_1_gram10_left : Option (Grid 12) := box1373_1_gram10_leftRows.map Grid.ofRows
private theorem box1373_1_gram10_left_eq : splitChild? row1373Orientation.signs box1373_1_gram10_run16 0 0 3 5 (-69870525767620) false = box1373_1_gram10_left := by decide +kernel

private def box1373_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram10_run16 0 0 3 5 (-69870525767620) true).map Grid.toRows)
private def box1373_1_gram10_right : Option (Grid 12) := box1373_1_gram10_rightRows.map Grid.ofRows
private theorem box1373_1_gram10_right_eq : splitChild? row1373Orientation.signs box1373_1_gram10_run16 0 0 3 5 (-69870525767620) true = box1373_1_gram10_right := by decide +kernel

private def box1373_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram10_left.bind (run row1373Orientation.signs 8 0x325032a6a354a453a28132515431a8708250315080a581753175a174a0547083a453405354718031403171503175a0757083a8735473875380538021))).map Grid.toRows)
private def box1373_1_gram11_run0 : Option (Grid 12) := box1373_1_gram11_run0Rows.map Grid.ofRows
private theorem box1373_1_gram11_run0_eq : (box1373_1_gram10_left.bind (run row1373Orientation.signs 8 0x325032a6a354a453a28132515431a8708250315080a581753175a174a0547083a453405354718031403171503175a0757083a8735473875380538021)) = box1373_1_gram11_run0 := by decide +kernel

private def box1373_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram11_run0.bind (run row1373Orientation.signs 8 0x325032a6a354a453a28132515431a8708250315080a581753175a174a0547083a45340535471803140317150))).map Grid.toRows)
private def box1373_1_gram11_run8 : Option (Grid 12) := box1373_1_gram11_run8Rows.map Grid.ofRows
private theorem box1373_1_gram11_run8_eq : (box1373_1_gram11_run0.bind (run row1373Orientation.signs 8 0x325032a6a354a453a28132515431a8708250315080a581753175a174a0547083a45340535471803140317150)) = box1373_1_gram11_run8 := by decide +kernel

private def box1373_1_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram11_run8.bind (run row1373Orientation.signs 8 0x325032a6a354a453a28132515431a8708250315080a581753175a174))).map Grid.toRows)
private def box1373_1_gram11_run16 : Option (Grid 12) := box1373_1_gram11_run16Rows.map Grid.ofRows
private theorem box1373_1_gram11_run16_eq : (box1373_1_gram11_run8.bind (run row1373Orientation.signs 8 0x325032a6a354a453a28132515431a8708250315080a581753175a174)) = box1373_1_gram11_run16 := by decide +kernel

private def box1373_1_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram11_run16.bind (run row1373Orientation.signs 6 0x325032a6a354a453a2813251))).map Grid.toRows)
private def box1373_1_gram11_run24 : Option (Grid 12) := box1373_1_gram11_run24Rows.map Grid.ofRows
private theorem box1373_1_gram11_run24_eq : (box1373_1_gram11_run16.bind (run row1373Orientation.signs 6 0x325032a6a354a453a2813251)) = box1373_1_gram11_run24 := by decide +kernel

private theorem box1373_1_gram11_run : box1373_1_gram10_left.bind (run row1373Orientation.signs 30 0x325032a6a354a453a28132515431a8708250315080a581753175a174a0547083a453405354718031403171503175a0757083a8735473875380538021) = box1373_1_gram11_run24 :=
  run_from_eq row1373Orientation.signs 8 22 0x325032a6a354a453a28132515431a8708250315080a581753175a174a0547083a453405354718031403171503175a0757083a8735473875380538021 box1373_1_gram11_run0_eq (run_from_eq row1373Orientation.signs 8 14 0x325032a6a354a453a28132515431a8708250315080a581753175a174a0547083a45340535471803140317150 box1373_1_gram11_run8_eq (run_from_eq row1373Orientation.signs 8 6 0x325032a6a354a453a28132515431a8708250315080a581753175a174 box1373_1_gram11_run16_eq (box1373_1_gram11_run24_eq)))

def box1373_1_gram11 : Tree 12 := .close 30 0x325032a6a354a453a28132515431a8708250315080a581753175a174a0547083a453405354718031403171503175a0757083a8735473875380538021
private theorem box1373_1_gram11_checked : box1373_1_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box1373_1_gram11_run (by decide +kernel)

private def box1373_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram10_right.bind (run row1373Orientation.signs 5 0x54735431532131503210))).map Grid.toRows)
private def box1373_1_gram12_run0 : Option (Grid 12) := box1373_1_gram12_run0Rows.map Grid.ofRows
private theorem box1373_1_gram12_run0_eq : (box1373_1_gram10_right.bind (run row1373Orientation.signs 5 0x54735431532131503210)) = box1373_1_gram12_run0 := by decide +kernel

private theorem box1373_1_gram12_run : box1373_1_gram10_right.bind (run row1373Orientation.signs 5 0x54735431532131503210) = box1373_1_gram12_run0 :=
  box1373_1_gram12_run0_eq

def box1373_1_gram12 : Tree 12 := .close 5 0x54735431532131503210
private theorem box1373_1_gram12_checked : box1373_1_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box1373_1_gram12_run (by decide +kernel)

def box1373_1_gram10 : Tree 12 := .split 18 0x502121505021215031745021715021505021215050212150502121507120807550212150 3 5 (-69870525767620) box1373_1_gram11 box1373_1_gram12
private theorem box1373_1_gram10_checked : box1373_1_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box1373_1_gram10_run box1373_1_gram10_left_eq box1373_1_gram10_right_eq box1373_1_gram11_checked box1373_1_gram12_checked

private theorem box1373_1_gram13_run : box1373_1_gram9_right.bind (run row1373Orientation.signs 0 0x0) = box1373_1_gram9_right :=
  run_from_zero row1373Orientation.signs 0 box1373_1_gram9_right

private def box1373_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram9_right 0 0 3 5 (-69870525767620) false).map Grid.toRows)
private def box1373_1_gram13_left : Option (Grid 12) := box1373_1_gram13_leftRows.map Grid.ofRows
private theorem box1373_1_gram13_left_eq : splitChild? row1373Orientation.signs box1373_1_gram9_right 0 0 3 5 (-69870525767620) false = box1373_1_gram13_left := by decide +kernel

private def box1373_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram9_right 0 0 3 5 (-69870525767620) true).map Grid.toRows)
private def box1373_1_gram13_right : Option (Grid 12) := box1373_1_gram13_rightRows.map Grid.ofRows
private theorem box1373_1_gram13_right_eq : splitChild? row1373Orientation.signs box1373_1_gram9_right 0 0 3 5 (-69870525767620) true = box1373_1_gram13_right := by decide +kernel

private def box1373_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram13_left.bind (run row1373Orientation.signs 8 0x643064a7403176a8a4873184847387536053))).map Grid.toRows)
private def box1373_1_gram14_run0 : Option (Grid 12) := box1373_1_gram14_run0Rows.map Grid.ofRows
private theorem box1373_1_gram14_run0_eq : (box1373_1_gram13_left.bind (run row1373Orientation.signs 8 0x643064a7403176a8a4873184847387536053)) = box1373_1_gram14_run0 := by decide +kernel

private def box1373_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram14_run0.bind (run row1373Orientation.signs 1 0x6430))).map Grid.toRows)
private def box1373_1_gram14_run8 : Option (Grid 12) := box1373_1_gram14_run8Rows.map Grid.ofRows
private theorem box1373_1_gram14_run8_eq : (box1373_1_gram14_run0.bind (run row1373Orientation.signs 1 0x6430)) = box1373_1_gram14_run8 := by decide +kernel

private theorem box1373_1_gram14_run : box1373_1_gram13_left.bind (run row1373Orientation.signs 9 0x643064a7403176a8a4873184847387536053) = box1373_1_gram14_run8 :=
  run_from_eq row1373Orientation.signs 8 1 0x643064a7403176a8a4873184847387536053 box1373_1_gram14_run0_eq (box1373_1_gram14_run8_eq)

private def box1373_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram14_run8 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box1373_1_gram14_left : Option (Grid 12) := box1373_1_gram14_leftRows.map Grid.ofRows
private theorem box1373_1_gram14_left_eq : splitChild? row1373Orientation.signs box1373_1_gram14_run8 0 0 0 5 (85872992000666) false = box1373_1_gram14_left := by decide +kernel

private def box1373_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram14_run8 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box1373_1_gram14_right : Option (Grid 12) := box1373_1_gram14_rightRows.map Grid.ofRows
private theorem box1373_1_gram14_right_eq : splitChild? row1373Orientation.signs box1373_1_gram14_run8 0 0 0 5 (85872992000666) true = box1373_1_gram14_right := by decide +kernel

private def box1373_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram14_left.bind (run row1373Orientation.signs 3 0x7120a0752150))).map Grid.toRows)
private def box1373_1_gram15_run0 : Option (Grid 12) := box1373_1_gram15_run0Rows.map Grid.ofRows
private theorem box1373_1_gram15_run0_eq : (box1373_1_gram14_left.bind (run row1373Orientation.signs 3 0x7120a0752150)) = box1373_1_gram15_run0 := by decide +kernel

private theorem box1373_1_gram15_run : box1373_1_gram14_left.bind (run row1373Orientation.signs 3 0x7120a0752150) = box1373_1_gram15_run0 :=
  box1373_1_gram15_run0_eq

private def box1373_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram15_run0 0 0 3 5 (-91107038120322) false).map Grid.toRows)
private def box1373_1_gram15_left : Option (Grid 12) := box1373_1_gram15_leftRows.map Grid.ofRows
private theorem box1373_1_gram15_left_eq : splitChild? row1373Orientation.signs box1373_1_gram15_run0 0 0 3 5 (-91107038120322) false = box1373_1_gram15_left := by decide +kernel

private def box1373_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram15_run0 0 0 3 5 (-91107038120322) true).map Grid.toRows)
private def box1373_1_gram15_right : Option (Grid 12) := box1373_1_gram15_rightRows.map Grid.ofRows
private theorem box1373_1_gram15_right_eq : splitChild? row1373Orientation.signs box1373_1_gram15_run0 0 0 3 5 (-91107038120322) true = box1373_1_gram15_right := by decide +kernel

private def box1373_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram15_left.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265a17486737150612076a8a487a875817580758473547387537653615370536053))).map Grid.toRows)
private def box1373_1_gram16_run0 : Option (Grid 12) := box1373_1_gram16_run0Rows.map Grid.ofRows
private theorem box1373_1_gram16_run0_eq : (box1373_1_gram15_left.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265a17486737150612076a8a487a875817580758473547387537653615370536053)) = box1373_1_gram16_run0 := by decide +kernel

private def box1373_1_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run0.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265a17486737150612076a8a487a8758175))).map Grid.toRows)
private def box1373_1_gram16_run8 : Option (Grid 12) := box1373_1_gram16_run8Rows.map Grid.ofRows
private theorem box1373_1_gram16_run8_eq : (box1373_1_gram16_run0.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265a17486737150612076a8a487a8758175)) = box1373_1_gram16_run8 := by decide +kernel

private def box1373_1_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run8.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265))).map Grid.toRows)
private def box1373_1_gram16_run16 : Option (Grid 12) := box1373_1_gram16_run16Rows.map Grid.ofRows
private theorem box1373_1_gram16_run16_eq : (box1373_1_gram16_run8.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265)) = box1373_1_gram16_run16 := by decide +kernel

private def box1373_1_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run16.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a3545410))).map Grid.toRows)
private def box1373_1_gram16_run24 : Option (Grid 12) := box1373_1_gram16_run24Rows.map Grid.ofRows
private theorem box1373_1_gram16_run24_eq : (box1373_1_gram16_run16.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a3545410)) = box1373_1_gram16_run24 := by decide +kernel

private def box1373_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run24.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a15065206120))).map Grid.toRows)
private def box1373_1_gram16_run32 : Option (Grid 12) := box1373_1_gram16_run32Rows.map Grid.ofRows
private theorem box1373_1_gram16_run32_eq : (box1373_1_gram16_run24.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a15065206120)) = box1373_1_gram16_run32 := by decide +kernel

private def box1373_1_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run32.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265))).map Grid.toRows)
private def box1373_1_gram16_run40 : Option (Grid 12) := box1373_1_gram16_run40Rows.map Grid.ofRows
private theorem box1373_1_gram16_run40_eq : (box1373_1_gram16_run32.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265)) = box1373_1_gram16_run40 := by decide +kernel

private def box1373_1_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run40.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520))).map Grid.toRows)
private def box1373_1_gram16_run48 : Option (Grid 12) := box1373_1_gram16_run48Rows.map Grid.ofRows
private theorem box1373_1_gram16_run48_eq : (box1373_1_gram16_run40.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520)) = box1373_1_gram16_run48 := by decide +kernel

private def box1373_1_gram16_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run48.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265))).map Grid.toRows)
private def box1373_1_gram16_run56 : Option (Grid 12) := box1373_1_gram16_run56Rows.map Grid.ofRows
private theorem box1373_1_gram16_run56_eq : (box1373_1_gram16_run48.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265)) = box1373_1_gram16_run56 := by decide +kernel

private def box1373_1_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run56.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a870))).map Grid.toRows)
private def box1373_1_gram16_run64 : Option (Grid 12) := box1373_1_gram16_run64Rows.map Grid.ofRows
private theorem box1373_1_gram16_run64_eq : (box1373_1_gram16_run56.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a870)) = box1373_1_gram16_run64 := by decide +kernel

private def box1373_1_gram16_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run64.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a174))).map Grid.toRows)
private def box1373_1_gram16_run72 : Option (Grid 12) := box1373_1_gram16_run72Rows.map Grid.ofRows
private theorem box1373_1_gram16_run72_eq : (box1373_1_gram16_run64.bind (run row1373Orientation.signs 8 0x31a6a385a354a861546165206120541064a861a860a740a7a487a174)) = box1373_1_gram16_run72 := by decide +kernel

private def box1373_1_gram16_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram16_run72.bind (run row1373Orientation.signs 6 0x31a6a385a354a86154616520))).map Grid.toRows)
private def box1373_1_gram16_run80 : Option (Grid 12) := box1373_1_gram16_run80Rows.map Grid.ofRows
private theorem box1373_1_gram16_run80_eq : (box1373_1_gram16_run72.bind (run row1373Orientation.signs 6 0x31a6a385a354a86154616520)) = box1373_1_gram16_run80 := by decide +kernel

private theorem box1373_1_gram16_run : box1373_1_gram15_left.bind (run row1373Orientation.signs 86 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265a17486737150612076a8a487a875817580758473547387537653615370536053) = box1373_1_gram16_run80 :=
  run_from_eq row1373Orientation.signs 8 78 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265a17486737150612076a8a487a875817580758473547387537653615370536053 box1373_1_gram16_run0_eq (run_from_eq row1373Orientation.signs 8 70 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265a17486737150612076a8a487a8758175 box1373_1_gram16_run8_eq (run_from_eq row1373Orientation.signs 8 62 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265 box1373_1_gram16_run16_eq (run_from_eq row1373Orientation.signs 8 54 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a3545410 box1373_1_gram16_run24_eq (run_from_eq row1373Orientation.signs 8 46 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a15065206120 box1373_1_gram16_run32_eq (run_from_eq row1373Orientation.signs 8 38 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265 box1373_1_gram16_run40_eq (run_from_eq row1373Orientation.signs 8 30 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520 box1373_1_gram16_run48_eq (run_from_eq row1373Orientation.signs 8 22 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265 box1373_1_gram16_run56_eq (run_from_eq row1373Orientation.signs 8 14 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a870 box1373_1_gram16_run64_eq (run_from_eq row1373Orientation.signs 8 6 0x31a6a385a354a861546165206120541064a861a860a740a7a487a174 box1373_1_gram16_run72_eq (box1373_1_gram16_run80_eq))))))))))

def box1373_1_gram16 : Tree 12 := .close 86 0x31a6a385a354a861546165206120541064a861a860a740a7a487a1748673a453a062a381a861a251a051a8706120541076a860a740a7a18680a5a265a1748673a062a861a251a051a8706520612076a861a860a7a487a18680a5a265a063a381a861a051a870a1506520612060a780a5a051a186a873a063a35454104063a0726481a281403164a731758265a17486737150612076a8a487a875817580758473547387537653615370536053
private theorem box1373_1_gram16_checked : box1373_1_gram16.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box1373_1_gram16_run (by decide +kernel)

private def box1373_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram15_right.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a865a864a884a743a7a487a385a875a37580756184548384735473875361536053))).map Grid.toRows)
private def box1373_1_gram17_run0 : Option (Grid 12) := box1373_1_gram17_run0Rows.map Grid.ofRows
private theorem box1373_1_gram17_run0_eq : (box1373_1_gram15_right.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a865a864a884a743a7a487a385a875a37580756184548384735473875361536053)) = box1373_1_gram17_run0 := by decide +kernel

private def box1373_1_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram17_run0.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a865a864a884a743a7a487a385a875a375))).map Grid.toRows)
private def box1373_1_gram17_run8 : Option (Grid 12) := box1373_1_gram17_run8Rows.map Grid.ofRows
private theorem box1373_1_gram17_run8_eq : (box1373_1_gram17_run0.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a865a864a884a743a7a487a385a875a375)) = box1373_1_gram17_run8 := by decide +kernel

private def box1373_1_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram17_run8.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a8))).map Grid.toRows)
private def box1373_1_gram17_run16 : Option (Grid 12) := box1373_1_gram17_run16Rows.map Grid.ofRows
private theorem box1373_1_gram17_run16_eq : (box1373_1_gram17_run8.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a8)) = box1373_1_gram17_run16 := by decide +kernel

private def box1373_1_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram17_run16.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a874a07470838673a0634063))).map Grid.toRows)
private def box1373_1_gram17_run24 : Option (Grid 12) := box1373_1_gram17_run24Rows.map Grid.ofRows
private theorem box1373_1_gram17_run24_eq : (box1373_1_gram17_run16.bind (run row1373Orientation.signs 8 0xa08780a670a6a08680a56084a874a07470838673a0634063)) = box1373_1_gram17_run24 := by decide +kernel

private def box1373_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram17_run24.bind (run row1373Orientation.signs 4 0xa08780a670a6a086))).map Grid.toRows)
private def box1373_1_gram17_run32 : Option (Grid 12) := box1373_1_gram17_run32Rows.map Grid.ofRows
private theorem box1373_1_gram17_run32_eq : (box1373_1_gram17_run24.bind (run row1373Orientation.signs 4 0xa08780a670a6a086)) = box1373_1_gram17_run32 := by decide +kernel

private theorem box1373_1_gram17_run : box1373_1_gram15_right.bind (run row1373Orientation.signs 36 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a865a864a884a743a7a487a385a875a37580756184548384735473875361536053) = box1373_1_gram17_run32 :=
  run_from_eq row1373Orientation.signs 8 28 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a865a864a884a743a7a487a385a875a37580756184548384735473875361536053 box1373_1_gram17_run0_eq (run_from_eq row1373Orientation.signs 8 20 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a865a864a884a743a7a487a385a875a375 box1373_1_gram17_run8_eq (run_from_eq row1373Orientation.signs 8 12 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a8 box1373_1_gram17_run16_eq (run_from_eq row1373Orientation.signs 8 4 0xa08780a670a6a08680a56084a874a07470838673a0634063 box1373_1_gram17_run24_eq (box1373_1_gram17_run32_eq))))

def box1373_1_gram17 : Tree 12 := .close 36 0xa08780a670a6a08680a56084a874a07470838673a0634063765380536543804364514051612076a865a864a884a743a7a487a385a875a37580756184548384735473875361536053
private theorem box1373_1_gram17_checked : box1373_1_gram17.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box1373_1_gram17_run (by decide +kernel)

def box1373_1_gram15 : Tree 12 := .split 3 0x7120a0752150 3 5 (-91107038120322) box1373_1_gram16 box1373_1_gram17
private theorem box1373_1_gram15_checked : box1373_1_gram15.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box1373_1_gram15_run box1373_1_gram15_left_eq box1373_1_gram15_right_eq box1373_1_gram16_checked box1373_1_gram17_checked

private def box1373_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram14_right.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a453604340515470643054108265a3544063405154706430712054104063605340512150))).map Grid.toRows)
private def box1373_1_gram18_run0 : Option (Grid 12) := box1373_1_gram18_run0Rows.map Grid.ofRows
private theorem box1373_1_gram18_run0_eq : (box1373_1_gram14_right.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a453604340515470643054108265a3544063405154706430712054104063605340512150)) = box1373_1_gram18_run0 := by decide +kernel

private def box1373_1_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram18_run0.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a453604340515470643054108265a35440634051))).map Grid.toRows)
private def box1373_1_gram18_run8 : Option (Grid 12) := box1373_1_gram18_run8Rows.map Grid.ofRows
private theorem box1373_1_gram18_run8_eq : (box1373_1_gram18_run0.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a453604340515470643054108265a35440634051)) = box1373_1_gram18_run8 := by decide +kernel

private def box1373_1_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram18_run8.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a4536043))).map Grid.toRows)
private def box1373_1_gram18_run16 : Option (Grid 12) := box1373_1_gram18_run16Rows.map Grid.ofRows
private theorem box1373_1_gram18_run16_eq : (box1373_1_gram18_run8.bind (run row1373Orientation.signs 8 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a4536043)) = box1373_1_gram18_run16 := by decide +kernel

private def box1373_1_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram18_run16.bind (run row1373Orientation.signs 7 0xa062605265a1a251a051a150a120))).map Grid.toRows)
private def box1373_1_gram18_run24 : Option (Grid 12) := box1373_1_gram18_run24Rows.map Grid.ofRows
private theorem box1373_1_gram18_run24_eq : (box1373_1_gram18_run16.bind (run row1373Orientation.signs 7 0xa062605265a1a251a051a150a120)) = box1373_1_gram18_run24 := by decide +kernel

private theorem box1373_1_gram18_run : box1373_1_gram14_right.bind (run row1373Orientation.signs 31 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a453604340515470643054108265a3544063405154706430712054104063605340512150) = box1373_1_gram18_run24 :=
  run_from_eq row1373Orientation.signs 8 23 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a453604340515470643054108265a3544063405154706430712054104063605340512150 box1373_1_gram18_run0_eq (run_from_eq row1373Orientation.signs 8 15 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a453604340515470643054108265a35440634051 box1373_1_gram18_run8_eq (run_from_eq row1373Orientation.signs 8 7 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a4536043 box1373_1_gram18_run16_eq (box1373_1_gram18_run24_eq)))

def box1373_1_gram18 : Tree 12 := .close 31 0xa062605265a1a251a051a150a1206120a285a174a074a054a063a453604340515470643054108265a3544063405154706430712054104063605340512150
private theorem box1373_1_gram18_checked : box1373_1_gram18.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box1373_1_gram18_run (by decide +kernel)

def box1373_1_gram14 : Tree 12 := .split 9 0x643064a7403176a8a4873184847387536053 0 5 (85872992000666) box1373_1_gram15 box1373_1_gram18
private theorem box1373_1_gram14_checked : box1373_1_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box1373_1_gram14_run box1373_1_gram14_left_eq box1373_1_gram14_right_eq box1373_1_gram15_checked box1373_1_gram18_checked

private def box1373_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram13_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_1_gram19_run0 : Option (Grid 12) := box1373_1_gram19_run0Rows.map Grid.ofRows
private theorem box1373_1_gram19_run0_eq : (box1373_1_gram13_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_1_gram19_run0 := by decide +kernel

private theorem box1373_1_gram19_run : box1373_1_gram13_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_1_gram19_run0 :=
  box1373_1_gram19_run0_eq

def box1373_1_gram19 : Tree 12 := .close 2 0x80748753
private theorem box1373_1_gram19_checked : box1373_1_gram19.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box1373_1_gram19_run (by decide +kernel)

def box1373_1_gram13 : Tree 12 := .split 0 0x0 3 5 (-69870525767620) box1373_1_gram14 box1373_1_gram19
private theorem box1373_1_gram13_checked : box1373_1_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box1373_1_gram13_run box1373_1_gram13_left_eq box1373_1_gram13_right_eq box1373_1_gram14_checked box1373_1_gram19_checked

def box1373_1_gram9 : Tree 12 := .split 4 0xa385538454738753 0 5 (62142239410324) box1373_1_gram10 box1373_1_gram13
private theorem box1373_1_gram9_checked : box1373_1_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_1_gram9_run box1373_1_gram9_left_eq box1373_1_gram9_right_eq box1373_1_gram10_checked box1373_1_gram13_checked

def box1373_1_gram1 : Tree 12 := .split 0 0x0 3 5 (-112343550473023) box1373_1_gram2 box1373_1_gram9
private theorem box1373_1_gram1_checked : box1373_1_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_1_gram1_run box1373_1_gram1_left_eq box1373_1_gram1_right_eq box1373_1_gram2_checked box1373_1_gram9_checked

private def box1373_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram0_right.bind (run row1373Orientation.signs 8 0x64a776436430608380a5a495a075a8655384605240515470))).map Grid.toRows)
private def box1373_1_gram20_run0 : Option (Grid 12) := box1373_1_gram20_run0Rows.map Grid.ofRows
private theorem box1373_1_gram20_run0_eq : (box1373_1_gram0_right.bind (run row1373Orientation.signs 8 0x64a776436430608380a5a495a075a8655384605240515470)) = box1373_1_gram20_run0 := by decide +kernel

private def box1373_1_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram20_run0.bind (run row1373Orientation.signs 4 0x64a7764364306083))).map Grid.toRows)
private def box1373_1_gram20_run8 : Option (Grid 12) := box1373_1_gram20_run8Rows.map Grid.ofRows
private theorem box1373_1_gram20_run8_eq : (box1373_1_gram20_run0.bind (run row1373Orientation.signs 4 0x64a7764364306083)) = box1373_1_gram20_run8 := by decide +kernel

private theorem box1373_1_gram20_run : box1373_1_gram0_right.bind (run row1373Orientation.signs 12 0x64a776436430608380a5a495a075a8655384605240515470) = box1373_1_gram20_run8 :=
  run_from_eq row1373Orientation.signs 8 4 0x64a776436430608380a5a495a075a8655384605240515470 box1373_1_gram20_run0_eq (box1373_1_gram20_run8_eq)

private def box1373_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram20_run8 0 0 3 5 (-97232277568094) false).map Grid.toRows)
private def box1373_1_gram20_left : Option (Grid 12) := box1373_1_gram20_leftRows.map Grid.ofRows
private theorem box1373_1_gram20_left_eq : splitChild? row1373Orientation.signs box1373_1_gram20_run8 0 0 3 5 (-97232277568094) false = box1373_1_gram20_left := by decide +kernel

private def box1373_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_1_gram20_run8 0 0 3 5 (-97232277568094) true).map Grid.toRows)
private def box1373_1_gram20_right : Option (Grid 12) := box1373_1_gram20_rightRows.map Grid.ofRows
private theorem box1373_1_gram20_right_eq : splitChild? row1373Orientation.signs box1373_1_gram20_run8 0 0 3 5 (-97232277568094) true = box1373_1_gram20_right := by decide +kernel

private def box1373_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram20_left.bind (run row1373Orientation.signs 1 0x6053))).map Grid.toRows)
private def box1373_1_gram21_run0 : Option (Grid 12) := box1373_1_gram21_run0Rows.map Grid.ofRows
private theorem box1373_1_gram21_run0_eq : (box1373_1_gram20_left.bind (run row1373Orientation.signs 1 0x6053)) = box1373_1_gram21_run0 := by decide +kernel

private theorem box1373_1_gram21_run : box1373_1_gram20_left.bind (run row1373Orientation.signs 1 0x6053) = box1373_1_gram21_run0 :=
  box1373_1_gram21_run0_eq

def box1373_1_gram21 : Tree 12 := .close 1 0x6053
private theorem box1373_1_gram21_checked : box1373_1_gram21.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box1373_1_gram21_run (by decide +kernel)

private def box1373_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram20_right.bind (run row1373Orientation.signs 8 0x406360434051648064a864a7a487a87584756084847354738753))).map Grid.toRows)
private def box1373_1_gram22_run0 : Option (Grid 12) := box1373_1_gram22_run0Rows.map Grid.ofRows
private theorem box1373_1_gram22_run0_eq : (box1373_1_gram20_right.bind (run row1373Orientation.signs 8 0x406360434051648064a864a7a487a87584756084847354738753)) = box1373_1_gram22_run0 := by decide +kernel

private def box1373_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_1_gram22_run0.bind (run row1373Orientation.signs 5 0x406360434051648064a8))).map Grid.toRows)
private def box1373_1_gram22_run8 : Option (Grid 12) := box1373_1_gram22_run8Rows.map Grid.ofRows
private theorem box1373_1_gram22_run8_eq : (box1373_1_gram22_run0.bind (run row1373Orientation.signs 5 0x406360434051648064a8)) = box1373_1_gram22_run8 := by decide +kernel

private theorem box1373_1_gram22_run : box1373_1_gram20_right.bind (run row1373Orientation.signs 13 0x406360434051648064a864a7a487a87584756084847354738753) = box1373_1_gram22_run8 :=
  run_from_eq row1373Orientation.signs 8 5 0x406360434051648064a864a7a487a87584756084847354738753 box1373_1_gram22_run0_eq (box1373_1_gram22_run8_eq)

def box1373_1_gram22 : Tree 12 := .close 13 0x406360434051648064a864a7a487a87584756084847354738753
private theorem box1373_1_gram22_checked : box1373_1_gram22.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box1373_1_gram22_run (by decide +kernel)

def box1373_1_gram20 : Tree 12 := .split 12 0x64a776436430608380a5a495a075a8655384605240515470 3 5 (-97232277568094) box1373_1_gram21 box1373_1_gram22
private theorem box1373_1_gram20_checked : box1373_1_gram20.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box1373_1_gram20_run box1373_1_gram20_left_eq box1373_1_gram20_right_eq box1373_1_gram21_checked box1373_1_gram22_checked

def box1373_1_gram0 : Tree 12 := .split 2 0x95866582 0 5 (109603744591009) box1373_1_gram1 box1373_1_gram20
private theorem box1373_1_gram0_checked : box1373_1_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_1_start = true :=
  Tree.checkToFrom_split_eq box1373_1_gram0_run box1373_1_gram0_left_eq box1373_1_gram0_right_eq box1373_1_gram1_checked box1373_1_gram20_checked

def box1373_1 : CoherenceTree 12 := .box box1373_1_gram0

theorem box1373_1_checked : box1373_1.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box1373_1_gram0)
    box1373_1_start_eq box1373_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
