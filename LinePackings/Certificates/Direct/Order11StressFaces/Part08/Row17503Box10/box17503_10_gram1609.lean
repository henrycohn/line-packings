module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram1609_run : box17503_10_gram1579_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1579_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1579_right

private def box17503_10_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1579_right 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1609_left : Option (Grid 11) := box17503_10_gram1609_leftRows.map Grid.ofRows
private theorem box17503_10_gram1609_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1579_right 0 0 1 8 (126034387028458) false = box17503_10_gram1609_left := by decide +kernel

private def box17503_10_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1579_right 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1609_right : Option (Grid 11) := box17503_10_gram1609_rightRows.map Grid.ofRows
private theorem box17503_10_gram1609_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1579_right 0 0 1 8 (126034387028458) true = box17503_10_gram1609_right := by decide +kernel

private def box17503_10_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1609_left.bind (run row17503Orientation.signs 8 0x918484a051a4408184a0a08140818031))).map Grid.toRows)
private def box17503_10_gram1610_run0 : Option (Grid 11) := box17503_10_gram1610_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1610_run0_eq : (box17503_10_gram1609_left.bind (run row17503Orientation.signs 8 0x918484a051a4408184a0a08140818031)) = box17503_10_gram1610_run0 := by decide +kernel

private theorem box17503_10_gram1610_run : box17503_10_gram1609_left.bind (run row17503Orientation.signs 8 0x918484a051a4408184a0a08140818031) = box17503_10_gram1610_run0 :=
  box17503_10_gram1610_run0_eq

private def box17503_10_gram1610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1610_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1610_left : Option (Grid 11) := box17503_10_gram1610_leftRows.map Grid.ofRows
private theorem box17503_10_gram1610_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1610_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1610_left := by decide +kernel

private def box17503_10_gram1610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1610_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1610_right : Option (Grid 11) := box17503_10_gram1610_rightRows.map Grid.ofRows
private theorem box17503_10_gram1610_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1610_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1610_right := by decide +kernel

private def box17503_10_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1610_left.bind (run row17503Orientation.signs 8 0x40988094905292a121a0a285958292a182a021a0a28582a0a9809580a285908182a091849084a251904184a051a850a840a1a081))).map Grid.toRows)
private def box17503_10_gram1611_run0 : Option (Grid 11) := box17503_10_gram1611_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1611_run0_eq : (box17503_10_gram1610_left.bind (run row17503Orientation.signs 8 0x40988094905292a121a0a285958292a182a021a0a28582a0a9809580a285908182a091849084a251904184a051a850a840a1a081)) = box17503_10_gram1611_run0 := by decide +kernel

private def box17503_10_gram1611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1611_run0.bind (run row17503Orientation.signs 8 0x40988094905292a121a0a285958292a182a021a0a28582a0a9809580a285908182a09184))).map Grid.toRows)
private def box17503_10_gram1611_run8 : Option (Grid 11) := box17503_10_gram1611_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1611_run8_eq : (box17503_10_gram1611_run0.bind (run row17503Orientation.signs 8 0x40988094905292a121a0a285958292a182a021a0a28582a0a9809580a285908182a09184)) = box17503_10_gram1611_run8 := by decide +kernel

private def box17503_10_gram1611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1611_run8.bind (run row17503Orientation.signs 8 0x40988094905292a121a0a285958292a182a021a0))).map Grid.toRows)
private def box17503_10_gram1611_run16 : Option (Grid 11) := box17503_10_gram1611_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1611_run16_eq : (box17503_10_gram1611_run8.bind (run row17503Orientation.signs 8 0x40988094905292a121a0a285958292a182a021a0)) = box17503_10_gram1611_run16 := by decide +kernel

private def box17503_10_gram1611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1611_run16.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_10_gram1611_run24 : Option (Grid 11) := box17503_10_gram1611_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1611_run24_eq : (box17503_10_gram1611_run16.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_10_gram1611_run24 := by decide +kernel

private theorem box17503_10_gram1611_run : box17503_10_gram1610_left.bind (run row17503Orientation.signs 26 0x40988094905292a121a0a285958292a182a021a0a28582a0a9809580a285908182a091849084a251904184a051a850a840a1a081) = box17503_10_gram1611_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x40988094905292a121a0a285958292a182a021a0a28582a0a9809580a285908182a091849084a251904184a051a850a840a1a081 box17503_10_gram1611_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x40988094905292a121a0a285958292a182a021a0a28582a0a9809580a285908182a09184 box17503_10_gram1611_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x40988094905292a121a0a285958292a182a021a0 box17503_10_gram1611_run16_eq (box17503_10_gram1611_run24_eq)))

def box17503_10_gram1611 : Tree 11 := .close 26 0x40988094905292a121a0a285958292a182a021a0a28582a0a9809580a285908182a091849084a251904184a051a850a840a1a081
private theorem box17503_10_gram1611_checked : box17503_10_gram1611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1610_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1611_run (by decide +kernel)

private def box17503_10_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1610_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a090844381a251904184a0431051a851a454a140a1a041))).map Grid.toRows)
private def box17503_10_gram1612_run0 : Option (Grid 11) := box17503_10_gram1612_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1612_run0_eq : (box17503_10_gram1610_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a090844381a251904184a0431051a851a454a140a1a041)) = box17503_10_gram1612_run0 := by decide +kernel

private def box17503_10_gram1612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1612_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a090844381a251))).map Grid.toRows)
private def box17503_10_gram1612_run8 : Option (Grid 11) := box17503_10_gram1612_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1612_run8_eq : (box17503_10_gram1612_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a090844381a251)) = box17503_10_gram1612_run8 := by decide +kernel

private theorem box17503_10_gram1612_run : box17503_10_gram1610_right.bind (run row17503Orientation.signs 16 0x82a0a28582a0a28582a090844381a251904184a0431051a851a454a140a1a041) = box17503_10_gram1612_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a0a28582a0a28582a090844381a251904184a0431051a851a454a140a1a041 box17503_10_gram1612_run0_eq (box17503_10_gram1612_run8_eq)

private def box17503_10_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1612_run8 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1612_left : Option (Grid 11) := box17503_10_gram1612_leftRows.map Grid.ofRows
private theorem box17503_10_gram1612_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1612_run8 0 0 8 10 (-61167687849078) false = box17503_10_gram1612_left := by decide +kernel

private def box17503_10_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1612_run8 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1612_right : Option (Grid 11) := box17503_10_gram1612_rightRows.map Grid.ofRows
private theorem box17503_10_gram1612_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1612_run8 0 0 8 10 (-61167687849078) true = box17503_10_gram1612_right := by decide +kernel

private def box17503_10_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1612_left.bind (run row17503Orientation.signs 8 0x905292a1a9819081958095a891a490a4a980a92090529285954354a19381908121a053a851a850a8a2859184a38184a0))).map Grid.toRows)
private def box17503_10_gram1613_run0 : Option (Grid 11) := box17503_10_gram1613_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1613_run0_eq : (box17503_10_gram1612_left.bind (run row17503Orientation.signs 8 0x905292a1a9819081958095a891a490a4a980a92090529285954354a19381908121a053a851a850a8a2859184a38184a0)) = box17503_10_gram1613_run0 := by decide +kernel

private def box17503_10_gram1613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1613_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081958095a891a490a4a980a92090529285954354a193819081))).map Grid.toRows)
private def box17503_10_gram1613_run8 : Option (Grid 11) := box17503_10_gram1613_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1613_run8_eq : (box17503_10_gram1613_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081958095a891a490a4a980a92090529285954354a193819081)) = box17503_10_gram1613_run8 := by decide +kernel

private def box17503_10_gram1613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1613_run8.bind (run row17503Orientation.signs 8 0x905292a1a9819081958095a891a490a4))).map Grid.toRows)
private def box17503_10_gram1613_run16 : Option (Grid 11) := box17503_10_gram1613_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1613_run16_eq : (box17503_10_gram1613_run8.bind (run row17503Orientation.signs 8 0x905292a1a9819081958095a891a490a4)) = box17503_10_gram1613_run16 := by decide +kernel

private theorem box17503_10_gram1613_run : box17503_10_gram1612_left.bind (run row17503Orientation.signs 24 0x905292a1a9819081958095a891a490a4a980a92090529285954354a19381908121a053a851a850a8a2859184a38184a0) = box17503_10_gram1613_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292a1a9819081958095a891a490a4a980a92090529285954354a19381908121a053a851a850a8a2859184a38184a0 box17503_10_gram1613_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a1a9819081958095a891a490a4a980a92090529285954354a193819081 box17503_10_gram1613_run8_eq (box17503_10_gram1613_run16_eq))

def box17503_10_gram1613 : Tree 11 := .close 24 0x905292a1a9819081958095a891a490a4a980a92090529285954354a19381908121a053a851a850a8a2859184a38184a0
private theorem box17503_10_gram1613_checked : box17503_10_gram1613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1612_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1613_run (by decide +kernel)

private def box17503_10_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1612_right.bind (run row17503Orientation.signs 8 0x80949052504242a042989285954354a19381438184a082a0431053a851a850a8918440a1a381a081))).map Grid.toRows)
private def box17503_10_gram1614_run0 : Option (Grid 11) := box17503_10_gram1614_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1614_run0_eq : (box17503_10_gram1612_right.bind (run row17503Orientation.signs 8 0x80949052504242a042989285954354a19381438184a082a0431053a851a850a8918440a1a381a081)) = box17503_10_gram1614_run0 := by decide +kernel

private def box17503_10_gram1614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1614_run0.bind (run row17503Orientation.signs 8 0x80949052504242a042989285954354a19381438184a082a0))).map Grid.toRows)
private def box17503_10_gram1614_run8 : Option (Grid 11) := box17503_10_gram1614_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1614_run8_eq : (box17503_10_gram1614_run0.bind (run row17503Orientation.signs 8 0x80949052504242a042989285954354a19381438184a082a0)) = box17503_10_gram1614_run8 := by decide +kernel

private def box17503_10_gram1614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1614_run8.bind (run row17503Orientation.signs 4 0x80949052504242a0))).map Grid.toRows)
private def box17503_10_gram1614_run16 : Option (Grid 11) := box17503_10_gram1614_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1614_run16_eq : (box17503_10_gram1614_run8.bind (run row17503Orientation.signs 4 0x80949052504242a0)) = box17503_10_gram1614_run16 := by decide +kernel

private theorem box17503_10_gram1614_run : box17503_10_gram1612_right.bind (run row17503Orientation.signs 20 0x80949052504242a042989285954354a19381438184a082a0431053a851a850a8918440a1a381a081) = box17503_10_gram1614_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80949052504242a042989285954354a19381438184a082a0431053a851a850a8918440a1a381a081 box17503_10_gram1614_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80949052504242a042989285954354a19381438184a082a0 box17503_10_gram1614_run8_eq (box17503_10_gram1614_run16_eq))

def box17503_10_gram1614 : Tree 11 := .close 20 0x80949052504242a042989285954354a19381438184a082a0431053a851a850a8918440a1a381a081
private theorem box17503_10_gram1614_checked : box17503_10_gram1614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1612_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1614_run (by decide +kernel)

def box17503_10_gram1612 : Tree 11 := .split 16 0x82a0a28582a0a28582a090844381a251904184a0431051a851a454a140a1a041 8 10 (-61167687849078) box17503_10_gram1613 box17503_10_gram1614
private theorem box17503_10_gram1612_checked : box17503_10_gram1612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1610_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1612_run box17503_10_gram1612_left_eq box17503_10_gram1612_right_eq box17503_10_gram1613_checked box17503_10_gram1614_checked

def box17503_10_gram1610 : Tree 11 := .split 8 0x918484a051a4408184a0a08140818031 1 10 (161370278254329) box17503_10_gram1611 box17503_10_gram1612
private theorem box17503_10_gram1610_checked : box17503_10_gram1610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1609_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1610_run box17503_10_gram1610_left_eq box17503_10_gram1610_right_eq box17503_10_gram1611_checked box17503_10_gram1612_checked

private def box17503_10_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1609_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1615_run0 : Option (Grid 11) := box17503_10_gram1615_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1615_run0_eq : (box17503_10_gram1609_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1615_run0 := by decide +kernel

private theorem box17503_10_gram1615_run : box17503_10_gram1609_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1615_run0 :=
  box17503_10_gram1615_run0_eq

private def box17503_10_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1615_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1615_left : Option (Grid 11) := box17503_10_gram1615_leftRows.map Grid.ofRows
private theorem box17503_10_gram1615_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1615_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1615_left := by decide +kernel

private def box17503_10_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1615_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1615_right : Option (Grid 11) := box17503_10_gram1615_rightRows.map Grid.ofRows
private theorem box17503_10_gram1615_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1615_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1615_right := by decide +kernel

private def box17503_10_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1615_left.bind (run row17503Orientation.signs 3 0x91a451a4a081))).map Grid.toRows)
private def box17503_10_gram1616_run0 : Option (Grid 11) := box17503_10_gram1616_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1616_run0_eq : (box17503_10_gram1615_left.bind (run row17503Orientation.signs 3 0x91a451a4a081)) = box17503_10_gram1616_run0 := by decide +kernel

private theorem box17503_10_gram1616_run : box17503_10_gram1615_left.bind (run row17503Orientation.signs 3 0x91a451a4a081) = box17503_10_gram1616_run0 :=
  box17503_10_gram1616_run0_eq

private def box17503_10_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1616_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1616_left : Option (Grid 11) := box17503_10_gram1616_leftRows.map Grid.ofRows
private theorem box17503_10_gram1616_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1616_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1616_left := by decide +kernel

private def box17503_10_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1616_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1616_right : Option (Grid 11) := box17503_10_gram1616_rightRows.map Grid.ofRows
private theorem box17503_10_gram1616_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1616_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1616_right := by decide +kernel

private def box17503_10_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1616_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_10_gram1617_run0 : Option (Grid 11) := box17503_10_gram1617_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1617_run0_eq : (box17503_10_gram1616_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8)) = box17503_10_gram1617_run0 := by decide +kernel

private theorem box17503_10_gram1617_run : box17503_10_gram1616_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8) = box17503_10_gram1617_run0 :=
  box17503_10_gram1617_run0_eq

private def box17503_10_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1617_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1617_left : Option (Grid 11) := box17503_10_gram1617_leftRows.map Grid.ofRows
private theorem box17503_10_gram1617_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1617_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1617_left := by decide +kernel

private def box17503_10_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1617_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1617_right : Option (Grid 11) := box17503_10_gram1617_rightRows.map Grid.ofRows
private theorem box17503_10_gram1617_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1617_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1617_right := by decide +kernel

private def box17503_10_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1617_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1618_run0 : Option (Grid 11) := box17503_10_gram1618_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1618_run0_eq : (box17503_10_gram1617_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031)) = box17503_10_gram1618_run0 := by decide +kernel

private def box17503_10_gram1618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1618_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081))).map Grid.toRows)
private def box17503_10_gram1618_run8 : Option (Grid 11) := box17503_10_gram1618_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1618_run8_eq : (box17503_10_gram1618_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081)) = box17503_10_gram1618_run8 := by decide +kernel

private theorem box17503_10_gram1618_run : box17503_10_gram1617_left.bind (run row17503Orientation.signs 16 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031) = box17503_10_gram1618_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031 box17503_10_gram1618_run0_eq (box17503_10_gram1618_run8_eq)

def box17503_10_gram1618 : Tree 11 := .close 16 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031
private theorem box17503_10_gram1618_checked : box17503_10_gram1618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1617_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1618_run (by decide +kernel)

private def box17503_10_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1617_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1619_run0 : Option (Grid 11) := box17503_10_gram1619_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1619_run0_eq : (box17503_10_gram1617_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031)) = box17503_10_gram1619_run0 := by decide +kernel

private def box17503_10_gram1619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1619_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_10_gram1619_run8 : Option (Grid 11) := box17503_10_gram1619_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1619_run8_eq : (box17503_10_gram1619_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a8)) = box17503_10_gram1619_run8 := by decide +kernel

private def box17503_10_gram1619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1619_run8.bind (run row17503Orientation.signs 6 0x809490a29052a2859285a943))).map Grid.toRows)
private def box17503_10_gram1619_run16 : Option (Grid 11) := box17503_10_gram1619_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1619_run16_eq : (box17503_10_gram1619_run8.bind (run row17503Orientation.signs 6 0x809490a29052a2859285a943)) = box17503_10_gram1619_run16 := by decide +kernel

private theorem box17503_10_gram1619_run : box17503_10_gram1617_right.bind (run row17503Orientation.signs 22 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031) = box17503_10_gram1619_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031 box17503_10_gram1619_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a2859285a943954354a1a98193814381408182a053a8 box17503_10_gram1619_run8_eq (box17503_10_gram1619_run16_eq))

def box17503_10_gram1619 : Tree 11 := .close 22 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1619_checked : box17503_10_gram1619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1617_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1619_run (by decide +kernel)

def box17503_10_gram1617 : Tree 11 := .split 6 0xa28582a0a28582a0a25151a8 1 8 (138186364133098) box17503_10_gram1618 box17503_10_gram1619
private theorem box17503_10_gram1617_checked : box17503_10_gram1617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1616_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1617_run box17503_10_gram1617_left_eq box17503_10_gram1617_right_eq box17503_10_gram1618_checked box17503_10_gram1619_checked

private def box17503_10_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1616_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a840a1a081))).map Grid.toRows)
private def box17503_10_gram1620_run0 : Option (Grid 11) := box17503_10_gram1620_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1620_run0_eq : (box17503_10_gram1616_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a840a1a081)) = box17503_10_gram1620_run0 := by decide +kernel

private def box17503_10_gram1620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1620_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram1620_run8 : Option (Grid 11) := box17503_10_gram1620_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1620_run8_eq : (box17503_10_gram1620_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram1620_run8 := by decide +kernel

private theorem box17503_10_gram1620_run : box17503_10_gram1616_right.bind (run row17503Orientation.signs 9 0xa28582a0a28582a0a251904151a840a1a081) = box17503_10_gram1620_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a251904151a840a1a081 box17503_10_gram1620_run0_eq (box17503_10_gram1620_run8_eq)

private def box17503_10_gram1620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1620_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1620_left : Option (Grid 11) := box17503_10_gram1620_leftRows.map Grid.ofRows
private theorem box17503_10_gram1620_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1620_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1620_left := by decide +kernel

private def box17503_10_gram1620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1620_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1620_right : Option (Grid 11) := box17503_10_gram1620_rightRows.map Grid.ofRows
private theorem box17503_10_gram1620_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1620_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1620_right := by decide +kernel

private def box17503_10_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1620_left.bind (run row17503Orientation.signs 8 0x905292859543958254a192a1a98193814381908182a021a053a851a850a89184908484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1621_run0 : Option (Grid 11) := box17503_10_gram1621_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1621_run0_eq : (box17503_10_gram1620_left.bind (run row17503Orientation.signs 8 0x905292859543958254a192a1a98193814381908182a021a053a851a850a89184908484a1a381a0818031)) = box17503_10_gram1621_run0 := by decide +kernel

private def box17503_10_gram1621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1621_run0.bind (run row17503Orientation.signs 8 0x905292859543958254a192a1a98193814381908182a021a053a8))).map Grid.toRows)
private def box17503_10_gram1621_run8 : Option (Grid 11) := box17503_10_gram1621_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1621_run8_eq : (box17503_10_gram1621_run0.bind (run row17503Orientation.signs 8 0x905292859543958254a192a1a98193814381908182a021a053a8)) = box17503_10_gram1621_run8 := by decide +kernel

private def box17503_10_gram1621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1621_run8.bind (run row17503Orientation.signs 5 0x905292859543958254a1))).map Grid.toRows)
private def box17503_10_gram1621_run16 : Option (Grid 11) := box17503_10_gram1621_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1621_run16_eq : (box17503_10_gram1621_run8.bind (run row17503Orientation.signs 5 0x905292859543958254a1)) = box17503_10_gram1621_run16 := by decide +kernel

private theorem box17503_10_gram1621_run : box17503_10_gram1620_left.bind (run row17503Orientation.signs 21 0x905292859543958254a192a1a98193814381908182a021a053a851a850a89184908484a1a381a0818031) = box17503_10_gram1621_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292859543958254a192a1a98193814381908182a021a053a851a850a89184908484a1a381a0818031 box17503_10_gram1621_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292859543958254a192a1a98193814381908182a021a053a8 box17503_10_gram1621_run8_eq (box17503_10_gram1621_run16_eq))

def box17503_10_gram1621 : Tree 11 := .close 21 0x905292859543958254a192a1a98193814381908182a021a053a851a850a89184908484a1a381a0818031
private theorem box17503_10_gram1621_checked : box17503_10_gram1621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1620_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1621_run (by decide +kernel)

private def box17503_10_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1620_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a3818031))).map Grid.toRows)
private def box17503_10_gram1622_run0 : Option (Grid 11) := box17503_10_gram1622_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1622_run0_eq : (box17503_10_gram1620_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a3818031)) = box17503_10_gram1622_run0 := by decide +kernel

private def box17503_10_gram1622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1622_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081))).map Grid.toRows)
private def box17503_10_gram1622_run8 : Option (Grid 11) := box17503_10_gram1622_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1622_run8_eq : (box17503_10_gram1622_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081)) = box17503_10_gram1622_run8 := by decide +kernel

private theorem box17503_10_gram1622_run : box17503_10_gram1620_right.bind (run row17503Orientation.signs 16 0x809490529285954354a193814381408182a053a851a850a8918484a1a3818031) = box17503_10_gram1622_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a3818031 box17503_10_gram1622_run0_eq (box17503_10_gram1622_run8_eq)

def box17503_10_gram1622 : Tree 11 := .close 16 0x809490529285954354a193814381408182a053a851a850a8918484a1a3818031
private theorem box17503_10_gram1622_checked : box17503_10_gram1622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1620_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1622_run (by decide +kernel)

def box17503_10_gram1620 : Tree 11 := .split 9 0xa28582a0a28582a0a251904151a840a1a081 1 8 (138186364133098) box17503_10_gram1621 box17503_10_gram1622
private theorem box17503_10_gram1620_checked : box17503_10_gram1620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1616_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1620_run box17503_10_gram1620_left_eq box17503_10_gram1620_right_eq box17503_10_gram1621_checked box17503_10_gram1622_checked

def box17503_10_gram1616 : Tree 11 := .split 3 0x91a451a4a081 8 10 (-61167687849078) box17503_10_gram1617 box17503_10_gram1620
private theorem box17503_10_gram1616_checked : box17503_10_gram1616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1615_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1616_run box17503_10_gram1616_left_eq box17503_10_gram1616_right_eq box17503_10_gram1617_checked box17503_10_gram1620_checked

private def box17503_10_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1615_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_10_gram1623_run0 : Option (Grid 11) := box17503_10_gram1623_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1623_run0_eq : (box17503_10_gram1615_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_10_gram1623_run0 := by decide +kernel

private theorem box17503_10_gram1623_run : box17503_10_gram1615_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_10_gram1623_run0 :=
  box17503_10_gram1623_run0_eq

private def box17503_10_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1623_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1623_left : Option (Grid 11) := box17503_10_gram1623_leftRows.map Grid.ofRows
private theorem box17503_10_gram1623_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1623_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1623_left := by decide +kernel

private def box17503_10_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1623_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1623_right : Option (Grid 11) := box17503_10_gram1623_rightRows.map Grid.ofRows
private theorem box17503_10_gram1623_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1623_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1623_right := by decide +kernel

private def box17503_10_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1623_left.bind (run row17503Orientation.signs 8 0x91a4a981903191a4a981938191a4a981a25191a851a891a484a1))).map Grid.toRows)
private def box17503_10_gram1624_run0 : Option (Grid 11) := box17503_10_gram1624_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1624_run0_eq : (box17503_10_gram1623_left.bind (run row17503Orientation.signs 8 0x91a4a981903191a4a981938191a4a981a25191a851a891a484a1)) = box17503_10_gram1624_run0 := by decide +kernel

private def box17503_10_gram1624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1624_run0.bind (run row17503Orientation.signs 5 0x91a4a981903191a4a981))).map Grid.toRows)
private def box17503_10_gram1624_run8 : Option (Grid 11) := box17503_10_gram1624_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1624_run8_eq : (box17503_10_gram1624_run0.bind (run row17503Orientation.signs 5 0x91a4a981903191a4a981)) = box17503_10_gram1624_run8 := by decide +kernel

private theorem box17503_10_gram1624_run : box17503_10_gram1623_left.bind (run row17503Orientation.signs 13 0x91a4a981903191a4a981938191a4a981a25191a851a891a484a1) = box17503_10_gram1624_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a4a981903191a4a981938191a4a981a25191a851a891a484a1 box17503_10_gram1624_run0_eq (box17503_10_gram1624_run8_eq)

private def box17503_10_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1624_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1624_left : Option (Grid 11) := box17503_10_gram1624_leftRows.map Grid.ofRows
private theorem box17503_10_gram1624_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1624_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1624_left := by decide +kernel

private def box17503_10_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1624_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1624_right : Option (Grid 11) := box17503_10_gram1624_rightRows.map Grid.ofRows
private theorem box17503_10_gram1624_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1624_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1624_right := by decide +kernel

private def box17503_10_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1624_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a182a093a853a851a850a8a943a38193814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1625_run0 : Option (Grid 11) := box17503_10_gram1625_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1625_run0_eq : (box17503_10_gram1624_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a182a093a853a851a850a8a943a38193814381a08140818031)) = box17503_10_gram1625_run0 := by decide +kernel

private def box17503_10_gram1625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1625_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a182a093a853a851a8))).map Grid.toRows)
private def box17503_10_gram1625_run8 : Option (Grid 11) := box17503_10_gram1625_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1625_run8_eq : (box17503_10_gram1625_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a182a093a853a851a8)) = box17503_10_gram1625_run8 := by decide +kernel

private def box17503_10_gram1625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1625_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8))).map Grid.toRows)
private def box17503_10_gram1625_run16 : Option (Grid 11) := box17503_10_gram1625_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1625_run16_eq : (box17503_10_gram1625_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8)) = box17503_10_gram1625_run16 := by decide +kernel

private theorem box17503_10_gram1625_run : box17503_10_gram1624_left.bind (run row17503Orientation.signs 23 0x809490a29052a285928582a095a8a285a943954354a182a093a853a851a850a8a943a38193814381a08140818031) = box17503_10_gram1625_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a285928582a095a8a285a943954354a182a093a853a851a850a8a943a38193814381a08140818031 box17503_10_gram1625_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a285928582a095a8a285a943954354a182a093a853a851a8 box17503_10_gram1625_run8_eq (box17503_10_gram1625_run16_eq))

def box17503_10_gram1625 : Tree 11 := .close 23 0x809490a29052a285928582a095a8a285a943954354a182a093a853a851a850a8a943a38193814381a08140818031
private theorem box17503_10_gram1625_checked : box17503_10_gram1625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1624_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1625_run (by decide +kernel)

private def box17503_10_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1624_right.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381408182a0215093a853a891a851a890a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1626_run0 : Option (Grid 11) := box17503_10_gram1626_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1626_run0_eq : (box17503_10_gram1624_right.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381408182a0215093a853a891a851a890a850a8a94384a1a38193814381a0818031)) = box17503_10_gram1626_run0 := by decide +kernel

private def box17503_10_gram1626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1626_run0.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381408182a0215093a853a891a851a890a8))).map Grid.toRows)
private def box17503_10_gram1626_run8 : Option (Grid 11) := box17503_10_gram1626_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1626_run8_eq : (box17503_10_gram1626_run0.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381408182a0215093a853a891a851a890a8)) = box17503_10_gram1626_run8 := by decide +kernel

private def box17503_10_gram1626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1626_run8.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381))).map Grid.toRows)
private def box17503_10_gram1626_run16 : Option (Grid 11) := box17503_10_gram1626_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1626_run16_eq : (box17503_10_gram1626_run8.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381)) = box17503_10_gram1626_run16 := by decide +kernel

private def box17503_10_gram1626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1626_run16.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a03210))).map Grid.toRows)
private def box17503_10_gram1626_run24 : Option (Grid 11) := box17503_10_gram1626_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1626_run24_eq : (box17503_10_gram1626_run16.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a03210)) = box17503_10_gram1626_run24 := by decide +kernel

private def box17503_10_gram1626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1626_run24.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8))).map Grid.toRows)
private def box17503_10_gram1626_run32 : Option (Grid 11) := box17503_10_gram1626_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1626_run32_eq : (box17503_10_gram1626_run24.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8)) = box17503_10_gram1626_run32 := by decide +kernel

private def box17503_10_gram1626_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1626_run32.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a19081))).map Grid.toRows)
private def box17503_10_gram1626_run40 : Option (Grid 11) := box17503_10_gram1626_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1626_run40_eq : (box17503_10_gram1626_run32.bind (run row17503Orientation.signs 8 0x5420421021984098829591a45092905292a19081)) = box17503_10_gram1626_run40 := by decide +kernel

private def box17503_10_gram1626_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1626_run40.bind (run row17503Orientation.signs 2 0x54204210))).map Grid.toRows)
private def box17503_10_gram1626_run48 : Option (Grid 11) := box17503_10_gram1626_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1626_run48_eq : (box17503_10_gram1626_run40.bind (run row17503Orientation.signs 2 0x54204210)) = box17503_10_gram1626_run48 := by decide +kernel

private theorem box17503_10_gram1626_run : box17503_10_gram1624_right.bind (run row17503Orientation.signs 50 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381408182a0215093a853a891a851a890a850a8a94384a1a38193814381a0818031) = box17503_10_gram1626_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381408182a0215093a853a891a851a890a850a8a94384a1a38193814381a0818031 box17503_10_gram1626_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381408182a0215093a853a891a851a890a8 box17503_10_gram1626_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381 box17503_10_gram1626_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a03210 box17503_10_gram1626_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8 box17503_10_gram1626_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x5420421021984098829591a45092905292a19081 box17503_10_gram1626_run40_eq (box17503_10_gram1626_run48_eq))))))

def box17503_10_gram1626 : Tree 11 := .close 50 0x5420421021984098829591a45092905292a190814081a94184909180213032a995a893a8a28591a4a943905292a1908182a0321095a893a8a28591a4a943954354a14381408182a0215093a853a891a851a890a850a8a94384a1a38193814381a0818031
private theorem box17503_10_gram1626_checked : box17503_10_gram1626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1624_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1626_run (by decide +kernel)

def box17503_10_gram1624 : Tree 11 := .split 13 0x91a4a981903191a4a981938191a4a981a25191a851a891a484a1 1 8 (138186364133098) box17503_10_gram1625 box17503_10_gram1626
private theorem box17503_10_gram1624_checked : box17503_10_gram1624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1623_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1624_run box17503_10_gram1624_left_eq box17503_10_gram1624_right_eq box17503_10_gram1625_checked box17503_10_gram1626_checked

private def box17503_10_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1623_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_10_gram1627_run0 : Option (Grid 11) := box17503_10_gram1627_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1627_run0_eq : (box17503_10_gram1623_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081)) = box17503_10_gram1627_run0 := by decide +kernel

private theorem box17503_10_gram1627_run : box17503_10_gram1623_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081) = box17503_10_gram1627_run0 :=
  box17503_10_gram1627_run0_eq

private def box17503_10_gram1627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1627_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1627_left : Option (Grid 11) := box17503_10_gram1627_leftRows.map Grid.ofRows
private theorem box17503_10_gram1627_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1627_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1627_left := by decide +kernel

private def box17503_10_gram1627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1627_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1627_right : Option (Grid 11) := box17503_10_gram1627_rightRows.map Grid.ofRows
private theorem box17503_10_gram1627_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1627_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1627_right := by decide +kernel

private def box17503_10_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1627_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1628_run0 : Option (Grid 11) := box17503_10_gram1628_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1628_run0_eq : (box17503_10_gram1627_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_10_gram1628_run0 := by decide +kernel

private def box17503_10_gram1628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1628_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_10_gram1628_run8 : Option (Grid 11) := box17503_10_gram1628_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1628_run8_eq : (box17503_10_gram1628_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_10_gram1628_run8 := by decide +kernel

private def box17503_10_gram1628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1628_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1628_run16 : Option (Grid 11) := box17503_10_gram1628_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1628_run16_eq : (box17503_10_gram1628_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1628_run16 := by decide +kernel

private theorem box17503_10_gram1628_run : box17503_10_gram1627_left.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_10_gram1628_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_10_gram1628_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_10_gram1628_run8_eq (box17503_10_gram1628_run16_eq))

def box17503_10_gram1628 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1628_checked : box17503_10_gram1628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1627_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1628_run (by decide +kernel)

private def box17503_10_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1627_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1629_run0 : Option (Grid 11) := box17503_10_gram1629_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1629_run0_eq : (box17503_10_gram1627_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031)) = box17503_10_gram1629_run0 := by decide +kernel

private def box17503_10_gram1629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1629_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_10_gram1629_run8 : Option (Grid 11) := box17503_10_gram1629_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1629_run8_eq : (box17503_10_gram1629_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a0)) = box17503_10_gram1629_run8 := by decide +kernel

private def box17503_10_gram1629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1629_run8.bind (run row17503Orientation.signs 6 0x43104098905292a8a2859285))).map Grid.toRows)
private def box17503_10_gram1629_run16 : Option (Grid 11) := box17503_10_gram1629_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1629_run16_eq : (box17503_10_gram1629_run8.bind (run row17503Orientation.signs 6 0x43104098905292a8a2859285)) = box17503_10_gram1629_run16 := by decide +kernel

private theorem box17503_10_gram1629_run : box17503_10_gram1627_right.bind (run row17503Orientation.signs 22 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031) = box17503_10_gram1629_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031 box17503_10_gram1629_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098905292a8a2859285a943954354a1a98193814381408182a0 box17503_10_gram1629_run8_eq (box17503_10_gram1629_run16_eq))

def box17503_10_gram1629 : Tree 11 := .close 22 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a891a850a8918484a1a381a0818031
private theorem box17503_10_gram1629_checked : box17503_10_gram1629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1627_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1629_run (by decide +kernel)

def box17503_10_gram1627 : Tree 11 := .split 7 0xa28582a0a28582a0a25151a8a081 1 8 (138186364133098) box17503_10_gram1628 box17503_10_gram1629
private theorem box17503_10_gram1627_checked : box17503_10_gram1627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1623_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1627_run box17503_10_gram1627_left_eq box17503_10_gram1627_right_eq box17503_10_gram1628_checked box17503_10_gram1629_checked

def box17503_10_gram1623 : Tree 11 := .split 2 0x51a4a041 8 10 (-61167687849078) box17503_10_gram1624 box17503_10_gram1627
private theorem box17503_10_gram1623_checked : box17503_10_gram1623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1615_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1623_run box17503_10_gram1623_left_eq box17503_10_gram1623_right_eq box17503_10_gram1624_checked box17503_10_gram1627_checked

def box17503_10_gram1615 : Tree 11 := .split 1 0x8031 1 10 (161370278254329) box17503_10_gram1616 box17503_10_gram1623
private theorem box17503_10_gram1615_checked : box17503_10_gram1615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1609_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1615_run box17503_10_gram1615_left_eq box17503_10_gram1615_right_eq box17503_10_gram1616_checked box17503_10_gram1623_checked

def box17503_10_gram1609 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1610 box17503_10_gram1615
theorem box17503_10_gram1609_checked : box17503_10_gram1609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1579_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1609_run box17503_10_gram1609_left_eq box17503_10_gram1609_right_eq box17503_10_gram1610_checked box17503_10_gram1615_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
