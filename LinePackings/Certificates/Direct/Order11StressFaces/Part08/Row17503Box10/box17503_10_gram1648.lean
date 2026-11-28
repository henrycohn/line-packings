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
private theorem box17503_10_gram1648_run : box17503_10_gram1630_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1630_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1630_right

private def box17503_10_gram1648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1630_right 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1648_left : Option (Grid 11) := box17503_10_gram1648_leftRows.map Grid.ofRows
private theorem box17503_10_gram1648_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1630_right 0 0 1 8 (126034387028458) false = box17503_10_gram1648_left := by decide +kernel

private def box17503_10_gram1648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1630_right 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1648_right : Option (Grid 11) := box17503_10_gram1648_rightRows.map Grid.ofRows
private theorem box17503_10_gram1648_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1630_right 0 0 1 8 (126034387028458) true = box17503_10_gram1648_right := by decide +kernel

private def box17503_10_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1648_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1649_run0 : Option (Grid 11) := box17503_10_gram1649_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1649_run0_eq : (box17503_10_gram1648_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1649_run0 := by decide +kernel

private theorem box17503_10_gram1649_run : box17503_10_gram1648_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1649_run0 :=
  box17503_10_gram1649_run0_eq

private def box17503_10_gram1649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1649_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1649_left : Option (Grid 11) := box17503_10_gram1649_leftRows.map Grid.ofRows
private theorem box17503_10_gram1649_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1649_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1649_left := by decide +kernel

private def box17503_10_gram1649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1649_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1649_right : Option (Grid 11) := box17503_10_gram1649_rightRows.map Grid.ofRows
private theorem box17503_10_gram1649_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1649_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1649_right := by decide +kernel

private def box17503_10_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1649_left.bind (run row17503Orientation.signs 7 0x82a0a28551a454a182a051a4a081))).map Grid.toRows)
private def box17503_10_gram1650_run0 : Option (Grid 11) := box17503_10_gram1650_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1650_run0_eq : (box17503_10_gram1649_left.bind (run row17503Orientation.signs 7 0x82a0a28551a454a182a051a4a081)) = box17503_10_gram1650_run0 := by decide +kernel

private theorem box17503_10_gram1650_run : box17503_10_gram1649_left.bind (run row17503Orientation.signs 7 0x82a0a28551a454a182a051a4a081) = box17503_10_gram1650_run0 :=
  box17503_10_gram1650_run0_eq

private def box17503_10_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1650_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1650_left : Option (Grid 11) := box17503_10_gram1650_leftRows.map Grid.ofRows
private theorem box17503_10_gram1650_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1650_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1650_left := by decide +kernel

private def box17503_10_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1650_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1650_right : Option (Grid 11) := box17503_10_gram1650_rightRows.map Grid.ofRows
private theorem box17503_10_gram1650_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1650_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1650_right := by decide +kernel

private def box17503_10_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1650_left.bind (run row17503Orientation.signs 3 0xa28591a4a981))).map Grid.toRows)
private def box17503_10_gram1651_run0 : Option (Grid 11) := box17503_10_gram1651_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1651_run0_eq : (box17503_10_gram1650_left.bind (run row17503Orientation.signs 3 0xa28591a4a981)) = box17503_10_gram1651_run0 := by decide +kernel

private theorem box17503_10_gram1651_run : box17503_10_gram1650_left.bind (run row17503Orientation.signs 3 0xa28591a4a981) = box17503_10_gram1651_run0 :=
  box17503_10_gram1651_run0_eq

private def box17503_10_gram1651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1651_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1651_left : Option (Grid 11) := box17503_10_gram1651_leftRows.map Grid.ofRows
private theorem box17503_10_gram1651_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1651_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1651_left := by decide +kernel

private def box17503_10_gram1651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1651_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1651_right : Option (Grid 11) := box17503_10_gram1651_rightRows.map Grid.ofRows
private theorem box17503_10_gram1651_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1651_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1651_right := by decide +kernel

private def box17503_10_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1651_left.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908184a082a053a851a850a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1652_run0 : Option (Grid 11) := box17503_10_gram1652_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1652_run0_eq : (box17503_10_gram1651_left.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908184a082a053a851a850a891849084908384a140a1a3819381a0818031)) = box17503_10_gram1652_run0 := by decide +kernel

private def box17503_10_gram1652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1652_run0.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908184a082a053a851a850a89184))).map Grid.toRows)
private def box17503_10_gram1652_run8 : Option (Grid 11) := box17503_10_gram1652_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1652_run8_eq : (box17503_10_gram1652_run0.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908184a082a053a851a850a89184)) = box17503_10_gram1652_run8 := by decide +kernel

private def box17503_10_gram1652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1652_run8.bind (run row17503Orientation.signs 7 0x9052504242989285954354a19381))).map Grid.toRows)
private def box17503_10_gram1652_run16 : Option (Grid 11) := box17503_10_gram1652_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1652_run16_eq : (box17503_10_gram1652_run8.bind (run row17503Orientation.signs 7 0x9052504242989285954354a19381)) = box17503_10_gram1652_run16 := by decide +kernel

private theorem box17503_10_gram1652_run : box17503_10_gram1651_left.bind (run row17503Orientation.signs 23 0x9052504242989285954354a193814381908184a082a053a851a850a891849084908384a140a1a3819381a0818031) = box17503_10_gram1652_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9052504242989285954354a193814381908184a082a053a851a850a891849084908384a140a1a3819381a0818031 box17503_10_gram1652_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9052504242989285954354a193814381908184a082a053a851a850a89184 box17503_10_gram1652_run8_eq (box17503_10_gram1652_run16_eq))

def box17503_10_gram1652 : Tree 11 := .close 23 0x9052504242989285954354a193814381908184a082a053a851a850a891849084908384a140a1a3819381a0818031
private theorem box17503_10_gram1652_checked : box17503_10_gram1652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1651_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1652_run (by decide +kernel)

private def box17503_10_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1651_right.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381))).map Grid.toRows)
private def box17503_10_gram1653_run0 : Option (Grid 11) := box17503_10_gram1653_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1653_run0_eq : (box17503_10_gram1651_right.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381)) = box17503_10_gram1653_run0 := by decide +kernel

private def box17503_10_gram1653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1653_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381))).map Grid.toRows)
private def box17503_10_gram1653_run8 : Option (Grid 11) := box17503_10_gram1653_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1653_run8_eq : (box17503_10_gram1653_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a8a2859285a943954354a1a98193814381)) = box17503_10_gram1653_run8 := by decide +kernel

private def box17503_10_gram1653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1653_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a8))).map Grid.toRows)
private def box17503_10_gram1653_run16 : Option (Grid 11) := box17503_10_gram1653_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1653_run16_eq : (box17503_10_gram1653_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a8)) = box17503_10_gram1653_run16 := by decide +kernel

private theorem box17503_10_gram1653_run : box17503_10_gram1651_right.bind (run row17503Orientation.signs 20 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381) = box17503_10_gram1653_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381 box17503_10_gram1653_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a8a2859285a943954354a1a98193814381 box17503_10_gram1653_run8_eq (box17503_10_gram1653_run16_eq))

def box17503_10_gram1653 : Tree 11 := .close 20 0x809490a2905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381
private theorem box17503_10_gram1653_checked : box17503_10_gram1653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1651_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1653_run (by decide +kernel)

def box17503_10_gram1651 : Tree 11 := .split 3 0xa28591a4a981 1 8 (113882409923818) box17503_10_gram1652 box17503_10_gram1653
private theorem box17503_10_gram1651_checked : box17503_10_gram1651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1650_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1651_run box17503_10_gram1651_left_eq box17503_10_gram1651_right_eq box17503_10_gram1652_checked box17503_10_gram1653_checked

private def box17503_10_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1650_right.bind (run row17503Orientation.signs 8 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184908454a14381904184a082a0a310431051a850a8a285918484a140a1a08182a0))).map Grid.toRows)
private def box17503_10_gram1654_run0 : Option (Grid 11) := box17503_10_gram1654_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1654_run0_eq : (box17503_10_gram1650_right.bind (run row17503Orientation.signs 8 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184908454a14381904184a082a0a310431051a850a8a285918484a140a1a08182a0)) = box17503_10_gram1654_run0 := by decide +kernel

private def box17503_10_gram1654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1654_run0.bind (run row17503Orientation.signs 8 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184908454a14381904184a082a0a3104310))).map Grid.toRows)
private def box17503_10_gram1654_run8 : Option (Grid 11) := box17503_10_gram1654_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1654_run8_eq : (box17503_10_gram1654_run0.bind (run row17503Orientation.signs 8 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184908454a14381904184a082a0a3104310)) = box17503_10_gram1654_run8 := by decide +kernel

private def box17503_10_gram1654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1654_run8.bind (run row17503Orientation.signs 8 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184))).map Grid.toRows)
private def box17503_10_gram1654_run16 : Option (Grid 11) := box17503_10_gram1654_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1654_run16_eq : (box17503_10_gram1654_run8.bind (run row17503Orientation.signs 8 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184)) = box17503_10_gram1654_run16 := by decide +kernel

private def box17503_10_gram1654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1654_run16.bind (run row17503Orientation.signs 8 0xa9419180a92090529081928591a4a9439543a981938191a4a980a920))).map Grid.toRows)
private def box17503_10_gram1654_run24 : Option (Grid 11) := box17503_10_gram1654_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1654_run24_eq : (box17503_10_gram1654_run16.bind (run row17503Orientation.signs 8 0xa9419180a92090529081928591a4a9439543a981938191a4a980a920)) = box17503_10_gram1654_run24 := by decide +kernel

private def box17503_10_gram1654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1654_run24.bind (run row17503Orientation.signs 6 0xa9419180a920905290819285))).map Grid.toRows)
private def box17503_10_gram1654_run32 : Option (Grid 11) := box17503_10_gram1654_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1654_run32_eq : (box17503_10_gram1654_run24.bind (run row17503Orientation.signs 6 0xa9419180a920905290819285)) = box17503_10_gram1654_run32 := by decide +kernel

private theorem box17503_10_gram1654_run : box17503_10_gram1650_right.bind (run row17503Orientation.signs 38 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184908454a14381904184a082a0a310431051a850a8a285918484a140a1a08182a0) = box17503_10_gram1654_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184908454a14381904184a082a0a310431051a850a8a285918484a140a1a08182a0 box17503_10_gram1654_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184908454a14381904184a082a0a3104310 box17503_10_gram1654_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184 box17503_10_gram1654_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa9419180a92090529081928591a4a9439543a981938191a4a980a920 box17503_10_gram1654_run24_eq (box17503_10_gram1654_run32_eq))))

def box17503_10_gram1654 : Tree 11 := .close 38 0xa9419180a92090529081928591a4a9439543a981938191a4a980a9209052928595439381908153a8a2859184908454a14381904184a082a0a310431051a850a8a285918484a140a1a08182a0
private theorem box17503_10_gram1654_checked : box17503_10_gram1654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1650_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1654_run (by decide +kernel)

def box17503_10_gram1650 : Tree 11 := .split 7 0x82a0a28551a454a182a051a4a081 8 10 (-61167687849078) box17503_10_gram1651 box17503_10_gram1654
private theorem box17503_10_gram1650_checked : box17503_10_gram1650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1649_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1650_run box17503_10_gram1650_left_eq box17503_10_gram1650_right_eq box17503_10_gram1651_checked box17503_10_gram1654_checked

private def box17503_10_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1649_right.bind (run row17503Orientation.signs 8 0x82a0a28582a050a4a271718387a140a1a041a031))).map Grid.toRows)
private def box17503_10_gram1655_run0 : Option (Grid 11) := box17503_10_gram1655_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1655_run0_eq : (box17503_10_gram1649_right.bind (run row17503Orientation.signs 8 0x82a0a28582a050a4a271718387a140a1a041a031)) = box17503_10_gram1655_run0 := by decide +kernel

private def box17503_10_gram1655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1655_run0.bind (run row17503Orientation.signs 2 0x82a0a285))).map Grid.toRows)
private def box17503_10_gram1655_run8 : Option (Grid 11) := box17503_10_gram1655_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1655_run8_eq : (box17503_10_gram1655_run0.bind (run row17503Orientation.signs 2 0x82a0a285)) = box17503_10_gram1655_run8 := by decide +kernel

private theorem box17503_10_gram1655_run : box17503_10_gram1649_right.bind (run row17503Orientation.signs 10 0x82a0a28582a050a4a271718387a140a1a041a031) = box17503_10_gram1655_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a0a28582a050a4a271718387a140a1a041a031 box17503_10_gram1655_run0_eq (box17503_10_gram1655_run8_eq)

private def box17503_10_gram1655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1655_run8 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1655_left : Option (Grid 11) := box17503_10_gram1655_leftRows.map Grid.ofRows
private theorem box17503_10_gram1655_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1655_run8 0 0 8 10 (-61167687849078) false = box17503_10_gram1655_left := by decide +kernel

private def box17503_10_gram1655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1655_run8 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1655_right : Option (Grid 11) := box17503_10_gram1655_rightRows.map Grid.ofRows
private theorem box17503_10_gram1655_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1655_run8 0 0 8 10 (-61167687849078) true = box17503_10_gram1655_right := by decide +kernel

private def box17503_10_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1655_left.bind (run row17503Orientation.signs 8 0x91a4a98191a46052a98150a8a28591a484a1))).map Grid.toRows)
private def box17503_10_gram1656_run0 : Option (Grid 11) := box17503_10_gram1656_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1656_run0_eq : (box17503_10_gram1655_left.bind (run row17503Orientation.signs 8 0x91a4a98191a46052a98150a8a28591a484a1)) = box17503_10_gram1656_run0 := by decide +kernel

private def box17503_10_gram1656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1656_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_10_gram1656_run8 : Option (Grid 11) := box17503_10_gram1656_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1656_run8_eq : (box17503_10_gram1656_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_10_gram1656_run8 := by decide +kernel

private theorem box17503_10_gram1656_run : box17503_10_gram1655_left.bind (run row17503Orientation.signs 9 0x91a4a98191a46052a98150a8a28591a484a1) = box17503_10_gram1656_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a98191a46052a98150a8a28591a484a1 box17503_10_gram1656_run0_eq (box17503_10_gram1656_run8_eq)

private def box17503_10_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1656_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1656_left : Option (Grid 11) := box17503_10_gram1656_leftRows.map Grid.ofRows
private theorem box17503_10_gram1656_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1656_run8 0 0 1 8 (113882409923818) false = box17503_10_gram1656_left := by decide +kernel

private def box17503_10_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1656_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1656_right : Option (Grid 11) := box17503_10_gram1656_rightRows.map Grid.ofRows
private theorem box17503_10_gram1656_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1656_run8 0 0 1 8 (113882409923818) true = box17503_10_gram1656_right := by decide +kernel

private def box17503_10_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1656_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a7a94387a184a1a981a38193814381a081))).map Grid.toRows)
private def box17503_10_gram1657_run0 : Option (Grid 11) := box17503_10_gram1657_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1657_run0_eq : (box17503_10_gram1656_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a7a94387a184a1a981a38193814381a081)) = box17503_10_gram1657_run0 := by decide +kernel

private def box17503_10_gram1657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1657_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a7))).map Grid.toRows)
private def box17503_10_gram1657_run8 : Option (Grid 11) := box17503_10_gram1657_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1657_run8_eq : (box17503_10_gram1657_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a7)) = box17503_10_gram1657_run8 := by decide +kernel

private def box17503_10_gram1657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1657_run8.bind (run row17503Orientation.signs 7 0x432032a993a84296a285928595a3))).map Grid.toRows)
private def box17503_10_gram1657_run16 : Option (Grid 11) := box17503_10_gram1657_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1657_run16_eq : (box17503_10_gram1657_run8.bind (run row17503Orientation.signs 7 0x432032a993a84296a285928595a3)) = box17503_10_gram1657_run16 := by decide +kernel

private theorem box17503_10_gram1657_run : box17503_10_gram1656_left.bind (run row17503Orientation.signs 23 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a7a94387a184a1a981a38193814381a081) = box17503_10_gram1657_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a7a94387a184a1a981a38193814381a081 box17503_10_gram1657_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a7 box17503_10_gram1657_run8_eq (box17503_10_gram1657_run16_eq))

def box17503_10_gram1657 : Tree 11 := .close 23 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a7a94387a184a1a981a38193814381a081
private theorem box17503_10_gram1657_checked : box17503_10_gram1657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1656_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1657_run (by decide +kernel)

private def box17503_10_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1656_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a787a3a94387a184a1a38193814381))).map Grid.toRows)
private def box17503_10_gram1658_run0 : Option (Grid 11) := box17503_10_gram1658_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1658_run0_eq : (box17503_10_gram1656_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a787a3a94387a184a1a38193814381)) = box17503_10_gram1658_run0 := by decide +kernel

private def box17503_10_gram1658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1658_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0648093a853a8))).map Grid.toRows)
private def box17503_10_gram1658_run8 : Option (Grid 11) := box17503_10_gram1658_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1658_run8_eq : (box17503_10_gram1658_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a9434381408182a0648093a853a8)) = box17503_10_gram1658_run8 := by decide +kernel

private def box17503_10_gram1658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1658_run8.bind (run row17503Orientation.signs 6 0x432032a993a84296a2859285))).map Grid.toRows)
private def box17503_10_gram1658_run16 : Option (Grid 11) := box17503_10_gram1658_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1658_run16_eq : (box17503_10_gram1658_run8.bind (run row17503Orientation.signs 6 0x432032a993a84296a2859285)) = box17503_10_gram1658_run16 := by decide +kernel

private theorem box17503_10_gram1658_run : box17503_10_gram1656_right.bind (run row17503Orientation.signs 22 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a787a3a94387a184a1a38193814381) = box17503_10_gram1658_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a787a3a94387a184a1a38193814381 box17503_10_gram1658_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x432032a993a84296a285928595a3a9434381408182a0648093a853a8 box17503_10_gram1658_run8_eq (box17503_10_gram1658_run16_eq))

def box17503_10_gram1658 : Tree 11 := .close 22 0x432032a993a84296a285928595a3a9434381408182a0648093a853a886a787a3a94387a184a1a38193814381
private theorem box17503_10_gram1658_checked : box17503_10_gram1658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1656_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1658_run (by decide +kernel)

def box17503_10_gram1656 : Tree 11 := .split 9 0x91a4a98191a46052a98150a8a28591a484a1 1 8 (113882409923818) box17503_10_gram1657 box17503_10_gram1658
private theorem box17503_10_gram1656_checked : box17503_10_gram1656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1655_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1656_run box17503_10_gram1656_left_eq box17503_10_gram1656_right_eq box17503_10_gram1657_checked box17503_10_gram1658_checked

private def box17503_10_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1655_right.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_10_gram1659_run0 : Option (Grid 11) := box17503_10_gram1659_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1659_run0_eq : (box17503_10_gram1655_right.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_10_gram1659_run0 := by decide +kernel

private theorem box17503_10_gram1659_run : box17503_10_gram1655_right.bind (run row17503Orientation.signs 3 0xa28582a0a285) = box17503_10_gram1659_run0 :=
  box17503_10_gram1659_run0_eq

private def box17503_10_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1659_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1659_left : Option (Grid 11) := box17503_10_gram1659_leftRows.map Grid.ofRows
private theorem box17503_10_gram1659_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1659_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1659_left := by decide +kernel

private def box17503_10_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1659_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1659_right : Option (Grid 11) := box17503_10_gram1659_rightRows.map Grid.ofRows
private theorem box17503_10_gram1659_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1659_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1659_right := by decide +kernel

private def box17503_10_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1659_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1660_run0 : Option (Grid 11) := box17503_10_gram1660_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1660_run0_eq : (box17503_10_gram1659_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031)) = box17503_10_gram1660_run0 := by decide +kernel

private def box17503_10_gram1660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1660_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381438182a0))).map Grid.toRows)
private def box17503_10_gram1660_run8 : Option (Grid 11) := box17503_10_gram1660_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1660_run8_eq : (box17503_10_gram1660_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381438182a0)) = box17503_10_gram1660_run8 := by decide +kernel

private def box17503_10_gram1660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1660_run8.bind (run row17503Orientation.signs 3 0x82a992a8a298))).map Grid.toRows)
private def box17503_10_gram1660_run16 : Option (Grid 11) := box17503_10_gram1660_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1660_run16_eq : (box17503_10_gram1660_run8.bind (run row17503Orientation.signs 3 0x82a992a8a298)) = box17503_10_gram1660_run16 := by decide +kernel

private theorem box17503_10_gram1660_run : box17503_10_gram1659_left.bind (run row17503Orientation.signs 19 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031) = box17503_10_gram1660_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031 box17503_10_gram1660_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a992a8a298a285928595a3a943a9819381438182a0 box17503_10_gram1660_run8_eq (box17503_10_gram1660_run16_eq))

def box17503_10_gram1660 : Tree 11 := .close 19 0x82a992a8a298a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031
private theorem box17503_10_gram1660_checked : box17503_10_gram1660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1659_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1660_run (by decide +kernel)

private def box17503_10_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1659_right.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1661_run0 : Option (Grid 11) := box17503_10_gram1661_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1661_run0_eq : (box17503_10_gram1659_right.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_10_gram1661_run0 := by decide +kernel

private def box17503_10_gram1661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1661_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a3a943a981938143814081))).map Grid.toRows)
private def box17503_10_gram1661_run8 : Option (Grid 11) := box17503_10_gram1661_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1661_run8_eq : (box17503_10_gram1661_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a285928595a3a943a981938143814081)) = box17503_10_gram1661_run8 := by decide +kernel

private def box17503_10_gram1661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1661_run8.bind (run row17503Orientation.signs 3 0x4098905292a8))).map Grid.toRows)
private def box17503_10_gram1661_run16 : Option (Grid 11) := box17503_10_gram1661_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1661_run16_eq : (box17503_10_gram1661_run8.bind (run row17503Orientation.signs 3 0x4098905292a8)) = box17503_10_gram1661_run16 := by decide +kernel

private theorem box17503_10_gram1661_run : box17503_10_gram1659_right.bind (run row17503Orientation.signs 19 0x4098905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031) = box17503_10_gram1661_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4098905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031 box17503_10_gram1661_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4098905292a8a285928595a3a943a981938143814081 box17503_10_gram1661_run8_eq (box17503_10_gram1661_run16_eq))

def box17503_10_gram1661 : Tree 11 := .close 19 0x4098905292a8a285928595a3a943a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_10_gram1661_checked : box17503_10_gram1661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1659_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1661_run (by decide +kernel)

def box17503_10_gram1659 : Tree 11 := .split 3 0xa28582a0a285 1 8 (113882409923818) box17503_10_gram1660 box17503_10_gram1661
private theorem box17503_10_gram1659_checked : box17503_10_gram1659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1655_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1659_run box17503_10_gram1659_left_eq box17503_10_gram1659_right_eq box17503_10_gram1660_checked box17503_10_gram1661_checked

def box17503_10_gram1655 : Tree 11 := .split 10 0x82a0a28582a050a4a271718387a140a1a041a031 8 10 (-61167687849078) box17503_10_gram1656 box17503_10_gram1659
private theorem box17503_10_gram1655_checked : box17503_10_gram1655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1649_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1655_run box17503_10_gram1655_left_eq box17503_10_gram1655_right_eq box17503_10_gram1656_checked box17503_10_gram1659_checked

def box17503_10_gram1649 : Tree 11 := .split 1 0x8031 1 10 (186420925855643) box17503_10_gram1650 box17503_10_gram1655
private theorem box17503_10_gram1649_checked : box17503_10_gram1649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1648_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1649_run box17503_10_gram1649_left_eq box17503_10_gram1649_right_eq box17503_10_gram1650_checked box17503_10_gram1655_checked

private def box17503_10_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1648_right.bind (run row17503Orientation.signs 8 0x91a4a98151a891a451a4718387a18031))).map Grid.toRows)
private def box17503_10_gram1662_run0 : Option (Grid 11) := box17503_10_gram1662_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1662_run0_eq : (box17503_10_gram1648_right.bind (run row17503Orientation.signs 8 0x91a4a98151a891a451a4718387a18031)) = box17503_10_gram1662_run0 := by decide +kernel

private theorem box17503_10_gram1662_run : box17503_10_gram1648_right.bind (run row17503Orientation.signs 8 0x91a4a98151a891a451a4718387a18031) = box17503_10_gram1662_run0 :=
  box17503_10_gram1662_run0_eq

private def box17503_10_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1662_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1662_left : Option (Grid 11) := box17503_10_gram1662_leftRows.map Grid.ofRows
private theorem box17503_10_gram1662_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1662_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1662_left := by decide +kernel

private def box17503_10_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1662_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1662_right : Option (Grid 11) := box17503_10_gram1662_rightRows.map Grid.ofRows
private theorem box17503_10_gram1662_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1662_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1662_right := by decide +kernel

private def box17503_10_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1662_left.bind (run row17503Orientation.signs 2 0xa371a031))).map Grid.toRows)
private def box17503_10_gram1663_run0 : Option (Grid 11) := box17503_10_gram1663_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1663_run0_eq : (box17503_10_gram1662_left.bind (run row17503Orientation.signs 2 0xa371a031)) = box17503_10_gram1663_run0 := by decide +kernel

private theorem box17503_10_gram1663_run : box17503_10_gram1662_left.bind (run row17503Orientation.signs 2 0xa371a031) = box17503_10_gram1663_run0 :=
  box17503_10_gram1663_run0_eq

private def box17503_10_gram1663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1663_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1663_left : Option (Grid 11) := box17503_10_gram1663_leftRows.map Grid.ofRows
private theorem box17503_10_gram1663_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1663_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1663_left := by decide +kernel

private def box17503_10_gram1663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1663_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1663_right : Option (Grid 11) := box17503_10_gram1663_rightRows.map Grid.ofRows
private theorem box17503_10_gram1663_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1663_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1663_right := by decide +kernel

private def box17503_10_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1663_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a943504354a193814381a371a94184a053a891a891a490a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_10_gram1664_run0 : Option (Grid 11) := box17503_10_gram1664_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1664_run0_eq : (box17503_10_gram1663_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a943504354a193814381a371a94184a053a891a891a490a4718387a184a140a1a981a081)) = box17503_10_gram1664_run0 := by decide +kernel

private def box17503_10_gram1664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1664_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a943504354a193814381a371a94184a053a891a8))).map Grid.toRows)
private def box17503_10_gram1664_run8 : Option (Grid 11) := box17503_10_gram1664_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1664_run8_eq : (box17503_10_gram1664_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a943504354a193814381a371a94184a053a891a8)) = box17503_10_gram1664_run8 := by decide +kernel

private def box17503_10_gram1664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1664_run8.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a9435043))).map Grid.toRows)
private def box17503_10_gram1664_run16 : Option (Grid 11) := box17503_10_gram1664_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1664_run16_eq : (box17503_10_gram1664_run8.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a9435043)) = box17503_10_gram1664_run16 := by decide +kernel

private def box17503_10_gram1664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1664_run16.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943954384a1438184a354a36052))).map Grid.toRows)
private def box17503_10_gram1664_run24 : Option (Grid 11) := box17503_10_gram1664_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1664_run24_eq : (box17503_10_gram1664_run16.bind (run row17503Orientation.signs 8 0x93a8a94393a8a94393a8a943954384a1438184a354a36052)) = box17503_10_gram1664_run24 := by decide +kernel

private def box17503_10_gram1664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1664_run24.bind (run row17503Orientation.signs 4 0x93a8a94393a8a943))).map Grid.toRows)
private def box17503_10_gram1664_run32 : Option (Grid 11) := box17503_10_gram1664_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1664_run32_eq : (box17503_10_gram1664_run24.bind (run row17503Orientation.signs 4 0x93a8a94393a8a943)) = box17503_10_gram1664_run32 := by decide +kernel

private theorem box17503_10_gram1664_run : box17503_10_gram1663_left.bind (run row17503Orientation.signs 36 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a943504354a193814381a371a94184a053a891a891a490a4718387a184a140a1a981a081) = box17503_10_gram1664_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a943504354a193814381a371a94184a053a891a891a490a4718387a184a140a1a981a081 box17503_10_gram1664_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a943504354a193814381a371a94184a053a891a8 box17503_10_gram1664_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a9435043 box17503_10_gram1664_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a94393a8a94393a8a943954384a1438184a354a36052 box17503_10_gram1664_run24_eq (box17503_10_gram1664_run32_eq))))

private def box17503_10_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1664_run32 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1664_left : Option (Grid 11) := box17503_10_gram1664_leftRows.map Grid.ofRows
private theorem box17503_10_gram1664_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1664_run32 0 0 1 8 (138186364133098) false = box17503_10_gram1664_left := by decide +kernel

private def box17503_10_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1664_run32 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1664_right : Option (Grid 11) := box17503_10_gram1664_rightRows.map Grid.ofRows
private theorem box17503_10_gram1664_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1664_run32 0 0 1 8 (138186364133098) true = box17503_10_gram1664_right := by decide +kernel

private def box17503_10_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1664_left.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a94382a095a893a8a285a943438182a0a25050a884a1a0818031))).map Grid.toRows)
private def box17503_10_gram1665_run0 : Option (Grid 11) := box17503_10_gram1665_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1665_run0_eq : (box17503_10_gram1664_left.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a94382a095a893a8a285a943438182a0a25050a884a1a0818031)) = box17503_10_gram1665_run0 := by decide +kernel

private def box17503_10_gram1665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1665_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a94382a095a893a8a285))).map Grid.toRows)
private def box17503_10_gram1665_run8 : Option (Grid 11) := box17503_10_gram1665_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1665_run8_eq : (box17503_10_gram1665_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a94382a095a893a8a285)) = box17503_10_gram1665_run8 := by decide +kernel

private def box17503_10_gram1665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1665_run8.bind (run row17503Orientation.signs 5 0x312032a993a821988295))).map Grid.toRows)
private def box17503_10_gram1665_run16 : Option (Grid 11) := box17503_10_gram1665_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1665_run16_eq : (box17503_10_gram1665_run8.bind (run row17503Orientation.signs 5 0x312032a993a821988295)) = box17503_10_gram1665_run16 := by decide +kernel

private theorem box17503_10_gram1665_run : box17503_10_gram1664_left.bind (run row17503Orientation.signs 21 0x312032a993a821988295a285928591a4a94382a095a893a8a285a943438182a0a25050a884a1a0818031) = box17503_10_gram1665_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a993a821988295a285928591a4a94382a095a893a8a285a943438182a0a25050a884a1a0818031 box17503_10_gram1665_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a993a821988295a285928591a4a94382a095a893a8a285 box17503_10_gram1665_run8_eq (box17503_10_gram1665_run16_eq))

def box17503_10_gram1665 : Tree 11 := .close 21 0x312032a993a821988295a285928591a4a94382a095a893a8a285a943438182a0a25050a884a1a0818031
private theorem box17503_10_gram1665_checked : box17503_10_gram1665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1664_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1665_run (by decide +kernel)

private def box17503_10_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1664_right.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a890a850a886a791a451a487a354a37183a94387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1666_run0 : Option (Grid 11) := box17503_10_gram1666_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1666_run0_eq : (box17503_10_gram1664_right.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a890a850a886a791a451a487a354a37183a94387a184a140a1a3814381a0818031)) = box17503_10_gram1666_run0 := by decide +kernel

private def box17503_10_gram1666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1666_run0.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a890a850a886a791a451a487a354a37183))).map Grid.toRows)
private def box17503_10_gram1666_run8 : Option (Grid 11) := box17503_10_gram1666_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1666_run8_eq : (box17503_10_gram1666_run0.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a890a850a886a791a451a487a354a37183)) = box17503_10_gram1666_run8 := by decide +kernel

private def box17503_10_gram1666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1666_run8.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a8))).map Grid.toRows)
private def box17503_10_gram1666_run16 : Option (Grid 11) := box17503_10_gram1666_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1666_run16_eq : (box17503_10_gram1666_run8.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a8)) = box17503_10_gram1666_run16 := by decide +kernel

private def box17503_10_gram1666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1666_run16.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480))).map Grid.toRows)
private def box17503_10_gram1666_run24 : Option (Grid 11) := box17503_10_gram1666_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1666_run24_eq : (box17503_10_gram1666_run16.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480)) = box17503_10_gram1666_run24 := by decide +kernel

private def box17503_10_gram1666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1666_run24.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a94390526052))).map Grid.toRows)
private def box17503_10_gram1666_run32 : Option (Grid 11) := box17503_10_gram1666_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1666_run32_eq : (box17503_10_gram1666_run24.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a94390526052)) = box17503_10_gram1666_run32 := by decide +kernel

private def box17503_10_gram1666_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1666_run32.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a84296))).map Grid.toRows)
private def box17503_10_gram1666_run40 : Option (Grid 11) := box17503_10_gram1666_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1666_run40_eq : (box17503_10_gram1666_run32.bind (run row17503Orientation.signs 8 0x81323291927172619321918021808240324021306120321097a84296)) = box17503_10_gram1666_run40 := by decide +kernel

private def box17503_10_gram1666_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1666_run40.bind (run row17503Orientation.signs 6 0x813232919271726193219180))).map Grid.toRows)
private def box17503_10_gram1666_run48 : Option (Grid 11) := box17503_10_gram1666_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1666_run48_eq : (box17503_10_gram1666_run40.bind (run row17503Orientation.signs 6 0x813232919271726193219180)) = box17503_10_gram1666_run48 := by decide +kernel

private theorem box17503_10_gram1666_run : box17503_10_gram1664_right.bind (run row17503Orientation.signs 54 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a890a850a886a791a451a487a354a37183a94387a184a140a1a3814381a0818031) = box17503_10_gram1666_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a890a850a886a791a451a487a354a37183a94387a184a140a1a3814381a0818031 box17503_10_gram1666_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a890a850a886a791a451a487a354a37183 box17503_10_gram1666_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a8 box17503_10_gram1666_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480 box17503_10_gram1666_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a94390526052 box17503_10_gram1666_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x81323291927172619321918021808240324021306120321097a84296 box17503_10_gram1666_run40_eq (box17503_10_gram1666_run48_eq))))))

def box17503_10_gram1666 : Tree 11 := .close 54 0x81323291927172619321918021808240324021306120321097a842968295329591a4619492a3a9439052605243819081a3719271a251725142516480215097a895a875a893a853a891a851a890a850a886a791a451a487a354a37183a94387a184a140a1a3814381a0818031
private theorem box17503_10_gram1666_checked : box17503_10_gram1666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1664_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1666_run (by decide +kernel)

def box17503_10_gram1664 : Tree 11 := .split 36 0x93a8a94393a8a94393a8a943954384a1438184a354a36052438193a853a850a887a384a3a943504354a193814381a371a94184a053a891a891a490a4718387a184a140a1a981a081 1 8 (138186364133098) box17503_10_gram1665 box17503_10_gram1666
private theorem box17503_10_gram1664_checked : box17503_10_gram1664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1663_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1664_run box17503_10_gram1664_left_eq box17503_10_gram1664_right_eq box17503_10_gram1665_checked box17503_10_gram1666_checked

private def box17503_10_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1663_right.bind (run row17503Orientation.signs 8 0x91a454a1a98153a891a891a484a1a98184a0))).map Grid.toRows)
private def box17503_10_gram1667_run0 : Option (Grid 11) := box17503_10_gram1667_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1667_run0_eq : (box17503_10_gram1663_right.bind (run row17503Orientation.signs 8 0x91a454a1a98153a891a891a484a1a98184a0)) = box17503_10_gram1667_run0 := by decide +kernel

private def box17503_10_gram1667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1667_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_10_gram1667_run8 : Option (Grid 11) := box17503_10_gram1667_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1667_run8_eq : (box17503_10_gram1667_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_10_gram1667_run8 := by decide +kernel

private theorem box17503_10_gram1667_run : box17503_10_gram1663_right.bind (run row17503Orientation.signs 9 0x91a454a1a98153a891a891a484a1a98184a0) = box17503_10_gram1667_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a454a1a98153a891a891a484a1a98184a0 box17503_10_gram1667_run0_eq (box17503_10_gram1667_run8_eq)

private def box17503_10_gram1667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1667_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1667_left : Option (Grid 11) := box17503_10_gram1667_leftRows.map Grid.ofRows
private theorem box17503_10_gram1667_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1667_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1667_left := by decide +kernel

private def box17503_10_gram1667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1667_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1667_right : Option (Grid 11) := box17503_10_gram1667_rightRows.map Grid.ofRows
private theorem box17503_10_gram1667_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1667_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1667_right := by decide +kernel

private def box17503_10_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1667_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a943954354a14381a251215093a851a850a8a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1668_run0 : Option (Grid 11) := box17503_10_gram1668_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1668_run0_eq : (box17503_10_gram1667_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a943954354a14381a251215093a851a850a8a94384a140a1a981a38193814381a0818031)) = box17503_10_gram1668_run0 := by decide +kernel

private def box17503_10_gram1668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1668_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a943954354a14381a251215093a851a850a8a943))).map Grid.toRows)
private def box17503_10_gram1668_run8 : Option (Grid 11) := box17503_10_gram1668_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1668_run8_eq : (box17503_10_gram1668_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a943954354a14381a251215093a851a850a8a943)) = box17503_10_gram1668_run8 := by decide +kernel

private def box17503_10_gram1668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1668_run8.bind (run row17503Orientation.signs 7 0x80949052928582a095a8a9439543))).map Grid.toRows)
private def box17503_10_gram1668_run16 : Option (Grid 11) := box17503_10_gram1668_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1668_run16_eq : (box17503_10_gram1668_run8.bind (run row17503Orientation.signs 7 0x80949052928582a095a8a9439543)) = box17503_10_gram1668_run16 := by decide +kernel

private theorem box17503_10_gram1668_run : box17503_10_gram1667_left.bind (run row17503Orientation.signs 23 0x80949052928582a095a8a943954354a14381a251215093a851a850a8a94384a140a1a981a38193814381a0818031) = box17503_10_gram1668_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80949052928582a095a8a943954354a14381a251215093a851a850a8a94384a140a1a981a38193814381a0818031 box17503_10_gram1668_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80949052928582a095a8a943954354a14381a251215093a851a850a8a943 box17503_10_gram1668_run8_eq (box17503_10_gram1668_run16_eq))

def box17503_10_gram1668 : Tree 11 := .close 23 0x80949052928582a095a8a943954354a14381a251215093a851a850a8a94384a140a1a981a38193814381a0818031
private theorem box17503_10_gram1668_checked : box17503_10_gram1668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1667_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1668_run (by decide +kernel)

private def box17503_10_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1667_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031215093a891a851a850a891a4a943504384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1669_run0 : Option (Grid 11) := box17503_10_gram1669_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1669_run0_eq : (box17503_10_gram1667_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031215093a891a851a850a891a4a943504384a140a1a981a38193814381a0818031)) = box17503_10_gram1669_run0 := by decide +kernel

private def box17503_10_gram1669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1669_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031215093a891a851a850a891a4a9435043))).map Grid.toRows)
private def box17503_10_gram1669_run8 : Option (Grid 11) := box17503_10_gram1669_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1669_run8_eq : (box17503_10_gram1669_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031215093a891a851a850a891a4a9435043)) = box17503_10_gram1669_run8 := by decide +kernel

private def box17503_10_gram1669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1669_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031))).map Grid.toRows)
private def box17503_10_gram1669_run16 : Option (Grid 11) := box17503_10_gram1669_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1669_run16_eq : (box17503_10_gram1669_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031)) = box17503_10_gram1669_run16 := by decide +kernel

private def box17503_10_gram1669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1669_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a03210))).map Grid.toRows)
private def box17503_10_gram1669_run24 : Option (Grid 11) := box17503_10_gram1669_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1669_run24_eq : (box17503_10_gram1669_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a03210)) = box17503_10_gram1669_run24 := by decide +kernel

private def box17503_10_gram1669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1669_run24.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285))).map Grid.toRows)
private def box17503_10_gram1669_run32 : Option (Grid 11) := box17503_10_gram1669_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1669_run32_eq : (box17503_10_gram1669_run24.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a28091802180213032a88295a285)) = box17503_10_gram1669_run32 := by decide +kernel

private def box17503_10_gram1669_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1669_run32.bind (run row17503Orientation.signs 4 0x8094409390a29052))).map Grid.toRows)
private def box17503_10_gram1669_run40 : Option (Grid 11) := box17503_10_gram1669_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1669_run40_eq : (box17503_10_gram1669_run32.bind (run row17503Orientation.signs 4 0x8094409390a29052)) = box17503_10_gram1669_run40 := by decide +kernel

private theorem box17503_10_gram1669_run : box17503_10_gram1667_right.bind (run row17503Orientation.signs 44 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031215093a891a851a850a891a4a943504384a140a1a981a38193814381a0818031) = box17503_10_gram1669_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031215093a891a851a850a891a4a943504384a140a1a981a38193814381a0818031 box17503_10_gram1669_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031215093a891a851a850a891a4a9435043 box17503_10_gram1669_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031 box17503_10_gram1669_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a03210 box17503_10_gram1669_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x8094409390a2905292a1a28091802180213032a88295a285 box17503_10_gram1669_run32_eq (box17503_10_gram1669_run40_eq)))))

def box17503_10_gram1669 : Tree 11 := .close 44 0x8094409390a2905292a1a28091802180213032a88295a285928591a4a293a9439052908182a0321095a893a895a392a3a9434381a2519031215093a891a851a850a891a4a943504384a140a1a981a38193814381a0818031
private theorem box17503_10_gram1669_checked : box17503_10_gram1669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1667_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1669_run (by decide +kernel)

def box17503_10_gram1667 : Tree 11 := .split 9 0x91a454a1a98153a891a891a484a1a98184a0 1 8 (138186364133098) box17503_10_gram1668 box17503_10_gram1669
private theorem box17503_10_gram1667_checked : box17503_10_gram1667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1663_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1667_run box17503_10_gram1667_left_eq box17503_10_gram1667_right_eq box17503_10_gram1668_checked box17503_10_gram1669_checked

def box17503_10_gram1663 : Tree 11 := .split 2 0xa371a031 8 10 (-61167687849078) box17503_10_gram1664 box17503_10_gram1667
private theorem box17503_10_gram1663_checked : box17503_10_gram1663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1662_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1663_run box17503_10_gram1663_left_eq box17503_10_gram1663_right_eq box17503_10_gram1664_checked box17503_10_gram1667_checked

private def box17503_10_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1662_right.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371a27184a053a891a891a451a487a3718387a184a154a140a1a981a371a041a031))).map Grid.toRows)
private def box17503_10_gram1670_run0 : Option (Grid 11) := box17503_10_gram1670_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run0_eq : (box17503_10_gram1662_right.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371a27184a053a891a891a451a487a3718387a184a154a140a1a981a371a041a031)) = box17503_10_gram1670_run0 := by decide +kernel

private def box17503_10_gram1670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run0.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371a27184a053a891a891a451a487a37183))).map Grid.toRows)
private def box17503_10_gram1670_run8 : Option (Grid 11) := box17503_10_gram1670_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run8_eq : (box17503_10_gram1670_run0.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371a27184a053a891a891a451a487a37183)) = box17503_10_gram1670_run8 := by decide +kernel

private def box17503_10_gram1670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run8.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371))).map Grid.toRows)
private def box17503_10_gram1670_run16 : Option (Grid 11) := box17503_10_gram1670_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run16_eq : (box17503_10_gram1670_run8.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371)) = box17503_10_gram1670_run16 := by decide +kernel

private def box17503_10_gram1670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run16.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a8))).map Grid.toRows)
private def box17503_10_gram1670_run24 : Option (Grid 11) := box17503_10_gram1670_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run24_eq : (box17503_10_gram1670_run16.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a8)) = box17503_10_gram1670_run24 := by decide +kernel

private def box17503_10_gram1670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run24.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a4))).map Grid.toRows)
private def box17503_10_gram1670_run32 : Option (Grid 11) := box17503_10_gram1670_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run32_eq : (box17503_10_gram1670_run24.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a4)) = box17503_10_gram1670_run32 := by decide +kernel

private def box17503_10_gram1670_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run32.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943))).map Grid.toRows)
private def box17503_10_gram1670_run40 : Option (Grid 11) := box17503_10_gram1670_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run40_eq : (box17503_10_gram1670_run32.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943)) = box17503_10_gram1670_run40 := by decide +kernel

private def box17503_10_gram1670_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run40.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a3))).map Grid.toRows)
private def box17503_10_gram1670_run48 : Option (Grid 11) := box17503_10_gram1670_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run48_eq : (box17503_10_gram1670_run40.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a3)) = box17503_10_gram1670_run48 := by decide +kernel

private def box17503_10_gram1670_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run48.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a9))).map Grid.toRows)
private def box17503_10_gram1670_run56 : Option (Grid 11) := box17503_10_gram1670_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run56_eq : (box17503_10_gram1670_run48.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a9)) = box17503_10_gram1670_run56 := by decide +kernel

private def box17503_10_gram1670_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run56.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4))).map Grid.toRows)
private def box17503_10_gram1670_run64 : Option (Grid 11) := box17503_10_gram1670_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run64_eq : (box17503_10_gram1670_run56.bind (run row17503Orientation.signs 8 0x932191803240913021304320321032a993a8429691a4)) = box17503_10_gram1670_run64 := by decide +kernel

private def box17503_10_gram1670_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1670_run64.bind (run row17503Orientation.signs 3 0x932191803240))).map Grid.toRows)
private def box17503_10_gram1670_run72 : Option (Grid 11) := box17503_10_gram1670_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1670_run72_eq : (box17503_10_gram1670_run64.bind (run row17503Orientation.signs 3 0x932191803240)) = box17503_10_gram1670_run72 := by decide +kernel

private theorem box17503_10_gram1670_run : box17503_10_gram1662_right.bind (run row17503Orientation.signs 75 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371a27184a053a891a891a451a487a3718387a184a154a140a1a981a371a041a031) = box17503_10_gram1670_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371a27184a053a891a891a451a487a3718387a184a154a140a1a981a371a041a031 box17503_10_gram1670_run0_eq (run_from_eq row17503Orientation.signs 8 59 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371a27184a053a891a891a451a487a37183 box17503_10_gram1670_run8_eq (run_from_eq row17503Orientation.signs 8 51 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371 box17503_10_gram1670_run16_eq (run_from_eq row17503Orientation.signs 8 43 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a8 box17503_10_gram1670_run24_eq (run_from_eq row17503Orientation.signs 8 35 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a4 box17503_10_gram1670_run32_eq (run_from_eq row17503Orientation.signs 8 27 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943 box17503_10_gram1670_run40_eq (run_from_eq row17503Orientation.signs 8 19 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a3 box17503_10_gram1670_run48_eq (run_from_eq row17503Orientation.signs 8 11 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a9 box17503_10_gram1670_run56_eq (run_from_eq row17503Orientation.signs 8 3 0x932191803240913021304320321032a993a8429691a4 box17503_10_gram1670_run64_eq (box17503_10_gram1670_run72_eq)))))))))

def box17503_10_gram1670 : Tree 11 := .close 75 0x932191803240913021304320321032a993a8429691a4a9439052438184906480213064a932a995a893a8a943905243814251849092a39052908195a893a8a285928591a4a943a371903182a095a893a886a7a28591a495a37183a9436052a37182a093a850a887a37183a943504354a193814381a371a27184a053a891a891a451a487a3718387a184a154a140a1a981a371a041a031
private theorem box17503_10_gram1670_checked : box17503_10_gram1670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1662_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1670_run (by decide +kernel)

def box17503_10_gram1662 : Tree 11 := .split 8 0x91a4a98151a891a451a4718387a18031 1 10 (186420925855643) box17503_10_gram1663 box17503_10_gram1670
private theorem box17503_10_gram1662_checked : box17503_10_gram1662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1648_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1662_run box17503_10_gram1662_left_eq box17503_10_gram1662_right_eq box17503_10_gram1663_checked box17503_10_gram1670_checked

def box17503_10_gram1648 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1649 box17503_10_gram1662
theorem box17503_10_gram1648_checked : box17503_10_gram1648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1630_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1648_run box17503_10_gram1648_left_eq box17503_10_gram1648_right_eq box17503_10_gram1649_checked box17503_10_gram1662_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
