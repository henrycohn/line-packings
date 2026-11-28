module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1494_run : box17503_15_gram1493_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1493_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1493_left

private def box17503_15_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1493_left 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1494_left : Option (Grid 11) := box17503_15_gram1494_leftRows.map Grid.ofRows
private theorem box17503_15_gram1494_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1493_left 0 0 1 8 (129488755795221) false = box17503_15_gram1494_left := by decide +kernel

private def box17503_15_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1493_left 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1494_right : Option (Grid 11) := box17503_15_gram1494_rightRows.map Grid.ofRows
private theorem box17503_15_gram1494_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1493_left 0 0 1 8 (129488755795221) true = box17503_15_gram1494_right := by decide +kernel

private def box17503_15_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1494_left.bind (run row17503Orientation.signs 5 0xa081a041408184a18031))).map Grid.toRows)
private def box17503_15_gram1495_run0 : Option (Grid 11) := box17503_15_gram1495_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1495_run0_eq : (box17503_15_gram1494_left.bind (run row17503Orientation.signs 5 0xa081a041408184a18031)) = box17503_15_gram1495_run0 := by decide +kernel

private theorem box17503_15_gram1495_run : box17503_15_gram1494_left.bind (run row17503Orientation.signs 5 0xa081a041408184a18031) = box17503_15_gram1495_run0 :=
  box17503_15_gram1495_run0_eq

private def box17503_15_gram1495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1495_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1495_left : Option (Grid 11) := box17503_15_gram1495_leftRows.map Grid.ofRows
private theorem box17503_15_gram1495_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1495_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1495_left := by decide +kernel

private def box17503_15_gram1495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1495_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1495_right : Option (Grid 11) := box17503_15_gram1495_rightRows.map Grid.ofRows
private theorem box17503_15_gram1495_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1495_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1495_right := by decide +kernel

private def box17503_15_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1495_left.bind (run row17503Orientation.signs 2 0xa0819041))).map Grid.toRows)
private def box17503_15_gram1496_run0 : Option (Grid 11) := box17503_15_gram1496_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1496_run0_eq : (box17503_15_gram1495_left.bind (run row17503Orientation.signs 2 0xa0819041)) = box17503_15_gram1496_run0 := by decide +kernel

private theorem box17503_15_gram1496_run : box17503_15_gram1495_left.bind (run row17503Orientation.signs 2 0xa0819041) = box17503_15_gram1496_run0 :=
  box17503_15_gram1496_run0_eq

private def box17503_15_gram1496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1496_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1496_left : Option (Grid 11) := box17503_15_gram1496_leftRows.map Grid.ofRows
private theorem box17503_15_gram1496_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1496_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1496_left := by decide +kernel

private def box17503_15_gram1496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1496_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1496_right : Option (Grid 11) := box17503_15_gram1496_rightRows.map Grid.ofRows
private theorem box17503_15_gram1496_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1496_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1496_right := by decide +kernel

private def box17503_15_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1496_left.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a021a09580a28591849084408184a082a0a285408184a082a082a5a25151a850a8))).map Grid.toRows)
private def box17503_15_gram1497_run0 : Option (Grid 11) := box17503_15_gram1497_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1497_run0_eq : (box17503_15_gram1496_left.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a021a09580a28591849084408184a082a0a285408184a082a082a5a25151a850a8)) = box17503_15_gram1497_run0 := by decide +kernel

private def box17503_15_gram1497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1497_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a021a09580a28591849084408184a082a0))).map Grid.toRows)
private def box17503_15_gram1497_run8 : Option (Grid 11) := box17503_15_gram1497_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1497_run8_eq : (box17503_15_gram1497_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a021a09580a28591849084408184a082a0)) = box17503_15_gram1497_run8 := by decide +kernel

private def box17503_15_gram1497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1497_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a0))).map Grid.toRows)
private def box17503_15_gram1497_run16 : Option (Grid 11) := box17503_15_gram1497_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1497_run16_eq : (box17503_15_gram1497_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a0)) = box17503_15_gram1497_run16 := by decide +kernel

private def box17503_15_gram1497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1497_run16.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a184a082a021a0a980a2859184))).map Grid.toRows)
private def box17503_15_gram1497_run24 : Option (Grid 11) := box17503_15_gram1497_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1497_run24_eq : (box17503_15_gram1497_run16.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a184a082a021a0a980a2859184)) = box17503_15_gram1497_run24 := by decide +kernel

private def box17503_15_gram1497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1497_run24.bind (run row17503Orientation.signs 5 0x809490a292a1a940a285))).map Grid.toRows)
private def box17503_15_gram1497_run32 : Option (Grid 11) := box17503_15_gram1497_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1497_run32_eq : (box17503_15_gram1497_run24.bind (run row17503Orientation.signs 5 0x809490a292a1a940a285)) = box17503_15_gram1497_run32 := by decide +kernel

private theorem box17503_15_gram1497_run : box17503_15_gram1496_left.bind (run row17503Orientation.signs 37 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a021a09580a28591849084408184a082a0a285408184a082a082a5a25151a850a8) = box17503_15_gram1497_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a021a09580a28591849084408184a082a0a285408184a082a082a5a25151a850a8 box17503_15_gram1497_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a021a09580a28591849084408184a082a0 box17503_15_gram1497_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a0 box17503_15_gram1497_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a292a1a940a285905292a184a082a021a0a980a2859184 box17503_15_gram1497_run24_eq (box17503_15_gram1497_run32_eq))))

def box17503_15_gram1497 : Tree 11 := .close 37 0x809490a292a1a940a285905292a184a082a021a0a980a2859184908491a2905292a1a981408184a082a021a09580a28591849084408184a082a0a285408184a082a082a5a25151a850a8
private theorem box17503_15_gram1497_checked : box17503_15_gram1497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1496_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1497_run (by decide +kernel)

private def box17503_15_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1496_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_15_gram1498_run0 : Option (Grid 11) := box17503_15_gram1498_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1498_run0_eq : (box17503_15_gram1496_right.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8a081)) = box17503_15_gram1498_run0 := by decide +kernel

private def box17503_15_gram1498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1498_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a09580a28582a0a28591849084))).map Grid.toRows)
private def box17503_15_gram1498_run8 : Option (Grid 11) := box17503_15_gram1498_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1498_run8_eq : (box17503_15_gram1498_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a1a98121a09580a28582a0a28591849084)) = box17503_15_gram1498_run8 := by decide +kernel

private def box17503_15_gram1498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1498_run8.bind (run row17503Orientation.signs 5 0x8410409890a2905292a1))).map Grid.toRows)
private def box17503_15_gram1498_run16 : Option (Grid 11) := box17503_15_gram1498_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1498_run16_eq : (box17503_15_gram1498_run8.bind (run row17503Orientation.signs 5 0x8410409890a2905292a1)) = box17503_15_gram1498_run16 := by decide +kernel

private theorem box17503_15_gram1498_run : box17503_15_gram1496_right.bind (run row17503Orientation.signs 21 0x8410409890a2905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8a081) = box17503_15_gram1498_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8410409890a2905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8a081 box17503_15_gram1498_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8410409890a2905292a1a98121a09580a28582a0a28591849084 box17503_15_gram1498_run8_eq (box17503_15_gram1498_run16_eq))

def box17503_15_gram1498 : Tree 11 := .close 21 0x8410409890a2905292a1a98121a09580a28582a0a2859184908484a082a04081a25184a051a850a8a081
private theorem box17503_15_gram1498_checked : box17503_15_gram1498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1496_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1498_run (by decide +kernel)

def box17503_15_gram1496 : Tree 11 := .split 2 0xa0819041 8 10 (-90587810997658) box17503_15_gram1497 box17503_15_gram1498
private theorem box17503_15_gram1496_checked : box17503_15_gram1496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1495_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1496_run box17503_15_gram1496_left_eq box17503_15_gram1496_right_eq box17503_15_gram1497_checked box17503_15_gram1498_checked

private def box17503_15_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1495_right.bind (run row17503Orientation.signs 4 0x904191a484a1a041))).map Grid.toRows)
private def box17503_15_gram1499_run0 : Option (Grid 11) := box17503_15_gram1499_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1499_run0_eq : (box17503_15_gram1495_right.bind (run row17503Orientation.signs 4 0x904191a484a1a041)) = box17503_15_gram1499_run0 := by decide +kernel

private theorem box17503_15_gram1499_run : box17503_15_gram1495_right.bind (run row17503Orientation.signs 4 0x904191a484a1a041) = box17503_15_gram1499_run0 :=
  box17503_15_gram1499_run0_eq

private def box17503_15_gram1499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1499_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1499_left : Option (Grid 11) := box17503_15_gram1499_leftRows.map Grid.ofRows
private theorem box17503_15_gram1499_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1499_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1499_left := by decide +kernel

private def box17503_15_gram1499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1499_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1499_right : Option (Grid 11) := box17503_15_gram1499_rightRows.map Grid.ofRows
private theorem box17503_15_gram1499_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1499_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1499_right := by decide +kernel

private def box17503_15_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1499_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a090844081a251904184a051a8408184a0))).map Grid.toRows)
private def box17503_15_gram1500_run0 : Option (Grid 11) := box17503_15_gram1500_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1500_run0_eq : (box17503_15_gram1499_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a090844081a251904184a051a8408184a0)) = box17503_15_gram1500_run0 := by decide +kernel

private def box17503_15_gram1500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1500_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1500_run8 : Option (Grid 11) := box17503_15_gram1500_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1500_run8_eq : (box17503_15_gram1500_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram1500_run8 := by decide +kernel

private theorem box17503_15_gram1500_run : box17503_15_gram1499_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a090844081a251904184a051a8408184a0) = box17503_15_gram1500_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a090844081a251904184a051a8408184a0 box17503_15_gram1500_run0_eq (box17503_15_gram1500_run8_eq)

private def box17503_15_gram1500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1500_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1500_left : Option (Grid 11) := box17503_15_gram1500_leftRows.map Grid.ofRows
private theorem box17503_15_gram1500_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1500_run8 0 0 1 8 (117554285930045) false = box17503_15_gram1500_left := by decide +kernel

private def box17503_15_gram1500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1500_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1500_right : Option (Grid 11) := box17503_15_gram1500_rightRows.map Grid.ofRows
private theorem box17503_15_gram1500_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1500_run8 0 0 1 8 (117554285930045) true = box17503_15_gram1500_right := by decide +kernel

private def box17503_15_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1500_left.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a980958050a89184908484a1a0814081))).map Grid.toRows)
private def box17503_15_gram1501_run0 : Option (Grid 11) := box17503_15_gram1501_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1501_run0_eq : (box17503_15_gram1500_left.bind (run row17503Orientation.signs 8 0x809490a2905292a184a021a0a980958050a89184908484a1a0814081)) = box17503_15_gram1501_run0 := by decide +kernel

private def box17503_15_gram1501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1501_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a184a021a0))).map Grid.toRows)
private def box17503_15_gram1501_run8 : Option (Grid 11) := box17503_15_gram1501_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1501_run8_eq : (box17503_15_gram1501_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a184a021a0)) = box17503_15_gram1501_run8 := by decide +kernel

private theorem box17503_15_gram1501_run : box17503_15_gram1500_left.bind (run row17503Orientation.signs 14 0x809490a2905292a184a021a0a980958050a89184908484a1a0814081) = box17503_15_gram1501_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a184a021a0a980958050a89184908484a1a0814081 box17503_15_gram1501_run0_eq (box17503_15_gram1501_run8_eq)

def box17503_15_gram1501 : Tree 11 := .close 14 0x809490a2905292a184a021a0a980958050a89184908484a1a0814081
private theorem box17503_15_gram1501_checked : box17503_15_gram1501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1500_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1501_run (by decide +kernel)

private def box17503_15_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1500_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905254a192a1a98193814381908182a021a0958053a891a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram1502_run0 : Option (Grid 11) := box17503_15_gram1502_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1502_run0_eq : (box17503_15_gram1500_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905254a192a1a98193814381908182a021a0958053a891a850a8918484a1a381a0818031)) = box17503_15_gram1502_run0 := by decide +kernel

private def box17503_15_gram1502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1502_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905254a192a1a98193814381908182a021a09580))).map Grid.toRows)
private def box17503_15_gram1502_run8 : Option (Grid 11) := box17503_15_gram1502_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1502_run8_eq : (box17503_15_gram1502_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905254a192a1a98193814381908182a021a09580)) = box17503_15_gram1502_run8 := by decide +kernel

private def box17503_15_gram1502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1502_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905254a1))).map Grid.toRows)
private def box17503_15_gram1502_run16 : Option (Grid 11) := box17503_15_gram1502_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1502_run16_eq : (box17503_15_gram1502_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94121a09180a920a2859543905254a1)) = box17503_15_gram1502_run16 := by decide +kernel

private def box17503_15_gram1502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1502_run16.bind (run row17503Orientation.signs 4 0xa092905292a19081))).map Grid.toRows)
private def box17503_15_gram1502_run24 : Option (Grid 11) := box17503_15_gram1502_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1502_run24_eq : (box17503_15_gram1502_run16.bind (run row17503Orientation.signs 4 0xa092905292a19081)) = box17503_15_gram1502_run24 := by decide +kernel

private theorem box17503_15_gram1502_run : box17503_15_gram1500_right.bind (run row17503Orientation.signs 28 0xa092905292a19081a94121a09180a920a2859543905254a192a1a98193814381908182a021a0958053a891a850a8918484a1a381a0818031) = box17503_15_gram1502_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa092905292a19081a94121a09180a920a2859543905254a192a1a98193814381908182a021a0958053a891a850a8918484a1a381a0818031 box17503_15_gram1502_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa092905292a19081a94121a09180a920a2859543905254a192a1a98193814381908182a021a09580 box17503_15_gram1502_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a19081a94121a09180a920a2859543905254a1 box17503_15_gram1502_run16_eq (box17503_15_gram1502_run24_eq)))

def box17503_15_gram1502 : Tree 11 := .close 28 0xa092905292a19081a94121a09180a920a2859543905254a192a1a98193814381908182a021a0958053a891a850a8918484a1a381a0818031
private theorem box17503_15_gram1502_checked : box17503_15_gram1502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1500_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1502_run (by decide +kernel)

def box17503_15_gram1500 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a090844081a251904184a051a8408184a0 1 8 (117554285930045) box17503_15_gram1501 box17503_15_gram1502
private theorem box17503_15_gram1500_checked : box17503_15_gram1500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1499_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1500_run box17503_15_gram1500_left_eq box17503_15_gram1500_right_eq box17503_15_gram1501_checked box17503_15_gram1502_checked

private def box17503_15_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1499_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940905292a121a0a9809580a2859184908482a0a28582a0a285408184a082a04081a25151a850a884a1a081))).map Grid.toRows)
private def box17503_15_gram1503_run0 : Option (Grid 11) := box17503_15_gram1503_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1503_run0_eq : (box17503_15_gram1499_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940905292a121a0a9809580a2859184908482a0a28582a0a285408184a082a04081a25151a850a884a1a081)) = box17503_15_gram1503_run0 := by decide +kernel

private def box17503_15_gram1503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1503_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940905292a121a0a9809580a2859184908482a0a28582a0a2854081))).map Grid.toRows)
private def box17503_15_gram1503_run8 : Option (Grid 11) := box17503_15_gram1503_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1503_run8_eq : (box17503_15_gram1503_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940905292a121a0a9809580a2859184908482a0a28582a0a2854081)) = box17503_15_gram1503_run8 := by decide +kernel

private def box17503_15_gram1503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1503_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940905292a121a0a9809580))).map Grid.toRows)
private def box17503_15_gram1503_run16 : Option (Grid 11) := box17503_15_gram1503_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1503_run16_eq : (box17503_15_gram1503_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a940905292a121a0a9809580)) = box17503_15_gram1503_run16 := by decide +kernel

private def box17503_15_gram1503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1503_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_15_gram1503_run24 : Option (Grid 11) := box17503_15_gram1503_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1503_run24_eq : (box17503_15_gram1503_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_15_gram1503_run24 := by decide +kernel

private theorem box17503_15_gram1503_run : box17503_15_gram1499_right.bind (run row17503Orientation.signs 26 0x809490a2905292a1a940905292a121a0a9809580a2859184908482a0a28582a0a285408184a082a04081a25151a850a884a1a081) = box17503_15_gram1503_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a1a940905292a121a0a9809580a2859184908482a0a28582a0a285408184a082a04081a25151a850a884a1a081 box17503_15_gram1503_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1a940905292a121a0a9809580a2859184908482a0a28582a0a2854081 box17503_15_gram1503_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1a940905292a121a0a9809580 box17503_15_gram1503_run16_eq (box17503_15_gram1503_run24_eq)))

def box17503_15_gram1503 : Tree 11 := .close 26 0x809490a2905292a1a940905292a121a0a9809580a2859184908482a0a28582a0a285408184a082a04081a25151a850a884a1a081
private theorem box17503_15_gram1503_checked : box17503_15_gram1503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1499_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1503_run (by decide +kernel)

def box17503_15_gram1499 : Tree 11 := .split 4 0x904191a484a1a041 8 10 (-90587810997658) box17503_15_gram1500 box17503_15_gram1503
private theorem box17503_15_gram1499_checked : box17503_15_gram1499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1495_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1499_run box17503_15_gram1499_left_eq box17503_15_gram1499_right_eq box17503_15_gram1500_checked box17503_15_gram1503_checked

def box17503_15_gram1495 : Tree 11 := .split 5 0xa081a041408184a18031 1 10 (139702372770378) box17503_15_gram1496 box17503_15_gram1499
private theorem box17503_15_gram1495_checked : box17503_15_gram1495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1494_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1495_run box17503_15_gram1495_left_eq box17503_15_gram1495_right_eq box17503_15_gram1496_checked box17503_15_gram1499_checked

private def box17503_15_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1494_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram1504_run0 : Option (Grid 11) := box17503_15_gram1504_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1504_run0_eq : (box17503_15_gram1494_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram1504_run0 := by decide +kernel

private theorem box17503_15_gram1504_run : box17503_15_gram1494_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram1504_run0 :=
  box17503_15_gram1504_run0_eq

private def box17503_15_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1504_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1504_left : Option (Grid 11) := box17503_15_gram1504_leftRows.map Grid.ofRows
private theorem box17503_15_gram1504_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1504_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1504_left := by decide +kernel

private def box17503_15_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1504_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1504_right : Option (Grid 11) := box17503_15_gram1504_rightRows.map Grid.ofRows
private theorem box17503_15_gram1504_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1504_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1504_right := by decide +kernel

private def box17503_15_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1504_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_15_gram1505_run0 : Option (Grid 11) := box17503_15_gram1505_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1505_run0_eq : (box17503_15_gram1504_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_15_gram1505_run0 := by decide +kernel

private theorem box17503_15_gram1505_run : box17503_15_gram1504_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_15_gram1505_run0 :=
  box17503_15_gram1505_run0_eq

private def box17503_15_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1505_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1505_left : Option (Grid 11) := box17503_15_gram1505_leftRows.map Grid.ofRows
private theorem box17503_15_gram1505_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1505_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1505_left := by decide +kernel

private def box17503_15_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1505_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1505_right : Option (Grid 11) := box17503_15_gram1505_rightRows.map Grid.ofRows
private theorem box17503_15_gram1505_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1505_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1505_right := by decide +kernel

private def box17503_15_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1505_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a882a5))).map Grid.toRows)
private def box17503_15_gram1506_run0 : Option (Grid 11) := box17503_15_gram1506_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1506_run0_eq : (box17503_15_gram1505_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a882a5)) = box17503_15_gram1506_run0 := by decide +kernel

private theorem box17503_15_gram1506_run : box17503_15_gram1505_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a882a5) = box17503_15_gram1506_run0 :=
  box17503_15_gram1506_run0_eq

private def box17503_15_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1506_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1506_left : Option (Grid 11) := box17503_15_gram1506_leftRows.map Grid.ofRows
private theorem box17503_15_gram1506_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1506_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1506_left := by decide +kernel

private def box17503_15_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1506_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1506_right : Option (Grid 11) := box17503_15_gram1506_rightRows.map Grid.ofRows
private theorem box17503_15_gram1506_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1506_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1506_right := by decide +kernel

private def box17503_15_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1506_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram1507_run0 : Option (Grid 11) := box17503_15_gram1507_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1507_run0_eq : (box17503_15_gram1506_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_15_gram1507_run0 := by decide +kernel

private def box17503_15_gram1507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1507_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_15_gram1507_run8 : Option (Grid 11) := box17503_15_gram1507_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1507_run8_eq : (box17503_15_gram1507_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285a943954354a1a981938143814081)) = box17503_15_gram1507_run8 := by decide +kernel

private def box17503_15_gram1507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1507_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1507_run16 : Option (Grid 11) := box17503_15_gram1507_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1507_run16_eq : (box17503_15_gram1507_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a28582a0)) = box17503_15_gram1507_run16 := by decide +kernel

private theorem box17503_15_gram1507_run : box17503_15_gram1506_left.bind (run row17503Orientation.signs 23 0x809490a2905292a121a0a28582a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_15_gram1507_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a121a0a28582a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_15_gram1507_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a0a28582a0a285a943954354a1a981938143814081 box17503_15_gram1507_run8_eq (box17503_15_gram1507_run16_eq))

def box17503_15_gram1507 : Tree 11 := .close 23 0x809490a2905292a121a0a28582a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_15_gram1507_checked : box17503_15_gram1507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1506_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1507_run (by decide +kernel)

private def box17503_15_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1506_right.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram1508_run0 : Option (Grid 11) := box17503_15_gram1508_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1508_run0_eq : (box17503_15_gram1506_right.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031)) = box17503_15_gram1508_run0 := by decide +kernel

private def box17503_15_gram1508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1508_run0.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285a943954354a193814381908182a053a8))).map Grid.toRows)
private def box17503_15_gram1508_run8 : Option (Grid 11) := box17503_15_gram1508_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1508_run8_eq : (box17503_15_gram1508_run0.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285a943954354a193814381908182a053a8)) = box17503_15_gram1508_run8 := by decide +kernel

private def box17503_15_gram1508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1508_run8.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram1508_run16 : Option (Grid 11) := box17503_15_gram1508_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1508_run16_eq : (box17503_15_gram1508_run8.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285)) = box17503_15_gram1508_run16 := by decide +kernel

private def box17503_15_gram1508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1508_run16.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180))).map Grid.toRows)
private def box17503_15_gram1508_run24 : Option (Grid 11) := box17503_15_gram1508_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1508_run24_eq : (box17503_15_gram1508_run16.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180)) = box17503_15_gram1508_run24 := by decide +kernel

private def box17503_15_gram1508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1508_run24.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a941))).map Grid.toRows)
private def box17503_15_gram1508_run32 : Option (Grid 11) := box17503_15_gram1508_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1508_run32_eq : (box17503_15_gram1508_run24.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a941)) = box17503_15_gram1508_run32 := by decide +kernel

private def box17503_15_gram1508_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1508_run32.bind (run row17503Orientation.signs 3 0x905292a1a941))).map Grid.toRows)
private def box17503_15_gram1508_run40 : Option (Grid 11) := box17503_15_gram1508_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1508_run40_eq : (box17503_15_gram1508_run32.bind (run row17503Orientation.signs 3 0x905292a1a941)) = box17503_15_gram1508_run40 := by decide +kernel

private theorem box17503_15_gram1508_run : box17503_15_gram1506_right.bind (run row17503Orientation.signs 43 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031) = box17503_15_gram1508_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031 box17503_15_gram1508_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285a943954354a193814381908182a053a8 box17503_15_gram1508_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285 box17503_15_gram1508_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180 box17503_15_gram1508_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a9419180905292a1a9419180905292a1a941 box17503_15_gram1508_run32_eq (box17503_15_gram1508_run40_eq)))))

private def box17503_15_gram1508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1508_run40 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1508_left : Option (Grid 11) := box17503_15_gram1508_leftRows.map Grid.ofRows
private theorem box17503_15_gram1508_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1508_run40 0 0 1 10 (133563052548788) false = box17503_15_gram1508_left := by decide +kernel

private def box17503_15_gram1508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1508_run40 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1508_right : Option (Grid 11) := box17503_15_gram1508_rightRows.map Grid.ofRows
private theorem box17503_15_gram1508_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1508_run40 0 0 1 10 (133563052548788) true = box17503_15_gram1508_right := by decide +kernel

private def box17503_15_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1508_left.bind (run row17503Orientation.signs 8 0x809490a284a192a140a1a081a9419180))).map Grid.toRows)
private def box17503_15_gram1509_run0 : Option (Grid 11) := box17503_15_gram1509_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1509_run0_eq : (box17503_15_gram1508_left.bind (run row17503Orientation.signs 8 0x809490a284a192a140a1a081a9419180)) = box17503_15_gram1509_run0 := by decide +kernel

private theorem box17503_15_gram1509_run : box17503_15_gram1508_left.bind (run row17503Orientation.signs 8 0x809490a284a192a140a1a081a9419180) = box17503_15_gram1509_run0 :=
  box17503_15_gram1509_run0_eq

def box17503_15_gram1509 : Tree 11 := .close 8 0x809490a284a192a140a1a081a9419180
private theorem box17503_15_gram1509_checked : box17503_15_gram1509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1508_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1509_run (by decide +kernel)

private def box17503_15_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1508_right.bind (run row17503Orientation.signs 8 0x409890a2905284a192a140a1a081a9419180))).map Grid.toRows)
private def box17503_15_gram1510_run0 : Option (Grid 11) := box17503_15_gram1510_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1510_run0_eq : (box17503_15_gram1508_right.bind (run row17503Orientation.signs 8 0x409890a2905284a192a140a1a081a9419180)) = box17503_15_gram1510_run0 := by decide +kernel

private def box17503_15_gram1510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1510_run0.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_15_gram1510_run8 : Option (Grid 11) := box17503_15_gram1510_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1510_run8_eq : (box17503_15_gram1510_run0.bind (run row17503Orientation.signs 1 0x4098)) = box17503_15_gram1510_run8 := by decide +kernel

private theorem box17503_15_gram1510_run : box17503_15_gram1508_right.bind (run row17503Orientation.signs 9 0x409890a2905284a192a140a1a081a9419180) = box17503_15_gram1510_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x409890a2905284a192a140a1a081a9419180 box17503_15_gram1510_run0_eq (box17503_15_gram1510_run8_eq)

def box17503_15_gram1510 : Tree 11 := .close 9 0x409890a2905284a192a140a1a081a9419180
private theorem box17503_15_gram1510_checked : box17503_15_gram1510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1508_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1510_run (by decide +kernel)

def box17503_15_gram1508 : Tree 11 := .split 43 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a19180905292a121a09180a285905292a182a021a0a28582a0a285a943954354a193814381908182a053a891a850a884a190a1a981a381a0818031 1 10 (133563052548788) box17503_15_gram1509 box17503_15_gram1510
private theorem box17503_15_gram1508_checked : box17503_15_gram1508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1506_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1508_run box17503_15_gram1508_left_eq box17503_15_gram1508_right_eq box17503_15_gram1509_checked box17503_15_gram1510_checked

def box17503_15_gram1506 : Tree 11 := .split 6 0x90319381a25191a851a882a5 1 8 (141423225660397) box17503_15_gram1507 box17503_15_gram1508
private theorem box17503_15_gram1506_checked : box17503_15_gram1506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1505_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1506_run box17503_15_gram1506_left_eq box17503_15_gram1506_right_eq box17503_15_gram1507_checked box17503_15_gram1508_checked

private def box17503_15_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1505_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_15_gram1511_run0 : Option (Grid 11) := box17503_15_gram1511_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1511_run0_eq : (box17503_15_gram1505_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081)) = box17503_15_gram1511_run0 := by decide +kernel

private def box17503_15_gram1511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1511_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1511_run8 : Option (Grid 11) := box17503_15_gram1511_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1511_run8_eq : (box17503_15_gram1511_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram1511_run8 := by decide +kernel

private def box17503_15_gram1511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1511_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1511_run16 : Option (Grid 11) := box17503_15_gram1511_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1511_run16_eq : (box17503_15_gram1511_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram1511_run16 := by decide +kernel

private theorem box17503_15_gram1511_run : box17503_15_gram1505_right.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081) = box17503_15_gram1511_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081 box17503_15_gram1511_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_15_gram1511_run8_eq (box17503_15_gram1511_run16_eq))

private def box17503_15_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1511_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1511_left : Option (Grid 11) := box17503_15_gram1511_leftRows.map Grid.ofRows
private theorem box17503_15_gram1511_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1511_run16 0 0 1 8 (141423225660397) false = box17503_15_gram1511_left := by decide +kernel

private def box17503_15_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1511_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1511_right : Option (Grid 11) := box17503_15_gram1511_rightRows.map Grid.ofRows
private theorem box17503_15_gram1511_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1511_run16 0 0 1 8 (141423225660397) true = box17503_15_gram1511_right := by decide +kernel

private def box17503_15_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1511_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a28591a2905292a1a98182a021a0958050a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_15_gram1512_run0 : Option (Grid 11) := box17503_15_gram1512_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1512_run0_eq : (box17503_15_gram1511_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a28591a2905292a1a98182a021a0958050a89184908484a1a08140818031)) = box17503_15_gram1512_run0 := by decide +kernel

private def box17503_15_gram1512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1512_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a28591a2905292a1a98182a021a0))).map Grid.toRows)
private def box17503_15_gram1512_run8 : Option (Grid 11) := box17503_15_gram1512_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1512_run8_eq : (box17503_15_gram1512_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a28591a2905292a1a98182a021a0)) = box17503_15_gram1512_run8 := by decide +kernel

private def box17503_15_gram1512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1512_run8.bind (run row17503Orientation.signs 5 0xa092905292a19081a941))).map Grid.toRows)
private def box17503_15_gram1512_run16 : Option (Grid 11) := box17503_15_gram1512_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1512_run16_eq : (box17503_15_gram1512_run8.bind (run row17503Orientation.signs 5 0xa092905292a19081a941)) = box17503_15_gram1512_run16 := by decide +kernel

private theorem box17503_15_gram1512_run : box17503_15_gram1511_left.bind (run row17503Orientation.signs 21 0xa092905292a19081a9419180a28591a2905292a1a98182a021a0958050a89184908484a1a08140818031) = box17503_15_gram1512_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa092905292a19081a9419180a28591a2905292a1a98182a021a0958050a89184908484a1a08140818031 box17503_15_gram1512_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa092905292a19081a9419180a28591a2905292a1a98182a021a0 box17503_15_gram1512_run8_eq (box17503_15_gram1512_run16_eq))

def box17503_15_gram1512 : Tree 11 := .close 21 0xa092905292a19081a9419180a28591a2905292a1a98182a021a0958050a89184908484a1a08140818031
private theorem box17503_15_gram1512_checked : box17503_15_gram1512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1511_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1512_run (by decide +kernel)

private def box17503_15_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1511_right.bind (run row17503Orientation.signs 8 0x809490a292a1a940905292a121a0a285a943954354a1a98193814381408182a053a891a850a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_15_gram1513_run0 : Option (Grid 11) := box17503_15_gram1513_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1513_run0_eq : (box17503_15_gram1511_right.bind (run row17503Orientation.signs 8 0x809490a292a1a940905292a121a0a285a943954354a1a98193814381408182a053a891a850a89184908484a1a381a08140818031)) = box17503_15_gram1513_run0 := by decide +kernel

private def box17503_15_gram1513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1513_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a940905292a121a0a285a943954354a1a98193814381408182a053a891a8))).map Grid.toRows)
private def box17503_15_gram1513_run8 : Option (Grid 11) := box17503_15_gram1513_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1513_run8_eq : (box17503_15_gram1513_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a940905292a121a0a285a943954354a1a98193814381408182a053a891a8)) = box17503_15_gram1513_run8 := by decide +kernel

private def box17503_15_gram1513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1513_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a940905292a121a0a285a9439543))).map Grid.toRows)
private def box17503_15_gram1513_run16 : Option (Grid 11) := box17503_15_gram1513_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1513_run16_eq : (box17503_15_gram1513_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a940905292a121a0a285a9439543)) = box17503_15_gram1513_run16 := by decide +kernel

private def box17503_15_gram1513_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1513_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_15_gram1513_run24 : Option (Grid 11) := box17503_15_gram1513_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1513_run24_eq : (box17503_15_gram1513_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_15_gram1513_run24 := by decide +kernel

private theorem box17503_15_gram1513_run : box17503_15_gram1511_right.bind (run row17503Orientation.signs 26 0x809490a292a1a940905292a121a0a285a943954354a1a98193814381408182a053a891a850a89184908484a1a381a08140818031) = box17503_15_gram1513_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a292a1a940905292a121a0a285a943954354a1a98193814381408182a053a891a850a89184908484a1a381a08140818031 box17503_15_gram1513_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a292a1a940905292a121a0a285a943954354a1a98193814381408182a053a891a8 box17503_15_gram1513_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a292a1a940905292a121a0a285a9439543 box17503_15_gram1513_run16_eq (box17503_15_gram1513_run24_eq)))

def box17503_15_gram1513 : Tree 11 := .close 26 0x809490a292a1a940905292a121a0a285a943954354a1a98193814381408182a053a891a850a89184908484a1a381a08140818031
private theorem box17503_15_gram1513_checked : box17503_15_gram1513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1511_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1513_run (by decide +kernel)

def box17503_15_gram1511 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081 1 8 (141423225660397) box17503_15_gram1512 box17503_15_gram1513
private theorem box17503_15_gram1511_checked : box17503_15_gram1511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1505_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1511_run box17503_15_gram1511_left_eq box17503_15_gram1511_right_eq box17503_15_gram1512_checked box17503_15_gram1513_checked

def box17503_15_gram1505 : Tree 11 := .split 1 0xa031 8 10 (-90587810997658) box17503_15_gram1506 box17503_15_gram1511
private theorem box17503_15_gram1505_checked : box17503_15_gram1505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1504_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1505_run box17503_15_gram1505_left_eq box17503_15_gram1505_right_eq box17503_15_gram1506_checked box17503_15_gram1511_checked

private def box17503_15_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1504_right.bind (run row17503Orientation.signs 3 0x91a451a4a031))).map Grid.toRows)
private def box17503_15_gram1514_run0 : Option (Grid 11) := box17503_15_gram1514_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1514_run0_eq : (box17503_15_gram1504_right.bind (run row17503Orientation.signs 3 0x91a451a4a031)) = box17503_15_gram1514_run0 := by decide +kernel

private theorem box17503_15_gram1514_run : box17503_15_gram1504_right.bind (run row17503Orientation.signs 3 0x91a451a4a031) = box17503_15_gram1514_run0 :=
  box17503_15_gram1514_run0_eq

private def box17503_15_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1514_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1514_left : Option (Grid 11) := box17503_15_gram1514_leftRows.map Grid.ofRows
private theorem box17503_15_gram1514_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1514_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1514_left := by decide +kernel

private def box17503_15_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1514_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1514_right : Option (Grid 11) := box17503_15_gram1514_rightRows.map Grid.ofRows
private theorem box17503_15_gram1514_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1514_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1514_right := by decide +kernel

private def box17503_15_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1514_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_15_gram1515_run0 : Option (Grid 11) := box17503_15_gram1515_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1515_run0_eq : (box17503_15_gram1514_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_15_gram1515_run0 := by decide +kernel

private theorem box17503_15_gram1515_run : box17503_15_gram1514_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_15_gram1515_run0 :=
  box17503_15_gram1515_run0_eq

private def box17503_15_gram1515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1515_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1515_left : Option (Grid 11) := box17503_15_gram1515_leftRows.map Grid.ofRows
private theorem box17503_15_gram1515_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1515_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1515_left := by decide +kernel

private def box17503_15_gram1515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1515_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1515_right : Option (Grid 11) := box17503_15_gram1515_rightRows.map Grid.ofRows
private theorem box17503_15_gram1515_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1515_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1515_right := by decide +kernel

private def box17503_15_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1515_left.bind (run row17503Orientation.signs 8 0x409890a2905292a14081a9419180905292a1908121a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram1516_run0 : Option (Grid 11) := box17503_15_gram1516_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1516_run0_eq : (box17503_15_gram1515_left.bind (run row17503Orientation.signs 8 0x409890a2905292a14081a9419180905292a1908121a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a981a381a0818031)) = box17503_15_gram1516_run0 := by decide +kernel

private def box17503_15_gram1516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1516_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a14081a9419180905292a1908121a0a28582a0a28582a0a943954354a14381a251))).map Grid.toRows)
private def box17503_15_gram1516_run8 : Option (Grid 11) := box17503_15_gram1516_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1516_run8_eq : (box17503_15_gram1516_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a14081a9419180905292a1908121a0a28582a0a28582a0a943954354a14381a251)) = box17503_15_gram1516_run8 := by decide +kernel

private def box17503_15_gram1516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1516_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a14081a9419180905292a1908121a0a285))).map Grid.toRows)
private def box17503_15_gram1516_run16 : Option (Grid 11) := box17503_15_gram1516_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1516_run16_eq : (box17503_15_gram1516_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a14081a9419180905292a1908121a0a285)) = box17503_15_gram1516_run16 := by decide +kernel

private def box17503_15_gram1516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1516_run16.bind (run row17503Orientation.signs 4 0x409890a2905292a1))).map Grid.toRows)
private def box17503_15_gram1516_run24 : Option (Grid 11) := box17503_15_gram1516_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1516_run24_eq : (box17503_15_gram1516_run16.bind (run row17503Orientation.signs 4 0x409890a2905292a1)) = box17503_15_gram1516_run24 := by decide +kernel

private theorem box17503_15_gram1516_run : box17503_15_gram1515_left.bind (run row17503Orientation.signs 28 0x409890a2905292a14081a9419180905292a1908121a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a981a381a0818031) = box17503_15_gram1516_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x409890a2905292a14081a9419180905292a1908121a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a981a381a0818031 box17503_15_gram1516_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x409890a2905292a14081a9419180905292a1908121a0a28582a0a28582a0a943954354a14381a251 box17503_15_gram1516_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x409890a2905292a14081a9419180905292a1908121a0a285 box17503_15_gram1516_run16_eq (box17503_15_gram1516_run24_eq)))

def box17503_15_gram1516 : Tree 11 := .close 28 0x409890a2905292a14081a9419180905292a1908121a0a28582a0a28582a0a943954354a14381a25153a851a850a884a1a981a381a0818031
private theorem box17503_15_gram1516_checked : box17503_15_gram1516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1515_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1516_run (by decide +kernel)

private def box17503_15_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1515_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09543605254a1938143819081a251a941215053a891a851a850a8a381a0818031))).map Grid.toRows)
private def box17503_15_gram1517_run0 : Option (Grid 11) := box17503_15_gram1517_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1517_run0_eq : (box17503_15_gram1515_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09543605254a1938143819081a251a941215053a891a851a850a8a381a0818031)) = box17503_15_gram1517_run0 := by decide +kernel

private def box17503_15_gram1517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1517_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09543605254a1938143819081a251a941))).map Grid.toRows)
private def box17503_15_gram1517_run8 : Option (Grid 11) := box17503_15_gram1517_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1517_run8_eq : (box17503_15_gram1517_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09543605254a1938143819081a251a941)) = box17503_15_gram1517_run8 := by decide +kernel

private def box17503_15_gram1517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1517_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1517_run16 : Option (Grid 11) := box17503_15_gram1517_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1517_run16_eq : (box17503_15_gram1517_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram1517_run16 := by decide +kernel

private theorem box17503_15_gram1517_run : box17503_15_gram1515_right.bind (run row17503Orientation.signs 20 0xa28582a0a28582a09543605254a1938143819081a251a941215053a891a851a850a8a381a0818031) = box17503_15_gram1517_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a09543605254a1938143819081a251a941215053a891a851a850a8a381a0818031 box17503_15_gram1517_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a09543605254a1938143819081a251a941 box17503_15_gram1517_run8_eq (box17503_15_gram1517_run16_eq))

private def box17503_15_gram1517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1517_run16 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1517_left : Option (Grid 11) := box17503_15_gram1517_leftRows.map Grid.ofRows
private theorem box17503_15_gram1517_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1517_run16 0 0 1 10 (145841692991968) false = box17503_15_gram1517_left := by decide +kernel

private def box17503_15_gram1517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1517_run16 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1517_right : Option (Grid 11) := box17503_15_gram1517_rightRows.map Grid.ofRows
private theorem box17503_15_gram1517_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1517_run16 0 0 1 10 (145841692991968) true = box17503_15_gram1517_right := by decide +kernel

private def box17503_15_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1517_left.bind (run row17503Orientation.signs 8 0x809490a240a1a941a0419140409890a2905292a1a9419180905292a121a0a285a943438182a084a140a1a081))).map Grid.toRows)
private def box17503_15_gram1518_run0 : Option (Grid 11) := box17503_15_gram1518_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1518_run0_eq : (box17503_15_gram1517_left.bind (run row17503Orientation.signs 8 0x809490a240a1a941a0419140409890a2905292a1a9419180905292a121a0a285a943438182a084a140a1a081)) = box17503_15_gram1518_run0 := by decide +kernel

private def box17503_15_gram1518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1518_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a941a0419140409890a2905292a1a9419180905292a1))).map Grid.toRows)
private def box17503_15_gram1518_run8 : Option (Grid 11) := box17503_15_gram1518_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1518_run8_eq : (box17503_15_gram1518_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a941a0419140409890a2905292a1a9419180905292a1)) = box17503_15_gram1518_run8 := by decide +kernel

private def box17503_15_gram1518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1518_run8.bind (run row17503Orientation.signs 6 0x809490a240a1a941a0419140))).map Grid.toRows)
private def box17503_15_gram1518_run16 : Option (Grid 11) := box17503_15_gram1518_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1518_run16_eq : (box17503_15_gram1518_run8.bind (run row17503Orientation.signs 6 0x809490a240a1a941a0419140)) = box17503_15_gram1518_run16 := by decide +kernel

private theorem box17503_15_gram1518_run : box17503_15_gram1517_left.bind (run row17503Orientation.signs 22 0x809490a240a1a941a0419140409890a2905292a1a9419180905292a121a0a285a943438182a084a140a1a081) = box17503_15_gram1518_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a240a1a941a0419140409890a2905292a1a9419180905292a121a0a285a943438182a084a140a1a081 box17503_15_gram1518_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a240a1a941a0419140409890a2905292a1a9419180905292a1 box17503_15_gram1518_run8_eq (box17503_15_gram1518_run16_eq))

def box17503_15_gram1518 : Tree 11 := .close 22 0x809490a240a1a941a0419140409890a2905292a1a9419180905292a121a0a285a943438182a084a140a1a081
private theorem box17503_15_gram1518_checked : box17503_15_gram1518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1517_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1518_run (by decide +kernel)

private def box17503_15_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1517_right.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a193814381a371425182a021a0648091a851a850a886a791a4718387a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram1519_run0 : Option (Grid 11) := box17503_15_gram1519_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1519_run0_eq : (box17503_15_gram1517_right.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a193814381a371425182a021a0648091a851a850a886a791a4718387a184a140a1a081)) = box17503_15_gram1519_run0 := by decide +kernel

private def box17503_15_gram1519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1519_run0.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a193814381a371425182a021a0648091a851a8))).map Grid.toRows)
private def box17503_15_gram1519_run8 : Option (Grid 11) := box17503_15_gram1519_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1519_run8_eq : (box17503_15_gram1519_run0.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a193814381a371425182a021a0648091a851a8)) = box17503_15_gram1519_run8 := by decide +kernel

private def box17503_15_gram1519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1519_run8.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a19381))).map Grid.toRows)
private def box17503_15_gram1519_run16 : Option (Grid 11) := box17503_15_gram1519_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1519_run16_eq : (box17503_15_gram1519_run8.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a19381)) = box17503_15_gram1519_run16 := by decide +kernel

private def box17503_15_gram1519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1519_run16.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a4))).map Grid.toRows)
private def box17503_15_gram1519_run24 : Option (Grid 11) := box17503_15_gram1519_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1519_run24_eq : (box17503_15_gram1519_run16.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a4)) = box17503_15_gram1519_run24 := by decide +kernel

private def box17503_15_gram1519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1519_run24.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a0))).map Grid.toRows)
private def box17503_15_gram1519_run32 : Option (Grid 11) := box17503_15_gram1519_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1519_run32_eq : (box17503_15_gram1519_run24.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a0)) = box17503_15_gram1519_run32 := by decide +kernel

private def box17503_15_gram1519_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1519_run32.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296))).map Grid.toRows)
private def box17503_15_gram1519_run40 : Option (Grid 11) := box17503_15_gram1519_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1519_run40_eq : (box17503_15_gram1519_run32.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296)) = box17503_15_gram1519_run40 := by decide +kernel

private def box17503_15_gram1519_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1519_run40.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a1938190818671))).map Grid.toRows)
private def box17503_15_gram1519_run48 : Option (Grid 11) := box17503_15_gram1519_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1519_run48_eq : (box17503_15_gram1519_run40.bind (run row17503Orientation.signs 8 0x806440936492609290626052504292a142a1938190818671)) = box17503_15_gram1519_run48 := by decide +kernel

private def box17503_15_gram1519_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1519_run48.bind (run row17503Orientation.signs 4 0x8064409364926092))).map Grid.toRows)
private def box17503_15_gram1519_run56 : Option (Grid 11) := box17503_15_gram1519_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1519_run56_eq : (box17503_15_gram1519_run48.bind (run row17503Orientation.signs 4 0x8064409364926092)) = box17503_15_gram1519_run56 := by decide +kernel

private theorem box17503_15_gram1519_run : box17503_15_gram1517_right.bind (run row17503Orientation.signs 60 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a193814381a371425182a021a0648091a851a850a886a791a4718387a184a140a1a081) = box17503_15_gram1519_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a193814381a371425182a021a0648091a851a850a886a791a4718387a184a140a1a081 box17503_15_gram1519_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a193814381a371425182a021a0648091a851a8 box17503_15_gram1519_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a19381 box17503_15_gram1519_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a4 box17503_15_gram1519_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a0 box17503_15_gram1519_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296 box17503_15_gram1519_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x806440936492609290626052504292a142a1938190818671 box17503_15_gram1519_run48_eq (box17503_15_gram1519_run56_eq)))))))

def box17503_15_gram1519 : Tree 11 := .close 60 0x806440936492609290626052504292a142a19381908186716571a271726164802130612032a94296a28561946084718360528671657121a06480824032406120429687a5a28591a46194a943605275a154a192a142a193814381a371425182a021a0648091a851a850a886a791a4718387a184a140a1a081
private theorem box17503_15_gram1519_checked : box17503_15_gram1519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1517_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1519_run (by decide +kernel)

def box17503_15_gram1517 : Tree 11 := .split 20 0xa28582a0a28582a09543605254a1938143819081a251a941215053a891a851a850a8a381a0818031 1 10 (145841692991968) box17503_15_gram1518 box17503_15_gram1519
private theorem box17503_15_gram1517_checked : box17503_15_gram1517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1515_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1517_run box17503_15_gram1517_left_eq box17503_15_gram1517_right_eq box17503_15_gram1518_checked box17503_15_gram1519_checked

def box17503_15_gram1515 : Tree 11 := .split 3 0x9031938191a8 1 8 (141423225660397) box17503_15_gram1516 box17503_15_gram1517
private theorem box17503_15_gram1515_checked : box17503_15_gram1515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1514_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1515_run box17503_15_gram1515_left_eq box17503_15_gram1515_right_eq box17503_15_gram1516_checked box17503_15_gram1517_checked

private def box17503_15_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1514_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_15_gram1520_run0 : Option (Grid 11) := box17503_15_gram1520_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1520_run0_eq : (box17503_15_gram1514_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_15_gram1520_run0 := by decide +kernel

private theorem box17503_15_gram1520_run : box17503_15_gram1514_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_15_gram1520_run0 :=
  box17503_15_gram1520_run0_eq

private def box17503_15_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1520_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1520_left : Option (Grid 11) := box17503_15_gram1520_leftRows.map Grid.ofRows
private theorem box17503_15_gram1520_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1520_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1520_left := by decide +kernel

private def box17503_15_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1520_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1520_right : Option (Grid 11) := box17503_15_gram1520_rightRows.map Grid.ofRows
private theorem box17503_15_gram1520_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1520_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1520_right := by decide +kernel

private def box17503_15_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1520_left.bind (run row17503Orientation.signs 8 0x809490a292a1a9419180905292a121a0a28582a0a285a943954354a1a981938143819081408182a053a850a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_15_gram1521_run0 : Option (Grid 11) := box17503_15_gram1521_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1521_run0_eq : (box17503_15_gram1520_left.bind (run row17503Orientation.signs 8 0x809490a292a1a9419180905292a121a0a28582a0a285a943954354a1a981938143819081408182a053a850a89184908484a1a381a08140818031)) = box17503_15_gram1521_run0 := by decide +kernel

private def box17503_15_gram1521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1521_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a9419180905292a121a0a28582a0a285a943954354a1a981938143819081408182a053a8))).map Grid.toRows)
private def box17503_15_gram1521_run8 : Option (Grid 11) := box17503_15_gram1521_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1521_run8_eq : (box17503_15_gram1521_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a9419180905292a121a0a28582a0a285a943954354a1a981938143819081408182a053a8)) = box17503_15_gram1521_run8 := by decide +kernel

private def box17503_15_gram1521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1521_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a9419180905292a121a0a28582a0a285a9439543))).map Grid.toRows)
private def box17503_15_gram1521_run16 : Option (Grid 11) := box17503_15_gram1521_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1521_run16_eq : (box17503_15_gram1521_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a9419180905292a121a0a28582a0a285a9439543)) = box17503_15_gram1521_run16 := by decide +kernel

private def box17503_15_gram1521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1521_run16.bind (run row17503Orientation.signs 5 0x809490a292a1a9419180))).map Grid.toRows)
private def box17503_15_gram1521_run24 : Option (Grid 11) := box17503_15_gram1521_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1521_run24_eq : (box17503_15_gram1521_run16.bind (run row17503Orientation.signs 5 0x809490a292a1a9419180)) = box17503_15_gram1521_run24 := by decide +kernel

private theorem box17503_15_gram1521_run : box17503_15_gram1520_left.bind (run row17503Orientation.signs 29 0x809490a292a1a9419180905292a121a0a28582a0a285a943954354a1a981938143819081408182a053a850a89184908484a1a381a08140818031) = box17503_15_gram1521_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490a292a1a9419180905292a121a0a28582a0a285a943954354a1a981938143819081408182a053a850a89184908484a1a381a08140818031 box17503_15_gram1521_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a292a1a9419180905292a121a0a28582a0a285a943954354a1a981938143819081408182a053a8 box17503_15_gram1521_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a292a1a9419180905292a121a0a28582a0a285a9439543 box17503_15_gram1521_run16_eq (box17503_15_gram1521_run24_eq)))

def box17503_15_gram1521 : Tree 11 := .close 29 0x809490a292a1a9419180905292a121a0a28582a0a285a943954354a1a981938143819081408182a053a850a89184908484a1a381a08140818031
private theorem box17503_15_gram1521_checked : box17503_15_gram1521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1520_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1521_run (by decide +kernel)

private def box17503_15_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1520_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a943954354a193814381a25153a891a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram1522_run0 : Option (Grid 11) := box17503_15_gram1522_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1522_run0_eq : (box17503_15_gram1520_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a943954354a193814381a25153a891a851a850a884a1a981a381a0818031)) = box17503_15_gram1522_run0 := by decide +kernel

private def box17503_15_gram1522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1522_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a943954354a193814381a25153a8))).map Grid.toRows)
private def box17503_15_gram1522_run8 : Option (Grid 11) := box17503_15_gram1522_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1522_run8_eq : (box17503_15_gram1522_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a943954354a193814381a25153a8)) = box17503_15_gram1522_run8 := by decide +kernel

private def box17503_15_gram1522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1522_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_15_gram1522_run16 : Option (Grid 11) := box17503_15_gram1522_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1522_run16_eq : (box17503_15_gram1522_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_15_gram1522_run16 := by decide +kernel

private theorem box17503_15_gram1522_run : box17503_15_gram1520_right.bind (run row17503Orientation.signs 19 0xa28582a0a28582a0a943954354a193814381a25153a891a851a850a884a1a981a381a0818031) = box17503_15_gram1522_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a943954354a193814381a25153a891a851a850a884a1a981a381a0818031 box17503_15_gram1522_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a943954354a193814381a25153a8 box17503_15_gram1522_run8_eq (box17503_15_gram1522_run16_eq))

private def box17503_15_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1522_run16 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1522_left : Option (Grid 11) := box17503_15_gram1522_leftRows.map Grid.ofRows
private theorem box17503_15_gram1522_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1522_run16 0 0 1 10 (145841692991968) false = box17503_15_gram1522_left := by decide +kernel

private def box17503_15_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1522_run16 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1522_right : Option (Grid 11) := box17503_15_gram1522_rightRows.map Grid.ofRows
private theorem box17503_15_gram1522_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1522_run16 0 0 1 10 (145841692991968) true = box17503_15_gram1522_right := by decide +kernel

private def box17503_15_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1522_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a14081a941918091849084905284a192a140a121a0))).map Grid.toRows)
private def box17503_15_gram1523_run0 : Option (Grid 11) := box17503_15_gram1523_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1523_run0_eq : (box17503_15_gram1522_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a14081a941918091849084905284a192a140a121a0)) = box17503_15_gram1523_run0 := by decide +kernel

private def box17503_15_gram1523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1523_run0.bind (run row17503Orientation.signs 7 0x4098809490a2905292a14081a941))).map Grid.toRows)
private def box17503_15_gram1523_run8 : Option (Grid 11) := box17503_15_gram1523_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1523_run8_eq : (box17503_15_gram1523_run0.bind (run row17503Orientation.signs 7 0x4098809490a2905292a14081a941)) = box17503_15_gram1523_run8 := by decide +kernel

private theorem box17503_15_gram1523_run : box17503_15_gram1522_left.bind (run row17503Orientation.signs 15 0x4098809490a2905292a14081a941918091849084905284a192a140a121a0) = box17503_15_gram1523_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4098809490a2905292a14081a941918091849084905284a192a140a121a0 box17503_15_gram1523_run0_eq (box17503_15_gram1523_run8_eq)

def box17503_15_gram1523 : Tree 11 := .close 15 0x4098809490a2905292a14081a941918091849084905284a192a140a121a0
private theorem box17503_15_gram1523_checked : box17503_15_gram1523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1522_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1523_run (by decide +kernel)

private def box17503_15_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1522_right.bind (run row17503Orientation.signs 8 0x809490a2a0929081a9419180905292a121a091a49084a94340a1a381a081))).map Grid.toRows)
private def box17503_15_gram1524_run0 : Option (Grid 11) := box17503_15_gram1524_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1524_run0_eq : (box17503_15_gram1522_right.bind (run row17503Orientation.signs 8 0x809490a2a0929081a9419180905292a121a091a49084a94340a1a381a081)) = box17503_15_gram1524_run0 := by decide +kernel

private def box17503_15_gram1524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1524_run0.bind (run row17503Orientation.signs 7 0x809490a2a0929081a94191809052))).map Grid.toRows)
private def box17503_15_gram1524_run8 : Option (Grid 11) := box17503_15_gram1524_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1524_run8_eq : (box17503_15_gram1524_run0.bind (run row17503Orientation.signs 7 0x809490a2a0929081a94191809052)) = box17503_15_gram1524_run8 := by decide +kernel

private theorem box17503_15_gram1524_run : box17503_15_gram1522_right.bind (run row17503Orientation.signs 15 0x809490a2a0929081a9419180905292a121a091a49084a94340a1a381a081) = box17503_15_gram1524_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2a0929081a9419180905292a121a091a49084a94340a1a381a081 box17503_15_gram1524_run0_eq (box17503_15_gram1524_run8_eq)

def box17503_15_gram1524 : Tree 11 := .close 15 0x809490a2a0929081a9419180905292a121a091a49084a94340a1a381a081
private theorem box17503_15_gram1524_checked : box17503_15_gram1524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1522_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1524_run (by decide +kernel)

def box17503_15_gram1522 : Tree 11 := .split 19 0xa28582a0a28582a0a943954354a193814381a25153a891a851a850a884a1a981a381a0818031 1 10 (145841692991968) box17503_15_gram1523 box17503_15_gram1524
private theorem box17503_15_gram1522_checked : box17503_15_gram1522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1520_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1522_run box17503_15_gram1522_left_eq box17503_15_gram1522_right_eq box17503_15_gram1523_checked box17503_15_gram1524_checked

def box17503_15_gram1520 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (141423225660397) box17503_15_gram1521 box17503_15_gram1522
private theorem box17503_15_gram1520_checked : box17503_15_gram1520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1514_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1520_run box17503_15_gram1520_left_eq box17503_15_gram1520_right_eq box17503_15_gram1521_checked box17503_15_gram1522_checked

def box17503_15_gram1514 : Tree 11 := .split 3 0x91a451a4a031 8 10 (-90587810997658) box17503_15_gram1515 box17503_15_gram1520
private theorem box17503_15_gram1514_checked : box17503_15_gram1514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1504_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1514_run box17503_15_gram1514_left_eq box17503_15_gram1514_right_eq box17503_15_gram1515_checked box17503_15_gram1520_checked

def box17503_15_gram1504 : Tree 11 := .split 1 0x8031 1 10 (139702372770378) box17503_15_gram1505 box17503_15_gram1514
private theorem box17503_15_gram1504_checked : box17503_15_gram1504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1494_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1504_run box17503_15_gram1504_left_eq box17503_15_gram1504_right_eq box17503_15_gram1505_checked box17503_15_gram1514_checked

def box17503_15_gram1494 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram1495 box17503_15_gram1504
theorem box17503_15_gram1494_checked : box17503_15_gram1494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1493_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1494_run box17503_15_gram1494_left_eq box17503_15_gram1494_right_eq box17503_15_gram1495_checked box17503_15_gram1504_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
