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
private theorem box17503_10_gram1580_run : box17503_10_gram1579_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1579_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1579_left

private def box17503_10_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1579_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1580_left : Option (Grid 11) := box17503_10_gram1580_leftRows.map Grid.ofRows
private theorem box17503_10_gram1580_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1579_left 0 0 1 8 (126034387028458) false = box17503_10_gram1580_left := by decide +kernel

private def box17503_10_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1579_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1580_right : Option (Grid 11) := box17503_10_gram1580_rightRows.map Grid.ofRows
private theorem box17503_10_gram1580_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1579_left 0 0 1 8 (126034387028458) true = box17503_10_gram1580_right := by decide +kernel

private def box17503_10_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1580_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1581_run0 : Option (Grid 11) := box17503_10_gram1581_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1581_run0_eq : (box17503_10_gram1580_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1581_run0 := by decide +kernel

private theorem box17503_10_gram1581_run : box17503_10_gram1580_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1581_run0 :=
  box17503_10_gram1581_run0_eq

private def box17503_10_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1581_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1581_left : Option (Grid 11) := box17503_10_gram1581_leftRows.map Grid.ofRows
private theorem box17503_10_gram1581_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1581_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1581_left := by decide +kernel

private def box17503_10_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1581_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1581_right : Option (Grid 11) := box17503_10_gram1581_rightRows.map Grid.ofRows
private theorem box17503_10_gram1581_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1581_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1581_right := by decide +kernel

private def box17503_10_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1581_left.bind (run row17503Orientation.signs 2 0x51a4a081))).map Grid.toRows)
private def box17503_10_gram1582_run0 : Option (Grid 11) := box17503_10_gram1582_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1582_run0_eq : (box17503_10_gram1581_left.bind (run row17503Orientation.signs 2 0x51a4a081)) = box17503_10_gram1582_run0 := by decide +kernel

private theorem box17503_10_gram1582_run : box17503_10_gram1581_left.bind (run row17503Orientation.signs 2 0x51a4a081) = box17503_10_gram1582_run0 :=
  box17503_10_gram1582_run0_eq

private def box17503_10_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1582_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1582_left : Option (Grid 11) := box17503_10_gram1582_leftRows.map Grid.ofRows
private theorem box17503_10_gram1582_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1582_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1582_left := by decide +kernel

private def box17503_10_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1582_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1582_right : Option (Grid 11) := box17503_10_gram1582_rightRows.map Grid.ofRows
private theorem box17503_10_gram1582_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1582_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1582_right := by decide +kernel

private def box17503_10_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1582_left.bind (run row17503Orientation.signs 8 0x904184a021a0a28582a0a28591a49543a98182a091a454a1a981938143814081a25184a053a851a850a882a591a4a381))).map Grid.toRows)
private def box17503_10_gram1583_run0 : Option (Grid 11) := box17503_10_gram1583_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1583_run0_eq : (box17503_10_gram1582_left.bind (run row17503Orientation.signs 8 0x904184a021a0a28582a0a28591a49543a98182a091a454a1a981938143814081a25184a053a851a850a882a591a4a381)) = box17503_10_gram1583_run0 := by decide +kernel

private def box17503_10_gram1583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1583_run0.bind (run row17503Orientation.signs 8 0x904184a021a0a28582a0a28591a49543a98182a091a454a1a981938143814081))).map Grid.toRows)
private def box17503_10_gram1583_run8 : Option (Grid 11) := box17503_10_gram1583_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1583_run8_eq : (box17503_10_gram1583_run0.bind (run row17503Orientation.signs 8 0x904184a021a0a28582a0a28591a49543a98182a091a454a1a981938143814081)) = box17503_10_gram1583_run8 := by decide +kernel

private def box17503_10_gram1583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1583_run8.bind (run row17503Orientation.signs 8 0x904184a021a0a28582a0a28591a49543))).map Grid.toRows)
private def box17503_10_gram1583_run16 : Option (Grid 11) := box17503_10_gram1583_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1583_run16_eq : (box17503_10_gram1583_run8.bind (run row17503Orientation.signs 8 0x904184a021a0a28582a0a28591a49543)) = box17503_10_gram1583_run16 := by decide +kernel

private theorem box17503_10_gram1583_run : box17503_10_gram1582_left.bind (run row17503Orientation.signs 24 0x904184a021a0a28582a0a28591a49543a98182a091a454a1a981938143814081a25184a053a851a850a882a591a4a381) = box17503_10_gram1583_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x904184a021a0a28582a0a28591a49543a98182a091a454a1a981938143814081a25184a053a851a850a882a591a4a381 box17503_10_gram1583_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x904184a021a0a28582a0a28591a49543a98182a091a454a1a981938143814081 box17503_10_gram1583_run8_eq (box17503_10_gram1583_run16_eq))

private def box17503_10_gram1583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1583_run16 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1583_left : Option (Grid 11) := box17503_10_gram1583_leftRows.map Grid.ofRows
private theorem box17503_10_gram1583_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1583_run16 0 0 1 8 (113882409923818) false = box17503_10_gram1583_left := by decide +kernel

private def box17503_10_gram1583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1583_run16 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1583_right : Option (Grid 11) := box17503_10_gram1583_rightRows.map Grid.ofRows
private theorem box17503_10_gram1583_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1583_run16 0 0 1 8 (113882409923818) true = box17503_10_gram1583_right := by decide +kernel

private def box17503_10_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1583_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908191849084954384a143814081))).map Grid.toRows)
private def box17503_10_gram1584_run0 : Option (Grid 11) := box17503_10_gram1584_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1584_run0_eq : (box17503_10_gram1583_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908191849084954384a143814081)) = box17503_10_gram1584_run0 := by decide +kernel

private def box17503_10_gram1584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1584_run0.bind (run row17503Orientation.signs 4 0x90a2a092905292a1))).map Grid.toRows)
private def box17503_10_gram1584_run8 : Option (Grid 11) := box17503_10_gram1584_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1584_run8_eq : (box17503_10_gram1584_run0.bind (run row17503Orientation.signs 4 0x90a2a092905292a1)) = box17503_10_gram1584_run8 := by decide +kernel

private theorem box17503_10_gram1584_run : box17503_10_gram1583_left.bind (run row17503Orientation.signs 12 0x90a2a092905292a1a981908191849084954384a143814081) = box17503_10_gram1584_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90a2a092905292a1a981908191849084954384a143814081 box17503_10_gram1584_run0_eq (box17503_10_gram1584_run8_eq)

def box17503_10_gram1584 : Tree 11 := .close 12 0x90a2a092905292a1a981908191849084954384a143814081
private theorem box17503_10_gram1584_checked : box17503_10_gram1584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1583_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1584_run (by decide +kernel)

private def box17503_10_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1583_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a92091849084954391a2905284a192a1a9814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1585_run0 : Option (Grid 11) := box17503_10_gram1585_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1585_run0_eq : (box17503_10_gram1583_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a92091849084954391a2905284a192a1a9814381a08140818031)) = box17503_10_gram1585_run0 := by decide +kernel

private def box17503_10_gram1585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1585_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a92091849084954391a2))).map Grid.toRows)
private def box17503_10_gram1585_run8 : Option (Grid 11) := box17503_10_gram1585_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1585_run8_eq : (box17503_10_gram1585_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a0a92091849084954391a2)) = box17503_10_gram1585_run8 := by decide +kernel

private def box17503_10_gram1585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1585_run8.bind (run row17503Orientation.signs 4 0x90a2a092905292a1))).map Grid.toRows)
private def box17503_10_gram1585_run16 : Option (Grid 11) := box17503_10_gram1585_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1585_run16_eq : (box17503_10_gram1585_run8.bind (run row17503Orientation.signs 4 0x90a2a092905292a1)) = box17503_10_gram1585_run16 := by decide +kernel

private theorem box17503_10_gram1585_run : box17503_10_gram1583_right.bind (run row17503Orientation.signs 20 0x90a2a092905292a1a981908121a0a92091849084954391a2905284a192a1a9814381a08140818031) = box17503_10_gram1585_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a2a092905292a1a981908121a0a92091849084954391a2905284a192a1a9814381a08140818031 box17503_10_gram1585_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a092905292a1a981908121a0a92091849084954391a2 box17503_10_gram1585_run8_eq (box17503_10_gram1585_run16_eq))

def box17503_10_gram1585 : Tree 11 := .close 20 0x90a2a092905292a1a981908121a0a92091849084954391a2905284a192a1a9814381a08140818031
private theorem box17503_10_gram1585_checked : box17503_10_gram1585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1583_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1585_run (by decide +kernel)

def box17503_10_gram1583 : Tree 11 := .split 24 0x904184a021a0a28582a0a28591a49543a98182a091a454a1a981938143814081a25184a053a851a850a882a591a4a381 1 8 (113882409923818) box17503_10_gram1584 box17503_10_gram1585
private theorem box17503_10_gram1583_checked : box17503_10_gram1583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1582_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1583_run box17503_10_gram1583_left_eq box17503_10_gram1583_right_eq box17503_10_gram1584_checked box17503_10_gram1585_checked

private def box17503_10_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1582_right.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a28582a091849084605254a1a251904184a053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1586_run0 : Option (Grid 11) := box17503_10_gram1586_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1586_run0_eq : (box17503_10_gram1582_right.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a28582a091849084605254a1a251904184a053a851a850a8918484a140a1a381a081)) = box17503_10_gram1586_run0 := by decide +kernel

private def box17503_10_gram1586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1586_run0.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a28582a091849084605254a1a251904184a0))).map Grid.toRows)
private def box17503_10_gram1586_run8 : Option (Grid 11) := box17503_10_gram1586_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1586_run8_eq : (box17503_10_gram1586_run0.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a28582a091849084605254a1a251904184a0)) = box17503_10_gram1586_run8 := by decide +kernel

private def box17503_10_gram1586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1586_run8.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a285))).map Grid.toRows)
private def box17503_10_gram1586_run16 : Option (Grid 11) := box17503_10_gram1586_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1586_run16_eq : (box17503_10_gram1586_run8.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a285)) = box17503_10_gram1586_run16 := by decide +kernel

private def box17503_10_gram1586_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1586_run16.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a121a0a920a28592859543906292a1))).map Grid.toRows)
private def box17503_10_gram1586_run24 : Option (Grid 11) := box17503_10_gram1586_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1586_run24_eq : (box17503_10_gram1586_run16.bind (run row17503Orientation.signs 8 0xa9219180a94091a4905292a121a0a920a28592859543906292a1)) = box17503_10_gram1586_run24 := by decide +kernel

private def box17503_10_gram1586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1586_run24.bind (run row17503Orientation.signs 5 0xa9219180a94091a49052))).map Grid.toRows)
private def box17503_10_gram1586_run32 : Option (Grid 11) := box17503_10_gram1586_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1586_run32_eq : (box17503_10_gram1586_run24.bind (run row17503Orientation.signs 5 0xa9219180a94091a49052)) = box17503_10_gram1586_run32 := by decide +kernel

private theorem box17503_10_gram1586_run : box17503_10_gram1582_right.bind (run row17503Orientation.signs 37 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a28582a091849084605254a1a251904184a053a851a850a8918484a140a1a381a081) = box17503_10_gram1586_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a28582a091849084605254a1a251904184a053a851a850a8918484a140a1a381a081 box17503_10_gram1586_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a28582a091849084605254a1a251904184a0 box17503_10_gram1586_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a285 box17503_10_gram1586_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa9219180a94091a4905292a121a0a920a28592859543906292a1 box17503_10_gram1586_run24_eq (box17503_10_gram1586_run32_eq))))

def box17503_10_gram1586 : Tree 11 := .close 37 0xa9219180a94091a4905292a121a0a920a28592859543906292a1938143819081408182a021a0a980a28582a091849084605254a1a251904184a053a851a850a8918484a140a1a381a081
private theorem box17503_10_gram1586_checked : box17503_10_gram1586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1582_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1586_run (by decide +kernel)

def box17503_10_gram1582 : Tree 11 := .split 2 0x51a4a081 8 10 (-86218335450391) box17503_10_gram1583 box17503_10_gram1586
private theorem box17503_10_gram1582_checked : box17503_10_gram1582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1581_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1582_run box17503_10_gram1582_left_eq box17503_10_gram1582_right_eq box17503_10_gram1583_checked box17503_10_gram1586_checked

private def box17503_10_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1581_right.bind (run row17503Orientation.signs 5 0x91a451a4a98191a4a041))).map Grid.toRows)
private def box17503_10_gram1587_run0 : Option (Grid 11) := box17503_10_gram1587_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1587_run0_eq : (box17503_10_gram1581_right.bind (run row17503Orientation.signs 5 0x91a451a4a98191a4a041)) = box17503_10_gram1587_run0 := by decide +kernel

private theorem box17503_10_gram1587_run : box17503_10_gram1581_right.bind (run row17503Orientation.signs 5 0x91a451a4a98191a4a041) = box17503_10_gram1587_run0 :=
  box17503_10_gram1587_run0_eq

private def box17503_10_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1587_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1587_left : Option (Grid 11) := box17503_10_gram1587_leftRows.map Grid.ofRows
private theorem box17503_10_gram1587_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1587_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1587_left := by decide +kernel

private def box17503_10_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1587_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1587_right : Option (Grid 11) := box17503_10_gram1587_rightRows.map Grid.ofRows
private theorem box17503_10_gram1587_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1587_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1587_right := by decide +kernel

private def box17503_10_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1587_left.bind (run row17503Orientation.signs 6 0x904191a4408191a884a1a981))).map Grid.toRows)
private def box17503_10_gram1588_run0 : Option (Grid 11) := box17503_10_gram1588_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1588_run0_eq : (box17503_10_gram1587_left.bind (run row17503Orientation.signs 6 0x904191a4408191a884a1a981)) = box17503_10_gram1588_run0 := by decide +kernel

private theorem box17503_10_gram1588_run : box17503_10_gram1587_left.bind (run row17503Orientation.signs 6 0x904191a4408191a884a1a981) = box17503_10_gram1588_run0 :=
  box17503_10_gram1588_run0_eq

private def box17503_10_gram1588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1588_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1588_left : Option (Grid 11) := box17503_10_gram1588_leftRows.map Grid.ofRows
private theorem box17503_10_gram1588_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1588_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1588_left := by decide +kernel

private def box17503_10_gram1588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1588_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1588_right : Option (Grid 11) := box17503_10_gram1588_rightRows.map Grid.ofRows
private theorem box17503_10_gram1588_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1588_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1588_right := by decide +kernel

private def box17503_10_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1588_left.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a182a021a0a285a94393814381908182a09580a25050a8918484a1a381a08190818031))).map Grid.toRows)
private def box17503_10_gram1589_run0 : Option (Grid 11) := box17503_10_gram1589_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1589_run0_eq : (box17503_10_gram1588_left.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a182a021a0a285a94393814381908182a09580a25050a8918484a1a381a08190818031)) = box17503_10_gram1589_run0 := by decide +kernel

private def box17503_10_gram1589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1589_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a182a021a0a285a94393814381908182a09580))).map Grid.toRows)
private def box17503_10_gram1589_run8 : Option (Grid 11) := box17503_10_gram1589_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1589_run8_eq : (box17503_10_gram1589_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a182a021a0a285a94393814381908182a09580)) = box17503_10_gram1589_run8 := by decide +kernel

private def box17503_10_gram1589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1589_run8.bind (run row17503Orientation.signs 7 0xa9419180a920a285905292a182a0))).map Grid.toRows)
private def box17503_10_gram1589_run16 : Option (Grid 11) := box17503_10_gram1589_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1589_run16_eq : (box17503_10_gram1589_run8.bind (run row17503Orientation.signs 7 0xa9419180a920a285905292a182a0)) = box17503_10_gram1589_run16 := by decide +kernel

private theorem box17503_10_gram1589_run : box17503_10_gram1588_left.bind (run row17503Orientation.signs 23 0xa9419180a920a285905292a182a021a0a285a94393814381908182a09580a25050a8918484a1a381a08190818031) = box17503_10_gram1589_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa9419180a920a285905292a182a021a0a285a94393814381908182a09580a25050a8918484a1a381a08190818031 box17503_10_gram1589_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa9419180a920a285905292a182a021a0a285a94393814381908182a09580 box17503_10_gram1589_run8_eq (box17503_10_gram1589_run16_eq))

def box17503_10_gram1589 : Tree 11 := .close 23 0xa9419180a920a285905292a182a021a0a285a94393814381908182a09580a25050a8918484a1a381a08190818031
private theorem box17503_10_gram1589_checked : box17503_10_gram1589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1588_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1589_run (by decide +kernel)

private def box17503_10_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1588_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8a285a943954354a19381438182a0a25053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1590_run0 : Option (Grid 11) := box17503_10_gram1590_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1590_run0_eq : (box17503_10_gram1588_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8a285a943954354a19381438182a0a25053a891a851a850a884a1a381a0818031)) = box17503_10_gram1590_run0 := by decide +kernel

private def box17503_10_gram1590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1590_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8a285a943954354a19381438182a0a250))).map Grid.toRows)
private def box17503_10_gram1590_run8 : Option (Grid 11) := box17503_10_gram1590_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1590_run8_eq : (box17503_10_gram1590_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8a285a943954354a19381438182a0a250)) = box17503_10_gram1590_run8 := by decide +kernel

private def box17503_10_gram1590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1590_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8))).map Grid.toRows)
private def box17503_10_gram1590_run16 : Option (Grid 11) := box17503_10_gram1590_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1590_run16_eq : (box17503_10_gram1590_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8)) = box17503_10_gram1590_run16 := by decide +kernel

private def box17503_10_gram1590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1590_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920))).map Grid.toRows)
private def box17503_10_gram1590_run24 : Option (Grid 11) := box17503_10_gram1590_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1590_run24_eq : (box17503_10_gram1590_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920)) = box17503_10_gram1590_run24 := by decide +kernel

private theorem box17503_10_gram1590_run : box17503_10_gram1588_right.bind (run row17503Orientation.signs 32 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8a285a943954354a19381438182a0a25053a891a851a850a884a1a381a0818031) = box17503_10_gram1590_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8a285a943954354a19381438182a0a25053a891a851a850a884a1a381a0818031 box17503_10_gram1590_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8a285a943954354a19381438182a0a250 box17503_10_gram1590_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8 box17503_10_gram1590_run16_eq (box17503_10_gram1590_run24_eq)))

def box17503_10_gram1590 : Tree 11 := .close 32 0x90a2a092905292a19081a9419180a920a28591a4905292a1908182a021a095a8a285a943954354a19381438182a0a25053a891a851a850a884a1a381a0818031
private theorem box17503_10_gram1590_checked : box17503_10_gram1590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1588_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1590_run (by decide +kernel)

def box17503_10_gram1588 : Tree 11 := .split 6 0x904191a4408191a884a1a981 1 8 (113882409923818) box17503_10_gram1589 box17503_10_gram1590
private theorem box17503_10_gram1588_checked : box17503_10_gram1588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1587_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1588_run box17503_10_gram1588_left_eq box17503_10_gram1588_right_eq box17503_10_gram1589_checked box17503_10_gram1590_checked

private def box17503_10_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1587_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_10_gram1591_run0 : Option (Grid 11) := box17503_10_gram1591_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1591_run0_eq : (box17503_10_gram1587_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_10_gram1591_run0 := by decide +kernel

private def box17503_10_gram1591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1591_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_10_gram1591_run8 : Option (Grid 11) := box17503_10_gram1591_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1591_run8_eq : (box17503_10_gram1591_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_10_gram1591_run8 := by decide +kernel

private theorem box17503_10_gram1591_run : box17503_10_gram1587_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_10_gram1591_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a054a1a25153a851a884a1a381a081 box17503_10_gram1591_run0_eq (box17503_10_gram1591_run8_eq)

private def box17503_10_gram1591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1591_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1591_left : Option (Grid 11) := box17503_10_gram1591_leftRows.map Grid.ofRows
private theorem box17503_10_gram1591_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1591_run8 0 0 1 8 (113882409923818) false = box17503_10_gram1591_left := by decide +kernel

private def box17503_10_gram1591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1591_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1591_right : Option (Grid 11) := box17503_10_gram1591_rightRows.map Grid.ofRows
private theorem box17503_10_gram1591_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1591_run8 0 0 1 8 (113882409923818) true = box17503_10_gram1591_right := by decide +kernel

private def box17503_10_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1591_left.bind (run row17503Orientation.signs 8 0x84104098905292a1a98184a021a0958050a891849084908384a19381a08140818031))).map Grid.toRows)
private def box17503_10_gram1592_run0 : Option (Grid 11) := box17503_10_gram1592_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1592_run0_eq : (box17503_10_gram1591_left.bind (run row17503Orientation.signs 8 0x84104098905292a1a98184a021a0958050a891849084908384a19381a08140818031)) = box17503_10_gram1592_run0 := by decide +kernel

private def box17503_10_gram1592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1592_run0.bind (run row17503Orientation.signs 8 0x84104098905292a1a98184a021a0958050a8))).map Grid.toRows)
private def box17503_10_gram1592_run8 : Option (Grid 11) := box17503_10_gram1592_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1592_run8_eq : (box17503_10_gram1592_run0.bind (run row17503Orientation.signs 8 0x84104098905292a1a98184a021a0958050a8)) = box17503_10_gram1592_run8 := by decide +kernel

private def box17503_10_gram1592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1592_run8.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_10_gram1592_run16 : Option (Grid 11) := box17503_10_gram1592_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1592_run16_eq : (box17503_10_gram1592_run8.bind (run row17503Orientation.signs 1 0x8410)) = box17503_10_gram1592_run16 := by decide +kernel

private theorem box17503_10_gram1592_run : box17503_10_gram1591_left.bind (run row17503Orientation.signs 17 0x84104098905292a1a98184a021a0958050a891849084908384a19381a08140818031) = box17503_10_gram1592_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x84104098905292a1a98184a021a0958050a891849084908384a19381a08140818031 box17503_10_gram1592_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x84104098905292a1a98184a021a0958050a8 box17503_10_gram1592_run8_eq (box17503_10_gram1592_run16_eq))

def box17503_10_gram1592 : Tree 11 := .close 17 0x84104098905292a1a98184a021a0958050a891849084908384a19381a08140818031
private theorem box17503_10_gram1592_checked : box17503_10_gram1592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1591_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1592_run (by decide +kernel)

private def box17503_10_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1591_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180905292a1908121a050a8918490849083a943954384a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1593_run0 : Option (Grid 11) := box17503_10_gram1593_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1593_run0_eq : (box17503_10_gram1591_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180905292a1908121a050a8918490849083a943954384a1a981a38193814381a08140818031)) = box17503_10_gram1593_run0 := by decide +kernel

private def box17503_10_gram1593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1593_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180905292a1908121a050a8918490849083a9439543))).map Grid.toRows)
private def box17503_10_gram1593_run8 : Option (Grid 11) := box17503_10_gram1593_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1593_run8_eq : (box17503_10_gram1593_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180905292a1908121a050a8918490849083a9439543)) = box17503_10_gram1593_run8 := by decide +kernel

private def box17503_10_gram1593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1593_run8.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180905292a1))).map Grid.toRows)
private def box17503_10_gram1593_run16 : Option (Grid 11) := box17503_10_gram1593_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1593_run16_eq : (box17503_10_gram1593_run8.bind (run row17503Orientation.signs 8 0x90a2905292a19081a9419180905292a1)) = box17503_10_gram1593_run16 := by decide +kernel

private theorem box17503_10_gram1593_run : box17503_10_gram1591_right.bind (run row17503Orientation.signs 24 0x90a2905292a19081a9419180905292a1908121a050a8918490849083a943954384a1a981a38193814381a08140818031) = box17503_10_gram1593_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90a2905292a19081a9419180905292a1908121a050a8918490849083a943954384a1a981a38193814381a08140818031 box17503_10_gram1593_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2905292a19081a9419180905292a1908121a050a8918490849083a9439543 box17503_10_gram1593_run8_eq (box17503_10_gram1593_run16_eq))

def box17503_10_gram1593 : Tree 11 := .close 24 0x90a2905292a19081a9419180905292a1908121a050a8918490849083a943954384a1a981a38193814381a08140818031
private theorem box17503_10_gram1593_checked : box17503_10_gram1593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1591_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1593_run (by decide +kernel)

def box17503_10_gram1591 : Tree 11 := .split 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (113882409923818) box17503_10_gram1592 box17503_10_gram1593
private theorem box17503_10_gram1591_checked : box17503_10_gram1591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1587_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1591_run box17503_10_gram1591_left_eq box17503_10_gram1591_right_eq box17503_10_gram1592_checked box17503_10_gram1593_checked

def box17503_10_gram1587 : Tree 11 := .split 5 0x91a451a4a98191a4a041 8 10 (-86218335450391) box17503_10_gram1588 box17503_10_gram1591
private theorem box17503_10_gram1587_checked : box17503_10_gram1587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1581_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1587_run box17503_10_gram1587_left_eq box17503_10_gram1587_right_eq box17503_10_gram1588_checked box17503_10_gram1591_checked

def box17503_10_gram1581 : Tree 11 := .split 1 0x8031 1 10 (161370278254329) box17503_10_gram1582 box17503_10_gram1587
private theorem box17503_10_gram1581_checked : box17503_10_gram1581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1580_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1581_run box17503_10_gram1581_left_eq box17503_10_gram1581_right_eq box17503_10_gram1582_checked box17503_10_gram1587_checked

private def box17503_10_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1580_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1594_run0 : Option (Grid 11) := box17503_10_gram1594_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1594_run0_eq : (box17503_10_gram1580_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1594_run0 := by decide +kernel

private theorem box17503_10_gram1594_run : box17503_10_gram1580_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1594_run0 :=
  box17503_10_gram1594_run0_eq

private def box17503_10_gram1594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1594_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1594_left : Option (Grid 11) := box17503_10_gram1594_leftRows.map Grid.ofRows
private theorem box17503_10_gram1594_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1594_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1594_left := by decide +kernel

private def box17503_10_gram1594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1594_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1594_right : Option (Grid 11) := box17503_10_gram1594_rightRows.map Grid.ofRows
private theorem box17503_10_gram1594_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1594_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1594_right := by decide +kernel

private def box17503_10_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1594_left.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_10_gram1595_run0 : Option (Grid 11) := box17503_10_gram1595_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1595_run0_eq : (box17503_10_gram1594_left.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_10_gram1595_run0 := by decide +kernel

private theorem box17503_10_gram1595_run : box17503_10_gram1594_left.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_10_gram1595_run0 :=
  box17503_10_gram1595_run0_eq

private def box17503_10_gram1595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1595_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1595_left : Option (Grid 11) := box17503_10_gram1595_leftRows.map Grid.ofRows
private theorem box17503_10_gram1595_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1595_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1595_left := by decide +kernel

private def box17503_10_gram1595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1595_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1595_right : Option (Grid 11) := box17503_10_gram1595_rightRows.map Grid.ofRows
private theorem box17503_10_gram1595_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1595_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1595_right := by decide +kernel

private def box17503_10_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1595_left.bind (run row17503Orientation.signs 5 0x903191a4a981938191a8))).map Grid.toRows)
private def box17503_10_gram1596_run0 : Option (Grid 11) := box17503_10_gram1596_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1596_run0_eq : (box17503_10_gram1595_left.bind (run row17503Orientation.signs 5 0x903191a4a981938191a8)) = box17503_10_gram1596_run0 := by decide +kernel

private theorem box17503_10_gram1596_run : box17503_10_gram1595_left.bind (run row17503Orientation.signs 5 0x903191a4a981938191a8) = box17503_10_gram1596_run0 :=
  box17503_10_gram1596_run0_eq

private def box17503_10_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1596_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1596_left : Option (Grid 11) := box17503_10_gram1596_leftRows.map Grid.ofRows
private theorem box17503_10_gram1596_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1596_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1596_left := by decide +kernel

private def box17503_10_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1596_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1596_right : Option (Grid 11) := box17503_10_gram1596_rightRows.map Grid.ofRows
private theorem box17503_10_gram1596_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1596_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1596_right := by decide +kernel

private def box17503_10_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1596_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1597_run0 : Option (Grid 11) := box17503_10_gram1597_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1597_run0_eq : (box17503_10_gram1596_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a884a1a381a0818031)) = box17503_10_gram1597_run0 := by decide +kernel

private def box17503_10_gram1597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1597_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_10_gram1597_run8 : Option (Grid 11) := box17503_10_gram1597_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1597_run8_eq : (box17503_10_gram1597_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0)) = box17503_10_gram1597_run8 := by decide +kernel

private def box17503_10_gram1597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1597_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8))).map Grid.toRows)
private def box17503_10_gram1597_run16 : Option (Grid 11) := box17503_10_gram1597_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1597_run16_eq : (box17503_10_gram1597_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8)) = box17503_10_gram1597_run16 := by decide +kernel

private theorem box17503_10_gram1597_run : box17503_10_gram1596_left.bind (run row17503Orientation.signs 23 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a884a1a381a0818031) = box17503_10_gram1597_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a884a1a381a0818031 box17503_10_gram1597_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0 box17503_10_gram1597_run8_eq (box17503_10_gram1597_run16_eq))

def box17503_10_gram1597 : Tree 11 := .close 23 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a884a1a381a0818031
private theorem box17503_10_gram1597_checked : box17503_10_gram1597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1596_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1597_run (by decide +kernel)

private def box17503_10_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1596_right.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381a2518490215075a853a891a851a890a850a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_10_gram1598_run0 : Option (Grid 11) := box17503_10_gram1598_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run0_eq : (box17503_10_gram1596_right.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381a2518490215075a853a891a851a890a850a8718387a184a1a381a08190818031)) = box17503_10_gram1598_run0 := by decide +kernel

private def box17503_10_gram1598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run0.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381a2518490215075a853a891a851a890a8))).map Grid.toRows)
private def box17503_10_gram1598_run8 : Option (Grid 11) := box17503_10_gram1598_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run8_eq : (box17503_10_gram1598_run0.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381a2518490215075a853a891a851a890a8)) = box17503_10_gram1598_run8 := by decide +kernel

private def box17503_10_gram1598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run8.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381))).map Grid.toRows)
private def box17503_10_gram1598_run16 : Option (Grid 11) := box17503_10_gram1598_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run16_eq : (box17503_10_gram1598_run8.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381)) = box17503_10_gram1598_run16 := by decide +kernel

private def box17503_10_gram1598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run16.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a06120))).map Grid.toRows)
private def box17503_10_gram1598_run24 : Option (Grid 11) := box17503_10_gram1598_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run24_eq : (box17503_10_gram1598_run16.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a06120)) = box17503_10_gram1598_run24 := by decide +kernel

private def box17503_10_gram1598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run24.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a285))).map Grid.toRows)
private def box17503_10_gram1598_run32 : Option (Grid 11) := box17503_10_gram1598_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run32_eq : (box17503_10_gram1598_run24.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a285)) = box17503_10_gram1598_run32 := by decide +kernel

private def box17503_10_gram1598_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run32.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8))).map Grid.toRows)
private def box17503_10_gram1598_run40 : Option (Grid 11) := box17503_10_gram1598_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run40_eq : (box17503_10_gram1598_run32.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8)) = box17503_10_gram1598_run40 := by decide +kernel

private def box17503_10_gram1598_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run40.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a9419180))).map Grid.toRows)
private def box17503_10_gram1598_run48 : Option (Grid 11) := box17503_10_gram1598_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run48_eq : (box17503_10_gram1598_run40.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a9419180)) = box17503_10_gram1598_run48 := by decide +kernel

private def box17503_10_gram1598_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run48.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a941648091802150))).map Grid.toRows)
private def box17503_10_gram1598_run56 : Option (Grid 11) := box17503_10_gram1598_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run56_eq : (box17503_10_gram1598_run48.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a941648091802150)) = box17503_10_gram1598_run56 := by decide +kernel

private def box17503_10_gram1598_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run56.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a4))).map Grid.toRows)
private def box17503_10_gram1598_run64 : Option (Grid 11) := box17503_10_gram1598_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run64_eq : (box17503_10_gram1598_run56.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a4)) = box17503_10_gram1598_run64 := by decide +kernel

private def box17503_10_gram1598_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run64.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a9419180218082404230))).map Grid.toRows)
private def box17503_10_gram1598_run72 : Option (Grid 11) := box17503_10_gram1598_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run72_eq : (box17503_10_gram1598_run64.bind (run row17503Orientation.signs 8 0x817387a27192976292a1a2717261a2517251a9419180218082404230)) = box17503_10_gram1598_run72 := by decide +kernel

private def box17503_10_gram1598_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1598_run72.bind (run row17503Orientation.signs 6 0x817387a27192976292a1a271))).map Grid.toRows)
private def box17503_10_gram1598_run80 : Option (Grid 11) := box17503_10_gram1598_run80Rows.map Grid.ofRows
private theorem box17503_10_gram1598_run80_eq : (box17503_10_gram1598_run72.bind (run row17503Orientation.signs 6 0x817387a27192976292a1a271)) = box17503_10_gram1598_run80 := by decide +kernel

private theorem box17503_10_gram1598_run : box17503_10_gram1596_right.bind (run row17503Orientation.signs 86 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381a2518490215075a853a891a851a890a850a8718387a184a1a381a08190818031) = box17503_10_gram1598_run80 :=
  run_from_eq row17503Orientation.signs 8 78 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381a2518490215075a853a891a851a890a850a8718387a184a1a381a08190818031 box17503_10_gram1598_run0_eq (run_from_eq row17503Orientation.signs 8 70 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381a2518490215075a853a891a851a890a8 box17503_10_gram1598_run8_eq (run_from_eq row17503Orientation.signs 8 62 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381 box17503_10_gram1598_run16_eq (run_from_eq row17503Orientation.signs 8 54 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a06120 box17503_10_gram1598_run24_eq (run_from_eq row17503Orientation.signs 8 46 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a285 box17503_10_gram1598_run32_eq (run_from_eq row17503Orientation.signs 8 38 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8 box17503_10_gram1598_run40_eq (run_from_eq row17503Orientation.signs 8 30 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a9419180 box17503_10_gram1598_run48_eq (run_from_eq row17503Orientation.signs 8 22 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a941648091802150 box17503_10_gram1598_run56_eq (run_from_eq row17503Orientation.signs 8 14 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a4 box17503_10_gram1598_run64_eq (run_from_eq row17503Orientation.signs 8 6 0x817387a27192976292a1a2717261a2517251a9419180218082404230 box17503_10_gram1598_run72_eq (box17503_10_gram1598_run80_eq))))))))))

def box17503_10_gram1598 : Tree 11 := .close 86 0x817387a27192976292a1a2717261a2517251a94191802180824042302130612032a8519842968295928591a46194905275a192a1a94164809180215095a8519891a4908186714251a941918091a46194905292a1a941215064a995a8519891a4a9419180905292a195a8a28591a4a943938143819081408182a0612091a4a9439543605284a154a193814381a2518490215075a853a891a851a890a850a8718387a184a1a381a08190818031
private theorem box17503_10_gram1598_checked : box17503_10_gram1598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1596_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1598_run (by decide +kernel)

def box17503_10_gram1596 : Tree 11 := .split 5 0x903191a4a981938191a8 1 8 (138186364133098) box17503_10_gram1597 box17503_10_gram1598
private theorem box17503_10_gram1596_checked : box17503_10_gram1596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1595_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1596_run box17503_10_gram1596_left_eq box17503_10_gram1596_right_eq box17503_10_gram1597_checked box17503_10_gram1598_checked

private def box17503_10_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1595_right.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1))).map Grid.toRows)
private def box17503_10_gram1599_run0 : Option (Grid 11) := box17503_10_gram1599_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1599_run0_eq : (box17503_10_gram1595_right.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1)) = box17503_10_gram1599_run0 := by decide +kernel

private theorem box17503_10_gram1599_run : box17503_10_gram1595_right.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1) = box17503_10_gram1599_run0 :=
  box17503_10_gram1599_run0_eq

private def box17503_10_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1599_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1599_left : Option (Grid 11) := box17503_10_gram1599_leftRows.map Grid.ofRows
private theorem box17503_10_gram1599_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1599_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1599_left := by decide +kernel

private def box17503_10_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1599_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1599_right : Option (Grid 11) := box17503_10_gram1599_rightRows.map Grid.ofRows
private theorem box17503_10_gram1599_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1599_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1599_right := by decide +kernel

private def box17503_10_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1599_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1600_run0 : Option (Grid 11) := box17503_10_gram1600_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1600_run0_eq : (box17503_10_gram1599_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031)) = box17503_10_gram1600_run0 := by decide +kernel

private def box17503_10_gram1600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1600_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_10_gram1600_run8 : Option (Grid 11) := box17503_10_gram1600_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1600_run8_eq : (box17503_10_gram1600_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a19381438182a053a8)) = box17503_10_gram1600_run8 := by decide +kernel

private def box17503_10_gram1600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1600_run8.bind (run row17503Orientation.signs 6 0x809490a29052a285928582a0))).map Grid.toRows)
private def box17503_10_gram1600_run16 : Option (Grid 11) := box17503_10_gram1600_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1600_run16_eq : (box17503_10_gram1600_run8.bind (run row17503Orientation.signs 6 0x809490a29052a285928582a0)) = box17503_10_gram1600_run16 := by decide +kernel

private theorem box17503_10_gram1600_run : box17503_10_gram1599_left.bind (run row17503Orientation.signs 22 0x809490a29052a285928582a0a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031) = box17503_10_gram1600_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a29052a285928582a0a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031 box17503_10_gram1600_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a285928582a0a285a943954354a19381438182a053a8 box17503_10_gram1600_run8_eq (box17503_10_gram1600_run16_eq))

def box17503_10_gram1600 : Tree 11 := .close 22 0x809490a29052a285928582a0a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031
private theorem box17503_10_gram1600_checked : box17503_10_gram1600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1599_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1600_run (by decide +kernel)

private def box17503_10_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1599_right.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a193814381408182a053a891a890a850a891a4a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1601_run0 : Option (Grid 11) := box17503_10_gram1601_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run0_eq : (box17503_10_gram1599_right.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a193814381408182a053a891a890a850a891a4a94384a1a981a38193814381a0818031)) = box17503_10_gram1601_run0 := by decide +kernel

private def box17503_10_gram1601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1601_run0.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a193814381408182a053a891a890a850a891a4))).map Grid.toRows)
private def box17503_10_gram1601_run8 : Option (Grid 11) := box17503_10_gram1601_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run8_eq : (box17503_10_gram1601_run0.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a193814381408182a053a891a890a850a891a4)) = box17503_10_gram1601_run8 := by decide +kernel

private def box17503_10_gram1601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1601_run8.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a19381))).map Grid.toRows)
private def box17503_10_gram1601_run16 : Option (Grid 11) := box17503_10_gram1601_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run16_eq : (box17503_10_gram1601_run8.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a19381)) = box17503_10_gram1601_run16 := by decide +kernel

private def box17503_10_gram1601_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1601_run16.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a0))).map Grid.toRows)
private def box17503_10_gram1601_run24 : Option (Grid 11) := box17503_10_gram1601_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run24_eq : (box17503_10_gram1601_run16.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a0)) = box17503_10_gram1601_run24 := by decide +kernel

private def box17503_10_gram1601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1601_run24.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285))).map Grid.toRows)
private def box17503_10_gram1601_run32 : Option (Grid 11) := box17503_10_gram1601_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run32_eq : (box17503_10_gram1601_run24.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285)) = box17503_10_gram1601_run32 := by decide +kernel

private def box17503_10_gram1601_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1601_run32.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a0929052))).map Grid.toRows)
private def box17503_10_gram1601_run40 : Option (Grid 11) := box17503_10_gram1601_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run40_eq : (box17503_10_gram1601_run32.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a0929052)) = box17503_10_gram1601_run40 := by decide +kernel

private def box17503_10_gram1601_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1601_run40.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130))).map Grid.toRows)
private def box17503_10_gram1601_run48 : Option (Grid 11) := box17503_10_gram1601_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run48_eq : (box17503_10_gram1601_run40.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130)) = box17503_10_gram1601_run48 := by decide +kernel

private def box17503_10_gram1601_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1601_run48.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381))).map Grid.toRows)
private def box17503_10_gram1601_run56 : Option (Grid 11) := box17503_10_gram1601_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run56_eq : (box17503_10_gram1601_run48.bind (run row17503Orientation.signs 8 0x605454a34093645393a290a26592a09260929052605254a192a19381)) = box17503_10_gram1601_run56 := by decide +kernel

private def box17503_10_gram1601_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1601_run56.bind (run row17503Orientation.signs 6 0x605454a34093645393a290a2))).map Grid.toRows)
private def box17503_10_gram1601_run64 : Option (Grid 11) := box17503_10_gram1601_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1601_run64_eq : (box17503_10_gram1601_run56.bind (run row17503Orientation.signs 6 0x605454a34093645393a290a2)) = box17503_10_gram1601_run64 := by decide +kernel

private theorem box17503_10_gram1601_run : box17503_10_gram1599_right.bind (run row17503Orientation.signs 70 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a193814381408182a053a891a890a850a891a4a94384a1a981a38193814381a0818031) = box17503_10_gram1601_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a193814381408182a053a891a890a850a891a4a94384a1a981a38193814381a0818031 box17503_10_gram1601_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a193814381408182a053a891a890a850a891a4 box17503_10_gram1601_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a19381 box17503_10_gram1601_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a0 box17503_10_gram1601_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285 box17503_10_gram1601_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a0929052 box17503_10_gram1601_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130 box17503_10_gram1601_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x605454a34093645393a290a26592a09260929052605254a192a19381 box17503_10_gram1601_run56_eq (box17503_10_gram1601_run64_eq))))))))

def box17503_10_gram1601 : Tree 11 := .close 70 0x605454a34093645393a290a26592a09260929052605254a192a19381438190814081a941a321849091802130a920321032a993a8519891a4a09290529081a94191802130321032a993a8a285928591a4a943905292a1908182a021a095a893a8a28591a4a943954354a193814381408182a053a891a890a850a891a4a94384a1a981a38193814381a0818031
private theorem box17503_10_gram1601_checked : box17503_10_gram1601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1599_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1601_run (by decide +kernel)

def box17503_10_gram1599 : Tree 11 := .split 6 0x90319381a25191a851a884a1 1 8 (138186364133098) box17503_10_gram1600 box17503_10_gram1601
private theorem box17503_10_gram1599_checked : box17503_10_gram1599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1595_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1599_run box17503_10_gram1599_left_eq box17503_10_gram1599_right_eq box17503_10_gram1600_checked box17503_10_gram1601_checked

def box17503_10_gram1595 : Tree 11 := .split 2 0x91a451a4 8 10 (-86218335450391) box17503_10_gram1596 box17503_10_gram1599
private theorem box17503_10_gram1595_checked : box17503_10_gram1595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1594_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1595_run box17503_10_gram1595_left_eq box17503_10_gram1595_right_eq box17503_10_gram1596_checked box17503_10_gram1599_checked

private def box17503_10_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1594_right.bind (run row17503Orientation.signs 8 0x54a151a454a1438153a851a851a484a1a381a031))).map Grid.toRows)
private def box17503_10_gram1602_run0 : Option (Grid 11) := box17503_10_gram1602_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1602_run0_eq : (box17503_10_gram1594_right.bind (run row17503Orientation.signs 8 0x54a151a454a1438153a851a851a484a1a381a031)) = box17503_10_gram1602_run0 := by decide +kernel

private def box17503_10_gram1602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1602_run0.bind (run row17503Orientation.signs 2 0x54a151a4))).map Grid.toRows)
private def box17503_10_gram1602_run8 : Option (Grid 11) := box17503_10_gram1602_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1602_run8_eq : (box17503_10_gram1602_run0.bind (run row17503Orientation.signs 2 0x54a151a4)) = box17503_10_gram1602_run8 := by decide +kernel

private theorem box17503_10_gram1602_run : box17503_10_gram1594_right.bind (run row17503Orientation.signs 10 0x54a151a454a1438153a851a851a484a1a381a031) = box17503_10_gram1602_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x54a151a454a1438153a851a851a484a1a381a031 box17503_10_gram1602_run0_eq (box17503_10_gram1602_run8_eq)

private def box17503_10_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1602_run8 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1602_left : Option (Grid 11) := box17503_10_gram1602_leftRows.map Grid.ofRows
private theorem box17503_10_gram1602_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1602_run8 0 0 8 10 (-86218335450391) false = box17503_10_gram1602_left := by decide +kernel

private def box17503_10_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1602_run8 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1602_right : Option (Grid 11) := box17503_10_gram1602_rightRows.map Grid.ofRows
private theorem box17503_10_gram1602_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1602_run8 0 0 8 10 (-86218335450391) true = box17503_10_gram1602_right := by decide +kernel

private def box17503_10_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1602_left.bind (run row17503Orientation.signs 8 0x53a891a49543605254a193814381a371a94153a891a851a850a891a47183504387a184a140a1a981a081))).map Grid.toRows)
private def box17503_10_gram1603_run0 : Option (Grid 11) := box17503_10_gram1603_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1603_run0_eq : (box17503_10_gram1602_left.bind (run row17503Orientation.signs 8 0x53a891a49543605254a193814381a371a94153a891a851a850a891a47183504387a184a140a1a981a081)) = box17503_10_gram1603_run0 := by decide +kernel

private def box17503_10_gram1603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1603_run0.bind (run row17503Orientation.signs 8 0x53a891a49543605254a193814381a371a94153a891a851a850a8))).map Grid.toRows)
private def box17503_10_gram1603_run8 : Option (Grid 11) := box17503_10_gram1603_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1603_run8_eq : (box17503_10_gram1603_run0.bind (run row17503Orientation.signs 8 0x53a891a49543605254a193814381a371a94153a891a851a850a8)) = box17503_10_gram1603_run8 := by decide +kernel

private def box17503_10_gram1603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1603_run8.bind (run row17503Orientation.signs 5 0x53a891a49543605254a1))).map Grid.toRows)
private def box17503_10_gram1603_run16 : Option (Grid 11) := box17503_10_gram1603_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1603_run16_eq : (box17503_10_gram1603_run8.bind (run row17503Orientation.signs 5 0x53a891a49543605254a1)) = box17503_10_gram1603_run16 := by decide +kernel

private theorem box17503_10_gram1603_run : box17503_10_gram1602_left.bind (run row17503Orientation.signs 21 0x53a891a49543605254a193814381a371a94153a891a851a850a891a47183504387a184a140a1a981a081) = box17503_10_gram1603_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x53a891a49543605254a193814381a371a94153a891a851a850a891a47183504387a184a140a1a981a081 box17503_10_gram1603_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x53a891a49543605254a193814381a371a94153a891a851a850a8 box17503_10_gram1603_run8_eq (box17503_10_gram1603_run16_eq))

private def box17503_10_gram1603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1603_run16 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1603_left : Option (Grid 11) := box17503_10_gram1603_leftRows.map Grid.ofRows
private theorem box17503_10_gram1603_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1603_run16 0 0 1 8 (138186364133098) false = box17503_10_gram1603_left := by decide +kernel

private def box17503_10_gram1603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1603_run16 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1603_right : Option (Grid 11) := box17503_10_gram1603_rightRows.map Grid.ofRows
private theorem box17503_10_gram1603_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1603_run16 0 0 1 8 (138186364133098) true = box17503_10_gram1603_right := by decide +kernel

private def box17503_10_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1603_left.bind (run row17503Orientation.signs 8 0x80525042824042968295928554a382a0648095a8a9436052938143814081a2514251215051a850a886a784a1a0818031))).map Grid.toRows)
private def box17503_10_gram1604_run0 : Option (Grid 11) := box17503_10_gram1604_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1604_run0_eq : (box17503_10_gram1603_left.bind (run row17503Orientation.signs 8 0x80525042824042968295928554a382a0648095a8a9436052938143814081a2514251215051a850a886a784a1a0818031)) = box17503_10_gram1604_run0 := by decide +kernel

private def box17503_10_gram1604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1604_run0.bind (run row17503Orientation.signs 8 0x80525042824042968295928554a382a0648095a8a9436052938143814081a251))).map Grid.toRows)
private def box17503_10_gram1604_run8 : Option (Grid 11) := box17503_10_gram1604_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1604_run8_eq : (box17503_10_gram1604_run0.bind (run row17503Orientation.signs 8 0x80525042824042968295928554a382a0648095a8a9436052938143814081a251)) = box17503_10_gram1604_run8 := by decide +kernel

private def box17503_10_gram1604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1604_run8.bind (run row17503Orientation.signs 8 0x80525042824042968295928554a382a0))).map Grid.toRows)
private def box17503_10_gram1604_run16 : Option (Grid 11) := box17503_10_gram1604_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1604_run16_eq : (box17503_10_gram1604_run8.bind (run row17503Orientation.signs 8 0x80525042824042968295928554a382a0)) = box17503_10_gram1604_run16 := by decide +kernel

private theorem box17503_10_gram1604_run : box17503_10_gram1603_left.bind (run row17503Orientation.signs 24 0x80525042824042968295928554a382a0648095a8a9436052938143814081a2514251215051a850a886a784a1a0818031) = box17503_10_gram1604_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x80525042824042968295928554a382a0648095a8a9436052938143814081a2514251215051a850a886a784a1a0818031 box17503_10_gram1604_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x80525042824042968295928554a382a0648095a8a9436052938143814081a251 box17503_10_gram1604_run8_eq (box17503_10_gram1604_run16_eq))

def box17503_10_gram1604 : Tree 11 := .close 24 0x80525042824042968295928554a382a0648095a8a9436052938143814081a2514251215051a850a886a784a1a0818031
private theorem box17503_10_gram1604_checked : box17503_10_gram1604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1603_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1604_run (by decide +kernel)

private def box17503_10_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1603_right.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1605_run0 : Option (Grid 11) := box17503_10_gram1605_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1605_run0_eq : (box17503_10_gram1603_right.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031)) = box17503_10_gram1605_run0 := by decide +kernel

private def box17503_10_gram1605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1605_run0.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a850a886a791a451a454a37183a94387a1))).map Grid.toRows)
private def box17503_10_gram1605_run8 : Option (Grid 11) := box17503_10_gram1605_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1605_run8_eq : (box17503_10_gram1605_run0.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a850a886a791a451a454a37183a94387a1)) = box17503_10_gram1605_run8 := by decide +kernel

private def box17503_10_gram1605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1605_run8.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a8))).map Grid.toRows)
private def box17503_10_gram1605_run16 : Option (Grid 11) := box17503_10_gram1605_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1605_run16_eq : (box17503_10_gram1605_run8.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a8)) = box17503_10_gram1605_run16 := by decide +kernel

private def box17503_10_gram1605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1605_run16.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271))).map Grid.toRows)
private def box17503_10_gram1605_run24 : Option (Grid 11) := box17503_10_gram1605_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1605_run24_eq : (box17503_10_gram1605_run16.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271)) = box17503_10_gram1605_run24 := by decide +kernel

private def box17503_10_gram1605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1605_run24.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480))).map Grid.toRows)
private def box17503_10_gram1605_run32 : Option (Grid 11) := box17503_10_gram1605_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1605_run32_eq : (box17503_10_gram1605_run24.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a2534253a94343816480)) = box17503_10_gram1605_run32 := by decide +kernel

private def box17503_10_gram1605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1605_run32.bind (run row17503Orientation.signs 4 0x842082a942968295))).map Grid.toRows)
private def box17503_10_gram1605_run40 : Option (Grid 11) := box17503_10_gram1605_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1605_run40_eq : (box17503_10_gram1605_run32.bind (run row17503Orientation.signs 4 0x842082a942968295)) = box17503_10_gram1605_run40 := by decide +kernel

private theorem box17503_10_gram1605_run : box17503_10_gram1603_right.bind (run row17503Orientation.signs 44 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031) = box17503_10_gram1605_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031 box17503_10_gram1605_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a850a886a791a451a454a37183a94387a1 box17503_10_gram1605_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a8 box17503_10_gram1605_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271 box17503_10_gram1605_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x842082a942968295a28592a382a3a2534253a94343816480 box17503_10_gram1605_run32_eq (box17503_10_gram1605_run40_eq)))))

def box17503_10_gram1605 : Tree 11 := .close 44 0x842082a942968295a28592a382a3a2534253a94343816480324095a8429660528491938143819271a2514251a94192316480215091a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031
private theorem box17503_10_gram1605_checked : box17503_10_gram1605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1603_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1605_run (by decide +kernel)

def box17503_10_gram1603 : Tree 11 := .split 21 0x53a891a49543605254a193814381a371a94153a891a851a850a891a47183504387a184a140a1a981a081 1 8 (138186364133098) box17503_10_gram1604 box17503_10_gram1605
private theorem box17503_10_gram1603_checked : box17503_10_gram1603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1602_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1603_run box17503_10_gram1603_left_eq box17503_10_gram1603_right_eq box17503_10_gram1604_checked box17503_10_gram1605_checked

private def box17503_10_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1602_right.bind (run row17503Orientation.signs 6 0x9031938191a491a8504340a1))).map Grid.toRows)
private def box17503_10_gram1606_run0 : Option (Grid 11) := box17503_10_gram1606_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1606_run0_eq : (box17503_10_gram1602_right.bind (run row17503Orientation.signs 6 0x9031938191a491a8504340a1)) = box17503_10_gram1606_run0 := by decide +kernel

private theorem box17503_10_gram1606_run : box17503_10_gram1602_right.bind (run row17503Orientation.signs 6 0x9031938191a491a8504340a1) = box17503_10_gram1606_run0 :=
  box17503_10_gram1606_run0_eq

private def box17503_10_gram1606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1606_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1606_left : Option (Grid 11) := box17503_10_gram1606_leftRows.map Grid.ofRows
private theorem box17503_10_gram1606_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1606_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1606_left := by decide +kernel

private def box17503_10_gram1606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1606_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1606_right : Option (Grid 11) := box17503_10_gram1606_rightRows.map Grid.ofRows
private theorem box17503_10_gram1606_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1606_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1606_right := by decide +kernel

private def box17503_10_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1606_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a943954393814381408182a0a250215051a850a891a4a94384a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1607_run0 : Option (Grid 11) := box17503_10_gram1607_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1607_run0_eq : (box17503_10_gram1606_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a943954393814381408182a0a250215051a850a891a4a94384a1a981a3819381a0818031)) = box17503_10_gram1607_run0 := by decide +kernel

private def box17503_10_gram1607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1607_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a943954393814381408182a0a250215051a850a8))).map Grid.toRows)
private def box17503_10_gram1607_run8 : Option (Grid 11) := box17503_10_gram1607_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1607_run8_eq : (box17503_10_gram1607_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a943954393814381408182a0a250215051a850a8)) = box17503_10_gram1607_run8 := by decide +kernel

private def box17503_10_gram1607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1607_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a9439543))).map Grid.toRows)
private def box17503_10_gram1607_run16 : Option (Grid 11) := box17503_10_gram1607_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1607_run16_eq : (box17503_10_gram1607_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a9439543)) = box17503_10_gram1607_run16 := by decide +kernel

private def box17503_10_gram1607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1607_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a285))).map Grid.toRows)
private def box17503_10_gram1607_run24 : Option (Grid 11) := box17503_10_gram1607_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1607_run24_eq : (box17503_10_gram1607_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a285)) = box17503_10_gram1607_run24 := by decide +kernel

private theorem box17503_10_gram1607_run : box17503_10_gram1606_left.bind (run row17503Orientation.signs 32 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a943954393814381408182a0a250215051a850a891a4a94384a1a981a3819381a0818031) = box17503_10_gram1607_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a943954393814381408182a0a250215051a850a891a4a94384a1a981a3819381a0818031 box17503_10_gram1607_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a943954393814381408182a0a250215051a850a8 box17503_10_gram1607_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a9439543 box17503_10_gram1607_run16_eq (box17503_10_gram1607_run24_eq)))

def box17503_10_gram1607 : Tree 11 := .close 32 0x809490a2905292a1213032a993a8a28591a4a94382a0321093a8a285a943954393814381408182a0a250215051a850a891a4a94384a1a981a3819381a0818031
private theorem box17503_10_gram1607_checked : box17503_10_gram1607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1606_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1607_run (by decide +kernel)

private def box17503_10_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1606_right.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251a941215053a891a851a850a886a784a3718387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1608_run0 : Option (Grid 11) := box17503_10_gram1608_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run0_eq : (box17503_10_gram1606_right.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251a941215053a891a851a850a886a784a3718387a184a140a1a3814381a0818031)) = box17503_10_gram1608_run0 := by decide +kernel

private def box17503_10_gram1608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1608_run0.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251a941215053a891a851a850a886a784a3))).map Grid.toRows)
private def box17503_10_gram1608_run8 : Option (Grid 11) := box17503_10_gram1608_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run8_eq : (box17503_10_gram1608_run0.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251a941215053a891a851a850a886a784a3)) = box17503_10_gram1608_run8 := by decide +kernel

private def box17503_10_gram1608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1608_run8.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251))).map Grid.toRows)
private def box17503_10_gram1608_run16 : Option (Grid 11) := box17503_10_gram1608_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run16_eq : (box17503_10_gram1608_run8.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251)) = box17503_10_gram1608_run16 := by decide +kernel

private def box17503_10_gram1608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1608_run16.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a4))).map Grid.toRows)
private def box17503_10_gram1608_run24 : Option (Grid 11) := box17503_10_gram1608_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run24_eq : (box17503_10_gram1608_run16.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a4)) = box17503_10_gram1608_run24 := by decide +kernel

private def box17503_10_gram1608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1608_run24.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a3))).map Grid.toRows)
private def box17503_10_gram1608_run32 : Option (Grid 11) := box17503_10_gram1608_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run32_eq : (box17503_10_gram1608_run24.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a3)) = box17503_10_gram1608_run32 := by decide +kernel

private def box17503_10_gram1608_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1608_run32.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a2514251))).map Grid.toRows)
private def box17503_10_gram1608_run40 : Option (Grid 11) := box17503_10_gram1608_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run40_eq : (box17503_10_gram1608_run32.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a2514251)) = box17503_10_gram1608_run40 := by decide +kernel

private def box17503_10_gram1608_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1608_run40.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a8429682953295))).map Grid.toRows)
private def box17503_10_gram1608_run48 : Option (Grid 11) := box17503_10_gram1608_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run48_eq : (box17503_10_gram1608_run40.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a8429682953295)) = box17503_10_gram1608_run48 := by decide +kernel

private def box17503_10_gram1608_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1608_run48.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180))).map Grid.toRows)
private def box17503_10_gram1608_run56 : Option (Grid 11) := box17503_10_gram1608_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run56_eq : (box17503_10_gram1608_run48.bind (run row17503Orientation.signs 8 0x205454a34293509293529052504242a14381328190819271726184212180)) = box17503_10_gram1608_run56 := by decide +kernel

private def box17503_10_gram1608_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1608_run56.bind (run row17503Orientation.signs 7 0x205454a342935092935290525042))).map Grid.toRows)
private def box17503_10_gram1608_run64 : Option (Grid 11) := box17503_10_gram1608_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1608_run64_eq : (box17503_10_gram1608_run56.bind (run row17503Orientation.signs 7 0x205454a342935092935290525042)) = box17503_10_gram1608_run64 := by decide +kernel

private theorem box17503_10_gram1608_run : box17503_10_gram1606_right.bind (run row17503Orientation.signs 71 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251a941215053a891a851a850a886a784a3718387a184a140a1a3814381a0818031) = box17503_10_gram1608_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251a941215053a891a851a850a886a784a3718387a184a140a1a3814381a0818031 box17503_10_gram1608_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251a941215053a891a851a850a886a784a3 box17503_10_gram1608_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251 box17503_10_gram1608_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a4 box17503_10_gram1608_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a3 box17503_10_gram1608_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a2514251 box17503_10_gram1608_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a8429682953295 box17503_10_gram1608_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x205454a34293509293529052504242a14381328190819271726184212180 box17503_10_gram1608_run56_eq (box17503_10_gram1608_run64_eq))))))))

def box17503_10_gram1608 : Tree 11 := .close 71 0x205454a34293509293529052504242a14381328190819271726184212180824032402130612093a842968295329591a46194a943924392a19781a25142516480215095a893a8429691a451a454a392a3a9439381438140816480321091a495a3a943605284a193814381a371a251a941215053a891a851a850a886a784a3718387a184a140a1a3814381a0818031
private theorem box17503_10_gram1608_checked : box17503_10_gram1608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1606_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1608_run (by decide +kernel)

def box17503_10_gram1606 : Tree 11 := .split 6 0x9031938191a491a8504340a1 1 8 (138186364133098) box17503_10_gram1607 box17503_10_gram1608
private theorem box17503_10_gram1606_checked : box17503_10_gram1606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1602_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1606_run box17503_10_gram1606_left_eq box17503_10_gram1606_right_eq box17503_10_gram1607_checked box17503_10_gram1608_checked

def box17503_10_gram1602 : Tree 11 := .split 10 0x54a151a454a1438153a851a851a484a1a381a031 8 10 (-86218335450391) box17503_10_gram1603 box17503_10_gram1606
private theorem box17503_10_gram1602_checked : box17503_10_gram1602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1594_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1602_run box17503_10_gram1602_left_eq box17503_10_gram1602_right_eq box17503_10_gram1603_checked box17503_10_gram1606_checked

def box17503_10_gram1594 : Tree 11 := .split 1 0x8031 1 10 (161370278254329) box17503_10_gram1595 box17503_10_gram1602
private theorem box17503_10_gram1594_checked : box17503_10_gram1594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1580_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1594_run box17503_10_gram1594_left_eq box17503_10_gram1594_right_eq box17503_10_gram1595_checked box17503_10_gram1602_checked

def box17503_10_gram1580 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1581 box17503_10_gram1594
theorem box17503_10_gram1580_checked : box17503_10_gram1580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1579_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1580_run box17503_10_gram1580_left_eq box17503_10_gram1580_right_eq box17503_10_gram1581_checked box17503_10_gram1594_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
