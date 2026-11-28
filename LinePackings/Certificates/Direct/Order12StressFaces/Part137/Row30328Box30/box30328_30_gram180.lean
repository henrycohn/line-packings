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
private def box30328_30_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram179_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_30_gram180_run0 : Option (Grid 12) := box30328_30_gram180_run0Rows.map Grid.ofRows
private theorem box30328_30_gram180_run0_eq : (box30328_30_gram179_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_30_gram180_run0 := by decide +kernel

private theorem box30328_30_gram180_run : box30328_30_gram179_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_30_gram180_run0 :=
  box30328_30_gram180_run0_eq

private def box30328_30_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram180_run0 0 0 0 5 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram180_left : Option (Grid 12) := box30328_30_gram180_leftRows.map Grid.ofRows
private theorem box30328_30_gram180_left_eq : splitChild? row30328Orientation.signs box30328_30_gram180_run0 0 0 0 5 (97240534856990) false = box30328_30_gram180_left := by decide +kernel

private def box30328_30_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram180_run0 0 0 0 5 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram180_right : Option (Grid 12) := box30328_30_gram180_rightRows.map Grid.ofRows
private theorem box30328_30_gram180_right_eq : splitChild? row30328Orientation.signs box30328_30_gram180_run0 0 0 0 5 (97240534856990) true = box30328_30_gram180_right := by decide +kernel

private def box30328_30_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram180_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_30_gram181_run0 : Option (Grid 12) := box30328_30_gram181_run0Rows.map Grid.ofRows
private theorem box30328_30_gram181_run0_eq : (box30328_30_gram180_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram181_run0 := by decide +kernel

private theorem box30328_30_gram181_run : box30328_30_gram180_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram181_run0 :=
  box30328_30_gram181_run0_eq

private def box30328_30_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram181_run0 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram181_left : Option (Grid 12) := box30328_30_gram181_leftRows.map Grid.ofRows
private theorem box30328_30_gram181_left_eq : splitChild? row30328Orientation.signs box30328_30_gram181_run0 0 0 0 7 (142149976792583) false = box30328_30_gram181_left := by decide +kernel

private def box30328_30_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram181_run0 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram181_right : Option (Grid 12) := box30328_30_gram181_rightRows.map Grid.ofRows
private theorem box30328_30_gram181_right_eq : splitChild? row30328Orientation.signs box30328_30_gram181_run0 0 0 0 7 (142149976792583) true = box30328_30_gram181_right := by decide +kernel

private def box30328_30_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram181_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_30_gram182_run0 : Option (Grid 12) := box30328_30_gram182_run0Rows.map Grid.ofRows
private theorem box30328_30_gram182_run0_eq : (box30328_30_gram181_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_30_gram182_run0 := by decide +kernel

private theorem box30328_30_gram182_run : box30328_30_gram181_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_30_gram182_run0 :=
  box30328_30_gram182_run0_eq

private def box30328_30_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram182_run0 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram182_left : Option (Grid 12) := box30328_30_gram182_leftRows.map Grid.ofRows
private theorem box30328_30_gram182_left_eq : splitChild? row30328Orientation.signs box30328_30_gram182_run0 0 0 5 7 (-189682446628139) false = box30328_30_gram182_left := by decide +kernel

private def box30328_30_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram182_run0 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram182_right : Option (Grid 12) := box30328_30_gram182_rightRows.map Grid.ofRows
private theorem box30328_30_gram182_right_eq : splitChild? row30328Orientation.signs box30328_30_gram182_run0 0 0 5 7 (-189682446628139) true = box30328_30_gram182_right := by decide +kernel

private def box30328_30_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram182_left.bind (run row30328Orientation.signs 32 0x763063203276607360726370726076206320607376206320607363b8637286b0b3a032a0865080b672b5a372a0726072b052605265b032708650b21072b58053b0525320b21053b7b073b3a032a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275))).map Grid.toRows)
private def box30328_30_gram183_run0 : Option (Grid 12) := box30328_30_gram183_run0Rows.map Grid.ofRows
private theorem box30328_30_gram183_run0_eq : (box30328_30_gram182_left.bind (run row30328Orientation.signs 32 0x763063203276607360726370726076206320607376206320607363b8637286b0b3a032a0865080b672b5a372a0726072b052605265b032708650b21072b58053b0525320b21053b7b073b3a032a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275)) = box30328_30_gram183_run0 := by decide +kernel

private def box30328_30_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram183_run0.bind (run row30328Orientation.signs 19 0x763063203276607360726370726076206320607376206320607363b8637286b0b3a032a08650))).map Grid.toRows)
private def box30328_30_gram183_run32 : Option (Grid 12) := box30328_30_gram183_run32Rows.map Grid.ofRows
private theorem box30328_30_gram183_run32_eq : (box30328_30_gram183_run0.bind (run row30328Orientation.signs 19 0x763063203276607360726370726076206320607376206320607363b8637286b0b3a032a08650)) = box30328_30_gram183_run32 := by decide +kernel

private theorem box30328_30_gram183_run : box30328_30_gram182_left.bind (run row30328Orientation.signs 51 0x763063203276607360726370726076206320607376206320607363b8637286b0b3a032a0865080b672b5a372a0726072b052605265b032708650b21072b58053b0525320b21053b7b073b3a032a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275) = box30328_30_gram183_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x763063203276607360726370726076206320607376206320607363b8637286b0b3a032a0865080b672b5a372a0726072b052605265b032708650b21072b58053b0525320b21053b7b073b3a032a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275 box30328_30_gram183_run0_eq (box30328_30_gram183_run32_eq)

def box30328_30_gram183 : Tree 12 := .close 51 0x763063203276607360726370726076206320607376206320607363b8637286b0b3a032a0865080b672b5a372a0726072b052605265b032708650b21072b58053b0525320b21053b7b073b3a032a0b073b3a26572a372a0726072b052327072b5b2a5ba75b275
private theorem box30328_30_gram183_checked : box30328_30_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram183_run (by decide +kernel)

private def box30328_30_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram182_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75))).map Grid.toRows)
private def box30328_30_gram184_run0 : Option (Grid 12) := box30328_30_gram184_run0Rows.map Grid.ofRows
private theorem box30328_30_gram184_run0_eq : (box30328_30_gram182_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75)) = box30328_30_gram184_run0 := by decide +kernel

private theorem box30328_30_gram184_run : box30328_30_gram182_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75) = box30328_30_gram184_run0 :=
  box30328_30_gram184_run0_eq

private def box30328_30_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram184_run0 0 0 0 5 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram184_left : Option (Grid 12) := box30328_30_gram184_leftRows.map Grid.ofRows
private theorem box30328_30_gram184_left_eq : splitChild? row30328Orientation.signs box30328_30_gram184_run0 0 0 0 5 (86013174373092) false = box30328_30_gram184_left := by decide +kernel

private def box30328_30_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram184_run0 0 0 0 5 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram184_right : Option (Grid 12) := box30328_30_gram184_rightRows.map Grid.ofRows
private theorem box30328_30_gram184_right_eq : splitChild? row30328Orientation.signs box30328_30_gram184_run0 0 0 0 5 (86013174373092) true = box30328_30_gram184_right := by decide +kernel

private def box30328_30_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram184_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_30_gram185_run0 : Option (Grid 12) := box30328_30_gram185_run0Rows.map Grid.ofRows
private theorem box30328_30_gram185_run0_eq : (box30328_30_gram184_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram185_run0 := by decide +kernel

private theorem box30328_30_gram185_run : box30328_30_gram184_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram185_run0 :=
  box30328_30_gram185_run0_eq

private def box30328_30_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram185_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram185_left : Option (Grid 12) := box30328_30_gram185_leftRows.map Grid.ofRows
private theorem box30328_30_gram185_left_eq : splitChild? row30328Orientation.signs box30328_30_gram185_run0 0 0 0 7 (130922616308685) false = box30328_30_gram185_left := by decide +kernel

private def box30328_30_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram185_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram185_right : Option (Grid 12) := box30328_30_gram185_rightRows.map Grid.ofRows
private theorem box30328_30_gram185_right_eq : splitChild? row30328Orientation.signs box30328_30_gram185_run0 0 0 0 7 (130922616308685) true = box30328_30_gram185_right := by decide +kernel

private def box30328_30_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram185_left.bind (run row30328Orientation.signs 20 0x10535370315053203120321053b731b771a5b3a0a12071203120b0a5b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_30_gram186_run0 : Option (Grid 12) := box30328_30_gram186_run0Rows.map Grid.ofRows
private theorem box30328_30_gram186_run0_eq : (box30328_30_gram185_left.bind (run row30328Orientation.signs 20 0x10535370315053203120321053b731b771a5b3a0a12071203120b0a5b073b3a2a372a07232707250)) = box30328_30_gram186_run0 := by decide +kernel

private theorem box30328_30_gram186_run : box30328_30_gram185_left.bind (run row30328Orientation.signs 20 0x10535370315053203120321053b731b771a5b3a0a12071203120b0a5b073b3a2a372a07232707250) = box30328_30_gram186_run0 :=
  box30328_30_gram186_run0_eq

def box30328_30_gram186 : Tree 12 := .close 20 0x10535370315053203120321053b731b771a5b3a0a12071203120b0a5b073b3a2a372a07232707250
private theorem box30328_30_gram186_checked : box30328_30_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram186_run (by decide +kernel)

private def box30328_30_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram185_right.bind (run row30328Orientation.signs 32 0x508665838653805363726072605276b165b072a0325071305320321053b731b771a5b073a0726072615265b0b3a072a0a12071203120b0a5b073a073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_30_gram187_run0 : Option (Grid 12) := box30328_30_gram187_run0Rows.map Grid.ofRows
private theorem box30328_30_gram187_run0_eq : (box30328_30_gram185_right.bind (run row30328Orientation.signs 32 0x508665838653805363726072605276b165b072a0325071305320321053b731b771a5b073a0726072615265b0b3a072a0a12071203120b0a5b073a073b3a26572a372a0726072327072507230)) = box30328_30_gram187_run0 := by decide +kernel

private def box30328_30_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram187_run0.bind (run row30328Orientation.signs 6 0x508665838653805363726072))).map Grid.toRows)
private def box30328_30_gram187_run32 : Option (Grid 12) := box30328_30_gram187_run32Rows.map Grid.ofRows
private theorem box30328_30_gram187_run32_eq : (box30328_30_gram187_run0.bind (run row30328Orientation.signs 6 0x508665838653805363726072)) = box30328_30_gram187_run32 := by decide +kernel

private theorem box30328_30_gram187_run : box30328_30_gram185_right.bind (run row30328Orientation.signs 38 0x508665838653805363726072605276b165b072a0325071305320321053b731b771a5b073a0726072615265b0b3a072a0a12071203120b0a5b073a073b3a26572a372a0726072327072507230) = box30328_30_gram187_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x508665838653805363726072605276b165b072a0325071305320321053b731b771a5b073a0726072615265b0b3a072a0a12071203120b0a5b073a073b3a26572a372a0726072327072507230 box30328_30_gram187_run0_eq (box30328_30_gram187_run32_eq)

def box30328_30_gram187 : Tree 12 := .close 38 0x508665838653805363726072605276b165b072a0325071305320321053b731b771a5b073a0726072615265b0b3a072a0a12071203120b0a5b073a073b3a26572a372a0726072327072507230
private theorem box30328_30_gram187_checked : box30328_30_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram187_run (by decide +kernel)

def box30328_30_gram185 : Tree 12 := .split 1 0x2150 0 7 (130922616308685) box30328_30_gram186 box30328_30_gram187
private theorem box30328_30_gram185_checked : box30328_30_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram184_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram185_run box30328_30_gram185_left_eq box30328_30_gram185_right_eq box30328_30_gram186_checked box30328_30_gram187_checked

private def box30328_30_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram184_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_30_gram188_run0 : Option (Grid 12) := box30328_30_gram188_run0Rows.map Grid.ofRows
private theorem box30328_30_gram188_run0_eq : (box30328_30_gram184_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_30_gram188_run0 := by decide +kernel

private theorem box30328_30_gram188_run : box30328_30_gram184_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_30_gram188_run0 :=
  box30328_30_gram188_run0_eq

private def box30328_30_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram188_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram188_left : Option (Grid 12) := box30328_30_gram188_leftRows.map Grid.ofRows
private theorem box30328_30_gram188_left_eq : splitChild? row30328Orientation.signs box30328_30_gram188_run0 0 0 0 7 (130922616308685) false = box30328_30_gram188_left := by decide +kernel

private def box30328_30_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram188_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram188_right : Option (Grid 12) := box30328_30_gram188_rightRows.map Grid.ofRows
private theorem box30328_30_gram188_right_eq : splitChild? row30328Orientation.signs box30328_30_gram188_run0 0 0 0 7 (130922616308685) true = box30328_30_gram188_right := by decide +kernel

private def box30328_30_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram188_left.bind (run row30328Orientation.signs 32 0x8063865380536372607280527632853265325320321063b853b7827672b56052873287b086b065b0b3a0b25031508730823053203120321053b731b782b680b6b073865380536072b052605265b0b3a072a0637086505310b21053b731b771a5b0736572a372a0726072b3a072a032a0a12071203120b073a372a07232707250))).map Grid.toRows)
private def box30328_30_gram189_run0 : Option (Grid 12) := box30328_30_gram189_run0Rows.map Grid.ofRows
private theorem box30328_30_gram189_run0_eq : (box30328_30_gram188_left.bind (run row30328Orientation.signs 32 0x8063865380536372607280527632853265325320321063b853b7827672b56052873287b086b065b0b3a0b25031508730823053203120321053b731b782b680b6b073865380536072b052605265b0b3a072a0637086505310b21053b731b771a5b0736572a372a0726072b3a072a032a0a12071203120b073a372a07232707250)) = box30328_30_gram189_run0 := by decide +kernel

private def box30328_30_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram189_run0.bind (run row30328Orientation.signs 32 0x8063865380536372607280527632853265325320321063b853b7827672b56052873287b086b065b0b3a0b25031508730823053203120321053b731b782b680b6))).map Grid.toRows)
private def box30328_30_gram189_run32 : Option (Grid 12) := box30328_30_gram189_run32Rows.map Grid.ofRows
private theorem box30328_30_gram189_run32_eq : (box30328_30_gram189_run0.bind (run row30328Orientation.signs 32 0x8063865380536372607280527632853265325320321063b853b7827672b56052873287b086b065b0b3a0b25031508730823053203120321053b731b782b680b6)) = box30328_30_gram189_run32 := by decide +kernel

private theorem box30328_30_gram189_run : box30328_30_gram188_left.bind (run row30328Orientation.signs 64 0x8063865380536372607280527632853265325320321063b853b7827672b56052873287b086b065b0b3a0b25031508730823053203120321053b731b782b680b6b073865380536072b052605265b0b3a072a0637086505310b21053b731b771a5b0736572a372a0726072b3a072a032a0a12071203120b073a372a07232707250) = box30328_30_gram189_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x8063865380536372607280527632853265325320321063b853b7827672b56052873287b086b065b0b3a0b25031508730823053203120321053b731b782b680b6b073865380536072b052605265b0b3a072a0637086505310b21053b731b771a5b0736572a372a0726072b3a072a032a0a12071203120b073a372a07232707250 box30328_30_gram189_run0_eq (box30328_30_gram189_run32_eq)

def box30328_30_gram189 : Tree 12 := .close 64 0x8063865380536372607280527632853265325320321063b853b7827672b56052873287b086b065b0b3a0b25031508730823053203120321053b731b782b680b6b073865380536072b052605265b0b3a072a0637086505310b21053b731b771a5b0736572a372a0726072b3a072a032a0a12071203120b073a372a07232707250
private theorem box30328_30_gram189_checked : box30328_30_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram189_run (by decide +kernel)

private def box30328_30_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram188_right.bind (run row30328Orientation.signs 32 0x763063b860738653637265b05320321063b853b731b771a5b0738653607265b065a0b3a072a0637086505320a1207120312053b7b3a7b073a073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_30_gram190_run0 : Option (Grid 12) := box30328_30_gram190_run0Rows.map Grid.ofRows
private theorem box30328_30_gram190_run0_eq : (box30328_30_gram188_right.bind (run row30328Orientation.signs 32 0x763063b860738653637265b05320321063b853b731b771a5b0738653607265b065a0b3a072a0637086505320a1207120312053b7b3a7b073a073b3a26572a372a0726072327072507230)) = box30328_30_gram190_run0 := by decide +kernel

private def box30328_30_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram190_run0.bind (run row30328Orientation.signs 5 0x763063b8607386536372))).map Grid.toRows)
private def box30328_30_gram190_run32 : Option (Grid 12) := box30328_30_gram190_run32Rows.map Grid.ofRows
private theorem box30328_30_gram190_run32_eq : (box30328_30_gram190_run0.bind (run row30328Orientation.signs 5 0x763063b8607386536372)) = box30328_30_gram190_run32 := by decide +kernel

private theorem box30328_30_gram190_run : box30328_30_gram188_right.bind (run row30328Orientation.signs 37 0x763063b860738653637265b05320321063b853b731b771a5b0738653607265b065a0b3a072a0637086505320a1207120312053b7b3a7b073a073b3a26572a372a0726072327072507230) = box30328_30_gram190_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x763063b860738653637265b05320321063b853b731b771a5b0738653607265b065a0b3a072a0637086505320a1207120312053b7b3a7b073a073b3a26572a372a0726072327072507230 box30328_30_gram190_run0_eq (box30328_30_gram190_run32_eq)

def box30328_30_gram190 : Tree 12 := .close 37 0x763063b860738653637265b05320321063b853b731b771a5b0738653607265b065a0b3a072a0637086505320a1207120312053b7b3a7b073a073b3a26572a372a0726072327072507230
private theorem box30328_30_gram190_checked : box30328_30_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram190_run (by decide +kernel)

def box30328_30_gram188 : Tree 12 := .split 2 0xb0522150 0 7 (130922616308685) box30328_30_gram189 box30328_30_gram190
private theorem box30328_30_gram188_checked : box30328_30_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram184_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram188_run box30328_30_gram188_left_eq box30328_30_gram188_right_eq box30328_30_gram189_checked box30328_30_gram190_checked

def box30328_30_gram184 : Tree 12 := .split 5 0xb3a7a372b2a7b2a5ba75 0 5 (86013174373092) box30328_30_gram185 box30328_30_gram188
private theorem box30328_30_gram184_checked : box30328_30_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram184_run box30328_30_gram184_left_eq box30328_30_gram184_right_eq box30328_30_gram185_checked box30328_30_gram188_checked

def box30328_30_gram182 : Tree 12 := .split 2 0x63723270 5 7 (-189682446628139) box30328_30_gram183 box30328_30_gram184
private theorem box30328_30_gram182_checked : box30328_30_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram182_run box30328_30_gram182_left_eq box30328_30_gram182_right_eq box30328_30_gram183_checked box30328_30_gram184_checked

private def box30328_30_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram181_right.bind (run row30328Orientation.signs 32 0x763063b86073865363725372b3a0327072607620652063b853b7b065607386537562605265b063b853b7b073b3a08650b073b3a260a2b0526052b2a7a0738073ba726572a37263725372a07232707230))).map Grid.toRows)
private def box30328_30_gram191_run0 : Option (Grid 12) := box30328_30_gram191_run0Rows.map Grid.ofRows
private theorem box30328_30_gram191_run0_eq : (box30328_30_gram181_right.bind (run row30328Orientation.signs 32 0x763063b86073865363725372b3a0327072607620652063b853b7b065607386537562605265b063b853b7b073b3a08650b073b3a260a2b0526052b2a7a0738073ba726572a37263725372a07232707230)) = box30328_30_gram191_run0 := by decide +kernel

private def box30328_30_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram191_run0.bind (run row30328Orientation.signs 8 0x763063b86073865363725372b3a03270))).map Grid.toRows)
private def box30328_30_gram191_run32 : Option (Grid 12) := box30328_30_gram191_run32Rows.map Grid.ofRows
private theorem box30328_30_gram191_run32_eq : (box30328_30_gram191_run0.bind (run row30328Orientation.signs 8 0x763063b86073865363725372b3a03270)) = box30328_30_gram191_run32 := by decide +kernel

private theorem box30328_30_gram191_run : box30328_30_gram181_right.bind (run row30328Orientation.signs 40 0x763063b86073865363725372b3a0327072607620652063b853b7b065607386537562605265b063b853b7b073b3a08650b073b3a260a2b0526052b2a7a0738073ba726572a37263725372a07232707230) = box30328_30_gram191_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x763063b86073865363725372b3a0327072607620652063b853b7b065607386537562605265b063b853b7b073b3a08650b073b3a260a2b0526052b2a7a0738073ba726572a37263725372a07232707230 box30328_30_gram191_run0_eq (box30328_30_gram191_run32_eq)

def box30328_30_gram191 : Tree 12 := .close 40 0x763063b86073865363725372b3a0327072607620652063b853b7b065607386537562605265b063b853b7b073b3a08650b073b3a260a2b0526052b2a7a0738073ba726572a37263725372a07232707230
private theorem box30328_30_gram191_checked : box30328_30_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram181_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram191_run (by decide +kernel)

def box30328_30_gram181 : Tree 12 := .split 1 0x2150 0 7 (142149976792583) box30328_30_gram182 box30328_30_gram191
private theorem box30328_30_gram181_checked : box30328_30_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram181_run box30328_30_gram181_left_eq box30328_30_gram181_right_eq box30328_30_gram182_checked box30328_30_gram191_checked

private theorem box30328_30_gram192_run : box30328_30_gram180_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram180_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram180_right

private def box30328_30_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram180_right 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram192_left : Option (Grid 12) := box30328_30_gram192_leftRows.map Grid.ofRows
private theorem box30328_30_gram192_left_eq : splitChild? row30328Orientation.signs box30328_30_gram180_right 0 0 0 7 (142149976792583) false = box30328_30_gram192_left := by decide +kernel

private def box30328_30_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram180_right 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram192_right : Option (Grid 12) := box30328_30_gram192_rightRows.map Grid.ofRows
private theorem box30328_30_gram192_right_eq : splitChild? row30328Orientation.signs box30328_30_gram180_right 0 0 0 7 (142149976792583) true = box30328_30_gram192_right := by decide +kernel

private def box30328_30_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram192_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_30_gram193_run0 : Option (Grid 12) := box30328_30_gram193_run0Rows.map Grid.ofRows
private theorem box30328_30_gram193_run0_eq : (box30328_30_gram192_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_30_gram193_run0 := by decide +kernel

private theorem box30328_30_gram193_run : box30328_30_gram192_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_30_gram193_run0 :=
  box30328_30_gram193_run0_eq

private def box30328_30_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram193_run0 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram193_left : Option (Grid 12) := box30328_30_gram193_leftRows.map Grid.ofRows
private theorem box30328_30_gram193_left_eq : splitChild? row30328Orientation.signs box30328_30_gram193_run0 0 0 5 7 (-189682446628139) false = box30328_30_gram193_left := by decide +kernel

private def box30328_30_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram193_run0 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram193_right : Option (Grid 12) := box30328_30_gram193_rightRows.map Grid.ofRows
private theorem box30328_30_gram193_right_eq : splitChild? row30328Orientation.signs box30328_30_gram193_run0 0 0 5 7 (-189682446628139) true = box30328_30_gram193_right := by decide +kernel

private def box30328_30_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram193_left.bind (run row30328Orientation.signs 32 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a032a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250))).map Grid.toRows)
private def box30328_30_gram194_run0 : Option (Grid 12) := box30328_30_gram194_run0Rows.map Grid.ofRows
private theorem box30328_30_gram194_run0_eq : (box30328_30_gram193_left.bind (run row30328Orientation.signs 32 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a032a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250)) = box30328_30_gram194_run0 := by decide +kernel

private def box30328_30_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram194_run0.bind (run row30328Orientation.signs 9 0x207672b5b265607370637630652063b86073))).map Grid.toRows)
private def box30328_30_gram194_run32 : Option (Grid 12) := box30328_30_gram194_run32Rows.map Grid.ofRows
private theorem box30328_30_gram194_run32_eq : (box30328_30_gram194_run0.bind (run row30328Orientation.signs 9 0x207672b5b265607370637630652063b86073)) = box30328_30_gram194_run32 := by decide +kernel

private theorem box30328_30_gram194_run : box30328_30_gram193_left.bind (run row30328Orientation.signs 41 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a032a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250) = box30328_30_gram194_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a032a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250 box30328_30_gram194_run0_eq (box30328_30_gram194_run32_eq)

def box30328_30_gram194 : Tree 12 := .close 41 0x207672b5b265607370637630652063b86073865363707630652063b86073865363b8865365b063b853b7b0735372b3a032a063708650b073a372a072b05260523270b3a772b5b2a5ba75b2756572a3727250
private theorem box30328_30_gram194_checked : box30328_30_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram193_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram194_run (by decide +kernel)

private def box30328_30_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram193_right.bind (run row30328Orientation.signs 6 0x71a5b2a7a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram195_run0 : Option (Grid 12) := box30328_30_gram195_run0Rows.map Grid.ofRows
private theorem box30328_30_gram195_run0_eq : (box30328_30_gram193_right.bind (run row30328Orientation.signs 6 0x71a5b2a7a1b5b2a5b0a5ba75)) = box30328_30_gram195_run0 := by decide +kernel

private theorem box30328_30_gram195_run : box30328_30_gram193_right.bind (run row30328Orientation.signs 6 0x71a5b2a7a1b5b2a5b0a5ba75) = box30328_30_gram195_run0 :=
  box30328_30_gram195_run0_eq

private def box30328_30_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram195_run0 0 0 0 5 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram195_left : Option (Grid 12) := box30328_30_gram195_leftRows.map Grid.ofRows
private theorem box30328_30_gram195_left_eq : splitChild? row30328Orientation.signs box30328_30_gram195_run0 0 0 0 5 (108467895340888) false = box30328_30_gram195_left := by decide +kernel

private def box30328_30_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram195_run0 0 0 0 5 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram195_right : Option (Grid 12) := box30328_30_gram195_rightRows.map Grid.ofRows
private theorem box30328_30_gram195_right_eq : splitChild? row30328Orientation.signs box30328_30_gram195_run0 0 0 0 5 (108467895340888) true = box30328_30_gram195_right := by decide +kernel

private def box30328_30_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram195_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_30_gram196_run0 : Option (Grid 12) := box30328_30_gram196_run0Rows.map Grid.ofRows
private theorem box30328_30_gram196_run0_eq : (box30328_30_gram195_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_30_gram196_run0 := by decide +kernel

private theorem box30328_30_gram196_run : box30328_30_gram195_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_30_gram196_run0 :=
  box30328_30_gram196_run0_eq

private def box30328_30_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram196_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram196_left : Option (Grid 12) := box30328_30_gram196_leftRows.map Grid.ofRows
private theorem box30328_30_gram196_left_eq : splitChild? row30328Orientation.signs box30328_30_gram196_run0 0 0 0 7 (130922616308685) false = box30328_30_gram196_left := by decide +kernel

private def box30328_30_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram196_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram196_right : Option (Grid 12) := box30328_30_gram196_rightRows.map Grid.ofRows
private theorem box30328_30_gram196_right_eq : splitChild? row30328Orientation.signs box30328_30_gram196_run0 0 0 0 7 (130922616308685) true = box30328_30_gram196_right := by decide +kernel

private def box30328_30_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram196_left.bind (run row30328Orientation.signs 32 0x8653538263727632853265327260321063b882766073873287b086b0825031508230321063b853b782b680b672b531a5b073865380536572a3726372607265b0b3708650b2505320321063b853b731b772b5b07365726072b052b3a072a0865071203120b210321031b771a5b0736572a372a0726072b3a072a032a0a12071203120a372a07232707250))).map Grid.toRows)
private def box30328_30_gram197_run0 : Option (Grid 12) := box30328_30_gram197_run0Rows.map Grid.ofRows
private theorem box30328_30_gram197_run0_eq : (box30328_30_gram196_left.bind (run row30328Orientation.signs 32 0x8653538263727632853265327260321063b882766073873287b086b0825031508230321063b853b782b680b672b531a5b073865380536572a3726372607265b0b3708650b2505320321063b853b731b772b5b07365726072b052b3a072a0865071203120b210321031b771a5b0736572a372a0726072b3a072a032a0a12071203120a372a07232707250)) = box30328_30_gram197_run0 := by decide +kernel

private def box30328_30_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram197_run0.bind (run row30328Orientation.signs 32 0x8653538263727632853265327260321063b882766073873287b086b0825031508230321063b853b782b680b672b531a5b073865380536572a3726372607265b0b3708650b25053203210))).map Grid.toRows)
private def box30328_30_gram197_run32 : Option (Grid 12) := box30328_30_gram197_run32Rows.map Grid.ofRows
private theorem box30328_30_gram197_run32_eq : (box30328_30_gram197_run0.bind (run row30328Orientation.signs 32 0x8653538263727632853265327260321063b882766073873287b086b0825031508230321063b853b782b680b672b531a5b073865380536572a3726372607265b0b3708650b25053203210)) = box30328_30_gram197_run32 := by decide +kernel

private def box30328_30_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram197_run32.bind (run row30328Orientation.signs 5 0x86535382637276328532))).map Grid.toRows)
private def box30328_30_gram197_run64 : Option (Grid 12) := box30328_30_gram197_run64Rows.map Grid.ofRows
private theorem box30328_30_gram197_run64_eq : (box30328_30_gram197_run32.bind (run row30328Orientation.signs 5 0x86535382637276328532)) = box30328_30_gram197_run64 := by decide +kernel

private theorem box30328_30_gram197_run : box30328_30_gram196_left.bind (run row30328Orientation.signs 69 0x8653538263727632853265327260321063b882766073873287b086b0825031508230321063b853b782b680b672b531a5b073865380536572a3726372607265b0b3708650b2505320321063b853b731b772b5b07365726072b052b3a072a0865071203120b210321031b771a5b0736572a372a0726072b3a072a032a0a12071203120a372a07232707250) = box30328_30_gram197_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x8653538263727632853265327260321063b882766073873287b086b0825031508230321063b853b782b680b672b531a5b073865380536572a3726372607265b0b3708650b2505320321063b853b731b772b5b07365726072b052b3a072a0865071203120b210321031b771a5b0736572a372a0726072b3a072a032a0a12071203120a372a07232707250 box30328_30_gram197_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x8653538263727632853265327260321063b882766073873287b086b0825031508230321063b853b782b680b672b531a5b073865380536572a3726372607265b0b3708650b25053203210 box30328_30_gram197_run32_eq (box30328_30_gram197_run64_eq))

def box30328_30_gram197 : Tree 12 := .close 69 0x8653538263727632853265327260321063b882766073873287b086b0825031508230321063b853b782b680b672b531a5b073865380536572a3726372607265b0b3708650b2505320321063b853b731b772b5b07365726072b052b3a072a0865071203120b210321031b771a5b0736572a372a0726072b3a072a032a0a12071203120a372a07232707250
private theorem box30328_30_gram197_checked : box30328_30_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram196_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram197_run (by decide +kernel)

private def box30328_30_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram196_right.bind (run row30328Orientation.signs 24 0x70636072763063b872b58653605265b063708650b2505320b21053b7b0736052b3a0a0736572a372a072327072507230))).map Grid.toRows)
private def box30328_30_gram198_run0 : Option (Grid 12) := box30328_30_gram198_run0Rows.map Grid.ofRows
private theorem box30328_30_gram198_run0_eq : (box30328_30_gram196_right.bind (run row30328Orientation.signs 24 0x70636072763063b872b58653605265b063708650b2505320b21053b7b0736052b3a0a0736572a372a072327072507230)) = box30328_30_gram198_run0 := by decide +kernel

private theorem box30328_30_gram198_run : box30328_30_gram196_right.bind (run row30328Orientation.signs 24 0x70636072763063b872b58653605265b063708650b2505320b21053b7b0736052b3a0a0736572a372a072327072507230) = box30328_30_gram198_run0 :=
  box30328_30_gram198_run0_eq

def box30328_30_gram198 : Tree 12 := .close 24 0x70636072763063b872b58653605265b063708650b2505320b21053b7b0736052b3a0a0736572a372a072327072507230
private theorem box30328_30_gram198_checked : box30328_30_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram196_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram198_run (by decide +kernel)

def box30328_30_gram196 : Tree 12 := .split 2 0xb0522150 0 7 (130922616308685) box30328_30_gram197 box30328_30_gram198
private theorem box30328_30_gram196_checked : box30328_30_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram195_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram196_run box30328_30_gram196_left_eq box30328_30_gram196_right_eq box30328_30_gram197_checked box30328_30_gram198_checked

private def box30328_30_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram195_right.bind (run row30328Orientation.signs 32 0xb073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120b0a5a372a072b052327072502150))).map Grid.toRows)
private def box30328_30_gram199_run0 : Option (Grid 12) := box30328_30_gram199_run0Rows.map Grid.ofRows
private theorem box30328_30_gram199_run0_eq : (box30328_30_gram195_right.bind (run row30328Orientation.signs 32 0xb073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120b0a5a372a072b052327072502150)) = box30328_30_gram199_run0 := by decide +kernel

private def box30328_30_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram199_run0.bind (run row30328Orientation.signs 16 0xb073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210))).map Grid.toRows)
private def box30328_30_gram199_run32 : Option (Grid 12) := box30328_30_gram199_run32Rows.map Grid.ofRows
private theorem box30328_30_gram199_run32_eq : (box30328_30_gram199_run0.bind (run row30328Orientation.signs 16 0xb073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210)) = box30328_30_gram199_run32 := by decide +kernel

private theorem box30328_30_gram199_run : box30328_30_gram195_right.bind (run row30328Orientation.signs 48 0xb073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120b0a5a372a072b052327072502150) = box30328_30_gram199_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0xb073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120b0a5a372a072b052327072502150 box30328_30_gram199_run0_eq (box30328_30_gram199_run32_eq)

private def box30328_30_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram199_run32 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram199_left : Option (Grid 12) := box30328_30_gram199_leftRows.map Grid.ofRows
private theorem box30328_30_gram199_left_eq : splitChild? row30328Orientation.signs box30328_30_gram199_run32 0 0 0 7 (130922616308685) false = box30328_30_gram199_left := by decide +kernel

private def box30328_30_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram199_run32 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram199_right : Option (Grid 12) := box30328_30_gram199_rightRows.map Grid.ofRows
private theorem box30328_30_gram199_right_eq : splitChild? row30328Orientation.signs box30328_30_gram199_run32 0 0 0 7 (130922616308685) true = box30328_30_gram199_right := by decide +kernel

private def box30328_30_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram199_left.bind (run row30328Orientation.signs 32 0x876565838563538263728732327072607620652063b88276607386538253873287b0873082305320321063b882b680b631a5807387538653a372607265b063705320321063b872b531a5a3726072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a0b2505320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052b3a0327072507120b210))).map Grid.toRows)
private def box30328_30_gram200_run0 : Option (Grid 12) := box30328_30_gram200_run0Rows.map Grid.ofRows
private theorem box30328_30_gram200_run0_eq : (box30328_30_gram199_left.bind (run row30328Orientation.signs 32 0x876565838563538263728732327072607620652063b88276607386538253873287b0873082305320321063b882b680b631a5807387538653a372607265b063705320321063b872b531a5a3726072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a0b2505320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052b3a0327072507120b210)) = box30328_30_gram200_run0 := by decide +kernel

private def box30328_30_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram200_run0.bind (run row30328Orientation.signs 32 0x876565838563538263728732327072607620652063b88276607386538253873287b0873082305320321063b882b680b631a5807387538653a372607265b063705320321063b872b531a5a3726072605265b08650b25053203210))).map Grid.toRows)
private def box30328_30_gram200_run32 : Option (Grid 12) := box30328_30_gram200_run32Rows.map Grid.ofRows
private theorem box30328_30_gram200_run32_eq : (box30328_30_gram200_run0.bind (run row30328Orientation.signs 32 0x876565838563538263728732327072607620652063b88276607386538253873287b0873082305320321063b882b680b631a5807387538653a372607265b063705320321063b872b531a5a3726072605265b08650b25053203210)) = box30328_30_gram200_run32 := by decide +kernel

private def box30328_30_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram200_run32.bind (run row30328Orientation.signs 13 0x876565838563538263728732327072607620652063b882766073))).map Grid.toRows)
private def box30328_30_gram200_run64 : Option (Grid 12) := box30328_30_gram200_run64Rows.map Grid.ofRows
private theorem box30328_30_gram200_run64_eq : (box30328_30_gram200_run32.bind (run row30328Orientation.signs 13 0x876565838563538263728732327072607620652063b882766073)) = box30328_30_gram200_run64 := by decide +kernel

private theorem box30328_30_gram200_run : box30328_30_gram199_left.bind (run row30328Orientation.signs 77 0x876565838563538263728732327072607620652063b88276607386538253873287b0873082305320321063b882b680b631a5807387538653a372607265b063705320321063b872b531a5a3726072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a0b2505320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052b3a0327072507120b210) = box30328_30_gram200_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x876565838563538263728732327072607620652063b88276607386538253873287b0873082305320321063b882b680b631a5807387538653a372607265b063705320321063b872b531a5a3726072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a0b2505320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052b3a0327072507120b210 box30328_30_gram200_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x876565838563538263728732327072607620652063b88276607386538253873287b0873082305320321063b882b680b631a5807387538653a372607265b063705320321063b872b531a5a3726072605265b08650b25053203210 box30328_30_gram200_run32_eq (box30328_30_gram200_run64_eq))

def box30328_30_gram200 : Tree 12 := .close 77 0x876565838563538263728732327072607620652063b88276607386538253873287b0873082305320321063b882b680b631a5807387538653a372607265b063705320321063b872b531a5a3726072605265b08650b2505320321053b731b772b5b07380738753b05265b0b3a0b2505320b210321053b731b7b073b0526052b3a0b21071a5b0736572a372a172a072b052b3a0327072507120b210
private theorem box30328_30_gram200_checked : box30328_30_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram199_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram200_run (by decide +kernel)

private def box30328_30_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram199_right.bind (run row30328Orientation.signs 19 0x763063b88653537265b0637063b853b7b0736052b3a032a086506572a372a072607272507230))).map Grid.toRows)
private def box30328_30_gram201_run0 : Option (Grid 12) := box30328_30_gram201_run0Rows.map Grid.ofRows
private theorem box30328_30_gram201_run0_eq : (box30328_30_gram199_right.bind (run row30328Orientation.signs 19 0x763063b88653537265b0637063b853b7b0736052b3a032a086506572a372a072607272507230)) = box30328_30_gram201_run0 := by decide +kernel

private theorem box30328_30_gram201_run : box30328_30_gram199_right.bind (run row30328Orientation.signs 19 0x763063b88653537265b0637063b853b7b0736052b3a032a086506572a372a072607272507230) = box30328_30_gram201_run0 :=
  box30328_30_gram201_run0_eq

def box30328_30_gram201 : Tree 12 := .close 19 0x763063b88653537265b0637063b853b7b0736052b3a032a086506572a372a072607272507230
private theorem box30328_30_gram201_checked : box30328_30_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram199_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram201_run (by decide +kernel)

def box30328_30_gram199 : Tree 12 := .split 48 0xb073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120b0a5a372a072b052327072502150 0 7 (130922616308685) box30328_30_gram200 box30328_30_gram201
private theorem box30328_30_gram199_checked : box30328_30_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram199_run box30328_30_gram199_left_eq box30328_30_gram199_right_eq box30328_30_gram200_checked box30328_30_gram201_checked

def box30328_30_gram195 : Tree 12 := .split 6 0x71a5b2a7a1b5b2a5b0a5ba75 0 5 (108467895340888) box30328_30_gram196 box30328_30_gram199
private theorem box30328_30_gram195_checked : box30328_30_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram195_run box30328_30_gram195_left_eq box30328_30_gram195_right_eq box30328_30_gram196_checked box30328_30_gram199_checked

def box30328_30_gram193 : Tree 12 := .split 2 0x63723270 5 7 (-189682446628139) box30328_30_gram194 box30328_30_gram195
private theorem box30328_30_gram193_checked : box30328_30_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram192_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram193_run box30328_30_gram193_left_eq box30328_30_gram193_right_eq box30328_30_gram194_checked box30328_30_gram195_checked

private def box30328_30_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram192_right.bind (run row30328Orientation.signs 29 0x763063b860738653605265a0b3a063a063b853b7b073b0526052b3a08650b2a7b0a7b0a5a0738073a6726572a3725372a0726072327072507230))).map Grid.toRows)
private def box30328_30_gram202_run0 : Option (Grid 12) := box30328_30_gram202_run0Rows.map Grid.ofRows
private theorem box30328_30_gram202_run0_eq : (box30328_30_gram192_right.bind (run row30328Orientation.signs 29 0x763063b860738653605265a0b3a063a063b853b7b073b0526052b3a08650b2a7b0a7b0a5a0738073a6726572a3725372a0726072327072507230)) = box30328_30_gram202_run0 := by decide +kernel

private theorem box30328_30_gram202_run : box30328_30_gram192_right.bind (run row30328Orientation.signs 29 0x763063b860738653605265a0b3a063a063b853b7b073b0526052b3a08650b2a7b0a7b0a5a0738073a6726572a3725372a0726072327072507230) = box30328_30_gram202_run0 :=
  box30328_30_gram202_run0_eq

def box30328_30_gram202 : Tree 12 := .close 29 0x763063b860738653605265a0b3a063a063b853b7b073b0526052b3a08650b2a7b0a7b0a5a0738073a6726572a3725372a0726072327072507230
private theorem box30328_30_gram202_checked : box30328_30_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram202_run (by decide +kernel)

def box30328_30_gram192 : Tree 12 := .split 0 0x0 0 7 (142149976792583) box30328_30_gram193 box30328_30_gram202
private theorem box30328_30_gram192_checked : box30328_30_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram192_run box30328_30_gram192_left_eq box30328_30_gram192_right_eq box30328_30_gram193_checked box30328_30_gram202_checked

def box30328_30_gram180 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (97240534856990) box30328_30_gram181 box30328_30_gram192
theorem box30328_30_gram180_checked : box30328_30_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram180_run box30328_30_gram180_left_eq box30328_30_gram180_right_eq box30328_30_gram181_checked box30328_30_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
