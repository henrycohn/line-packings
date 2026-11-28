module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram323_run : box17503_11_gram322_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram322_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram322_left

private def box17503_11_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram322_left 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram323_left : Option (Grid 11) := box17503_11_gram323_leftRows.map Grid.ofRows
private theorem box17503_11_gram323_left_eq : splitChild? row17503Orientation.signs box17503_11_gram322_left 0 0 8 10 (-124518222493662) false = box17503_11_gram323_left := by decide +kernel

private def box17503_11_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram322_left 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram323_right : Option (Grid 11) := box17503_11_gram323_rightRows.map Grid.ofRows
private theorem box17503_11_gram323_right_eq : splitChild? row17503Orientation.signs box17503_11_gram322_left 0 0 8 10 (-124518222493662) true = box17503_11_gram323_right := by decide +kernel

private def box17503_11_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram323_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram324_run0 : Option (Grid 11) := box17503_11_gram324_run0Rows.map Grid.ofRows
private theorem box17503_11_gram324_run0_eq : (box17503_11_gram323_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram324_run0 := by decide +kernel

private theorem box17503_11_gram324_run : box17503_11_gram323_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_11_gram324_run0 :=
  box17503_11_gram324_run0_eq

private def box17503_11_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram324_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram324_left : Option (Grid 11) := box17503_11_gram324_leftRows.map Grid.ofRows
private theorem box17503_11_gram324_left_eq : splitChild? row17503Orientation.signs box17503_11_gram324_run0 0 0 1 8 (175158244879040) false = box17503_11_gram324_left := by decide +kernel

private def box17503_11_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram324_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram324_right : Option (Grid 11) := box17503_11_gram324_rightRows.map Grid.ofRows
private theorem box17503_11_gram324_right_eq : splitChild? row17503Orientation.signs box17503_11_gram324_run0 0 0 1 8 (175158244879040) true = box17503_11_gram324_right := by decide +kernel

private def box17503_11_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram324_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_11_gram325_run0 : Option (Grid 11) := box17503_11_gram325_run0Rows.map Grid.ofRows
private theorem box17503_11_gram325_run0_eq : (box17503_11_gram324_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_11_gram325_run0 := by decide +kernel

private theorem box17503_11_gram325_run : box17503_11_gram324_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_11_gram325_run0 :=
  box17503_11_gram325_run0_eq

private def box17503_11_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram325_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram325_left : Option (Grid 11) := box17503_11_gram325_leftRows.map Grid.ofRows
private theorem box17503_11_gram325_left_eq : splitChild? row17503Orientation.signs box17503_11_gram325_run0 0 0 1 10 (62136645636465) false = box17503_11_gram325_left := by decide +kernel

private def box17503_11_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram325_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram325_right : Option (Grid 11) := box17503_11_gram325_rightRows.map Grid.ofRows
private theorem box17503_11_gram325_right_eq : splitChild? row17503Orientation.signs box17503_11_gram325_run0 0 0 1 10 (62136645636465) true = box17503_11_gram325_right := by decide +kernel

private def box17503_11_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram325_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram326_run0 : Option (Grid 11) := box17503_11_gram326_run0Rows.map Grid.ofRows
private theorem box17503_11_gram326_run0_eq : (box17503_11_gram325_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram326_run0 := by decide +kernel

private theorem box17503_11_gram326_run : box17503_11_gram325_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram326_run0 :=
  box17503_11_gram326_run0_eq

private def box17503_11_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram326_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram326_left : Option (Grid 11) := box17503_11_gram326_leftRows.map Grid.ofRows
private theorem box17503_11_gram326_left_eq : splitChild? row17503Orientation.signs box17503_11_gram326_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram326_left := by decide +kernel

private def box17503_11_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram326_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram326_right : Option (Grid 11) := box17503_11_gram326_rightRows.map Grid.ofRows
private theorem box17503_11_gram326_right_eq : splitChild? row17503Orientation.signs box17503_11_gram326_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram326_right := by decide +kernel

private def box17503_11_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram326_left.bind (run row17503Orientation.signs 8 0x90839381512050a8a285918484a1a081))).map Grid.toRows)
private def box17503_11_gram327_run0 : Option (Grid 11) := box17503_11_gram327_run0Rows.map Grid.ofRows
private theorem box17503_11_gram327_run0_eq : (box17503_11_gram326_left.bind (run row17503Orientation.signs 8 0x90839381512050a8a285918484a1a081)) = box17503_11_gram327_run0 := by decide +kernel

private theorem box17503_11_gram327_run : box17503_11_gram326_left.bind (run row17503Orientation.signs 8 0x90839381512050a8a285918484a1a081) = box17503_11_gram327_run0 :=
  box17503_11_gram327_run0_eq

private def box17503_11_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram327_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram327_left : Option (Grid 11) := box17503_11_gram327_leftRows.map Grid.ofRows
private theorem box17503_11_gram327_left_eq : splitChild? row17503Orientation.signs box17503_11_gram327_run0 0 0 1 8 (163049309957412) false = box17503_11_gram327_left := by decide +kernel

private def box17503_11_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram327_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram327_right : Option (Grid 11) := box17503_11_gram327_rightRows.map Grid.ofRows
private theorem box17503_11_gram327_right_eq : splitChild? row17503Orientation.signs box17503_11_gram327_run0 0 0 1 8 (163049309957412) true = box17503_11_gram327_right := by decide +kernel

private def box17503_11_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram327_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a89184908384a1a0818031))).map Grid.toRows)
private def box17503_11_gram328_run0 : Option (Grid 11) := box17503_11_gram328_run0Rows.map Grid.ofRows
private theorem box17503_11_gram328_run0_eq : (box17503_11_gram327_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a89184908384a1a0818031)) = box17503_11_gram328_run0 := by decide +kernel

private def box17503_11_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram328_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251))).map Grid.toRows)
private def box17503_11_gram328_run8 : Option (Grid 11) := box17503_11_gram328_run8Rows.map Grid.ofRows
private theorem box17503_11_gram328_run8_eq : (box17503_11_gram328_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251)) = box17503_11_gram328_run8 := by decide +kernel

private theorem box17503_11_gram328_run : box17503_11_gram327_left.bind (run row17503Orientation.signs 14 0xa21021a9927697a172a1a25121a0a98051a89184908384a1a0818031) = box17503_11_gram328_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a172a1a25121a0a98051a89184908384a1a0818031 box17503_11_gram328_run0_eq (box17503_11_gram328_run8_eq)

def box17503_11_gram328 : Tree 11 := .close 14 0xa21021a9927697a172a1a25121a0a98051a89184908384a1a0818031
private theorem box17503_11_gram328_checked : box17503_11_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram327_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram328_run (by decide +kernel)

private def box17503_11_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram327_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram329_run0 : Option (Grid 11) := box17503_11_gram329_run0Rows.map Grid.ofRows
private theorem box17503_11_gram329_run0_eq : (box17503_11_gram327_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031)) = box17503_11_gram329_run0 := by decide +kernel

private def box17503_11_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram329_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1))).map Grid.toRows)
private def box17503_11_gram329_run8 : Option (Grid 11) := box17503_11_gram329_run8Rows.map Grid.ofRows
private theorem box17503_11_gram329_run8_eq : (box17503_11_gram329_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1)) = box17503_11_gram329_run8 := by decide +kernel

private theorem box17503_11_gram329_run : box17503_11_gram327_right.bind (run row17503Orientation.signs 13 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031) = box17503_11_gram329_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031 box17503_11_gram329_run0_eq (box17503_11_gram329_run8_eq)

def box17503_11_gram329 : Tree 11 := .close 13 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031
private theorem box17503_11_gram329_checked : box17503_11_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram327_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram329_run (by decide +kernel)

def box17503_11_gram327 : Tree 11 := .split 8 0x90839381512050a8a285918484a1a081 1 8 (163049309957412) box17503_11_gram328 box17503_11_gram329
private theorem box17503_11_gram327_checked : box17503_11_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram326_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram327_run box17503_11_gram327_left_eq box17503_11_gram327_right_eq box17503_11_gram328_checked box17503_11_gram329_checked

private def box17503_11_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram326_right.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a0518782a575a19781a25151a887a14381512050a8a9849384918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram330_run0 : Option (Grid 11) := box17503_11_gram330_run0Rows.map Grid.ofRows
private theorem box17503_11_gram330_run0_eq : (box17503_11_gram326_right.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a0518782a575a19781a25151a887a14381512050a8a9849384918487a384a1a381a081)) = box17503_11_gram330_run0 := by decide +kernel

private def box17503_11_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram330_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a0518782a575a19781a25151a887a143815120))).map Grid.toRows)
private def box17503_11_gram330_run8 : Option (Grid 11) := box17503_11_gram330_run8Rows.map Grid.ofRows
private theorem box17503_11_gram330_run8_eq : (box17503_11_gram330_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a0518782a575a19781a25151a887a143815120)) = box17503_11_gram330_run8 := by decide +kernel

private def box17503_11_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram330_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a05187))).map Grid.toRows)
private def box17503_11_gram330_run16 : Option (Grid 11) := box17503_11_gram330_run16Rows.map Grid.ofRows
private theorem box17503_11_gram330_run16_eq : (box17503_11_gram330_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a05187)) = box17503_11_gram330_run16 := by decide +kernel

private def box17503_11_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram330_run16.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28592a17251))).map Grid.toRows)
private def box17503_11_gram330_run24 : Option (Grid 11) := box17503_11_gram330_run24Rows.map Grid.ofRows
private theorem box17503_11_gram330_run24_eq : (box17503_11_gram330_run16.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942989276a28592a17251)) = box17503_11_gram330_run24 := by decide +kernel

private def box17503_11_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram330_run24.bind (run row17503Orientation.signs 3 0x9183934242a1))).map Grid.toRows)
private def box17503_11_gram330_run32 : Option (Grid 11) := box17503_11_gram330_run32Rows.map Grid.ofRows
private theorem box17503_11_gram330_run32_eq : (box17503_11_gram330_run24.bind (run row17503Orientation.signs 3 0x9183934242a1)) = box17503_11_gram330_run32 := by decide +kernel

private theorem box17503_11_gram330_run : box17503_11_gram326_right.bind (run row17503Orientation.signs 35 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a0518782a575a19781a25151a887a14381512050a8a9849384918487a384a1a381a081) = box17503_11_gram330_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a0518782a575a19781a25151a887a14381512050a8a9849384918487a384a1a381a081 box17503_11_gram330_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a0518782a575a19781a25151a887a143815120 box17503_11_gram330_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a05187 box17503_11_gram330_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9183934242a121a0321021a942989276a28592a17251 box17503_11_gram330_run24_eq (box17503_11_gram330_run32_eq))))

def box17503_11_gram330 : Tree 11 := .close 35 0x9183934242a121a0321021a942989276a28592a17251425182a021a0a28575a154a182a0518782a575a19781a25151a887a14381512050a8a9849384918487a384a1a381a081
private theorem box17503_11_gram330_checked : box17503_11_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram326_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram330_run (by decide +kernel)

def box17503_11_gram326 : Tree 11 := .split 1 0xa041 8 10 (-136994537865101) box17503_11_gram327 box17503_11_gram330
private theorem box17503_11_gram326_checked : box17503_11_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram325_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram326_run box17503_11_gram326_left_eq box17503_11_gram326_right_eq box17503_11_gram327_checked box17503_11_gram330_checked

private def box17503_11_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram325_right.bind (run row17503Orientation.signs 2 0xa041a371))).map Grid.toRows)
private def box17503_11_gram331_run0 : Option (Grid 11) := box17503_11_gram331_run0Rows.map Grid.ofRows
private theorem box17503_11_gram331_run0_eq : (box17503_11_gram325_right.bind (run row17503Orientation.signs 2 0xa041a371)) = box17503_11_gram331_run0 := by decide +kernel

private theorem box17503_11_gram331_run : box17503_11_gram325_right.bind (run row17503Orientation.signs 2 0xa041a371) = box17503_11_gram331_run0 :=
  box17503_11_gram331_run0_eq

private def box17503_11_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram331_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram331_left : Option (Grid 11) := box17503_11_gram331_leftRows.map Grid.ofRows
private theorem box17503_11_gram331_left_eq : splitChild? row17503Orientation.signs box17503_11_gram331_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram331_left := by decide +kernel

private def box17503_11_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram331_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram331_right : Option (Grid 11) := box17503_11_gram331_rightRows.map Grid.ofRows
private theorem box17503_11_gram331_right_eq : splitChild? row17503Orientation.signs box17503_11_gram331_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram331_right := by decide +kernel

private def box17503_11_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram331_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a041403190839381438175a851a8a285918484a1a081))).map Grid.toRows)
private def box17503_11_gram332_run0 : Option (Grid 11) := box17503_11_gram332_run0Rows.map Grid.ofRows
private theorem box17503_11_gram332_run0_eq : (box17503_11_gram331_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a041403190839381438175a851a8a285918484a1a081)) = box17503_11_gram332_run0 := by decide +kernel

private def box17503_11_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram332_run0.bind (run row17503Orientation.signs 6 0x75a1512050a8a04140319083))).map Grid.toRows)
private def box17503_11_gram332_run8 : Option (Grid 11) := box17503_11_gram332_run8Rows.map Grid.ofRows
private theorem box17503_11_gram332_run8_eq : (box17503_11_gram332_run0.bind (run row17503Orientation.signs 6 0x75a1512050a8a04140319083)) = box17503_11_gram332_run8 := by decide +kernel

private theorem box17503_11_gram332_run : box17503_11_gram331_left.bind (run row17503Orientation.signs 14 0x75a1512050a8a041403190839381438175a851a8a285918484a1a081) = box17503_11_gram332_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x75a1512050a8a041403190839381438175a851a8a285918484a1a081 box17503_11_gram332_run0_eq (box17503_11_gram332_run8_eq)

private def box17503_11_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram332_run8 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram332_left : Option (Grid 11) := box17503_11_gram332_leftRows.map Grid.ofRows
private theorem box17503_11_gram332_left_eq : splitChild? row17503Orientation.signs box17503_11_gram332_run8 0 0 1 8 (163049309957412) false = box17503_11_gram332_left := by decide +kernel

private def box17503_11_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram332_run8 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram332_right : Option (Grid 11) := box17503_11_gram332_rightRows.map Grid.ofRows
private theorem box17503_11_gram332_right_eq : splitChild? row17503Orientation.signs box17503_11_gram332_run8 0 0 1 8 (163049309957412) true = box17503_11_gram332_right := by decide +kernel

private def box17503_11_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram332_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a25182a021a0a98051a8518787a387a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram333_run0 : Option (Grid 11) := box17503_11_gram333_run0Rows.map Grid.ofRows
private theorem box17503_11_gram333_run0_eq : (box17503_11_gram332_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a25182a021a0a98051a8518787a387a190a1a981a381a0818031)) = box17503_11_gram333_run0 := by decide +kernel

private def box17503_11_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram333_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a25182a021a0a98051a8))).map Grid.toRows)
private def box17503_11_gram333_run8 : Option (Grid 11) := box17503_11_gram333_run8Rows.map Grid.ofRows
private theorem box17503_11_gram333_run8_eq : (box17503_11_gram333_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a172a1a25182a021a0a98051a8)) = box17503_11_gram333_run8 := by decide +kernel

private def box17503_11_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram333_run8.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_11_gram333_run16 : Option (Grid 11) := box17503_11_gram333_run16Rows.map Grid.ofRows
private theorem box17503_11_gram333_run16_eq : (box17503_11_gram333_run8.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_11_gram333_run16 := by decide +kernel

private theorem box17503_11_gram333_run : box17503_11_gram332_left.bind (run row17503Orientation.signs 19 0xa21021a99276a28597a172a1a25182a021a0a98051a8518787a387a190a1a981a381a0818031) = box17503_11_gram333_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a28597a172a1a25182a021a0a98051a8518787a387a190a1a981a381a0818031 box17503_11_gram333_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a28597a172a1a25182a021a0a98051a8 box17503_11_gram333_run8_eq (box17503_11_gram333_run16_eq))

def box17503_11_gram333 : Tree 11 := .close 19 0xa21021a99276a28597a172a1a25182a021a0a98051a8518787a387a190a1a981a381a0818031
private theorem box17503_11_gram333_checked : box17503_11_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram332_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram333_run (by decide +kernel)

private def box17503_11_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram332_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram334_run0 : Option (Grid 11) := box17503_11_gram334_run0Rows.map Grid.ofRows
private theorem box17503_11_gram334_run0_eq : (box17503_11_gram332_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031)) = box17503_11_gram334_run0 := by decide +kernel

private def box17503_11_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram334_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a28582a0))).map Grid.toRows)
private def box17503_11_gram334_run8 : Option (Grid 11) := box17503_11_gram334_run8Rows.map Grid.ofRows
private theorem box17503_11_gram334_run8_eq : (box17503_11_gram334_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a28582a0)) = box17503_11_gram334_run8 := by decide +kernel

private def box17503_11_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram334_run8.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_11_gram334_run16 : Option (Grid 11) := box17503_11_gram334_run16Rows.map Grid.ofRows
private theorem box17503_11_gram334_run16_eq : (box17503_11_gram334_run8.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_11_gram334_run16 := by decide +kernel

private theorem box17503_11_gram334_run : box17503_11_gram332_right.bind (run row17503Orientation.signs 19 0xa21021a9927697a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031) = box17503_11_gram334_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa21021a9927697a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031 box17503_11_gram334_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9927697a172a1a25121a0a98051a8a28582a0 box17503_11_gram334_run8_eq (box17503_11_gram334_run16_eq))

def box17503_11_gram334 : Tree 11 := .close 19 0xa21021a9927697a172a1a25121a0a98051a8a28582a0512050a8918484a190a1a981a0818031
private theorem box17503_11_gram334_checked : box17503_11_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram332_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram334_run (by decide +kernel)

def box17503_11_gram332 : Tree 11 := .split 14 0x75a1512050a8a041403190839381438175a851a8a285918484a1a081 1 8 (163049309957412) box17503_11_gram333 box17503_11_gram334
private theorem box17503_11_gram332_checked : box17503_11_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram331_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram332_run box17503_11_gram332_left_eq box17503_11_gram332_right_eq box17503_11_gram333_checked box17503_11_gram334_checked

private def box17503_11_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram331_right.bind (run row17503Orientation.signs 8 0x87a582a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_11_gram335_run0 : Option (Grid 11) := box17503_11_gram335_run0Rows.map Grid.ofRows
private theorem box17503_11_gram335_run0_eq : (box17503_11_gram331_right.bind (run row17503Orientation.signs 8 0x87a582a575a1a25151a8518353a8a381)) = box17503_11_gram335_run0 := by decide +kernel

private theorem box17503_11_gram335_run : box17503_11_gram331_right.bind (run row17503Orientation.signs 8 0x87a582a575a1a25151a8518353a8a381) = box17503_11_gram335_run0 :=
  box17503_11_gram335_run0_eq

private def box17503_11_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram335_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram335_left : Option (Grid 11) := box17503_11_gram335_leftRows.map Grid.ofRows
private theorem box17503_11_gram335_left_eq : splitChild? row17503Orientation.signs box17503_11_gram335_run0 0 0 1 8 (163049309957412) false = box17503_11_gram335_left := by decide +kernel

private def box17503_11_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram335_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram335_right : Option (Grid 11) := box17503_11_gram335_rightRows.map Grid.ofRows
private theorem box17503_11_gram335_right_eq : splitChild? row17503Orientation.signs box17503_11_gram335_run0 0 0 1 8 (163049309957412) true = box17503_11_gram335_right := by decide +kernel

private def box17503_11_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram335_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781a251725121a051a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_11_gram336_run0 : Option (Grid 11) := box17503_11_gram336_run0Rows.map Grid.ofRows
private theorem box17503_11_gram336_run0_eq : (box17503_11_gram335_left.bind (run row17503Orientation.signs 8 0x927692a1a9819781a251725121a051a8918487a184a1a0818031)) = box17503_11_gram336_run0 := by decide +kernel

private def box17503_11_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram336_run0.bind (run row17503Orientation.signs 5 0x927692a1a9819781a251))).map Grid.toRows)
private def box17503_11_gram336_run8 : Option (Grid 11) := box17503_11_gram336_run8Rows.map Grid.ofRows
private theorem box17503_11_gram336_run8_eq : (box17503_11_gram336_run0.bind (run row17503Orientation.signs 5 0x927692a1a9819781a251)) = box17503_11_gram336_run8 := by decide +kernel

private theorem box17503_11_gram336_run : box17503_11_gram335_left.bind (run row17503Orientation.signs 13 0x927692a1a9819781a251725121a051a8918487a184a1a0818031) = box17503_11_gram336_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927692a1a9819781a251725121a051a8918487a184a1a0818031 box17503_11_gram336_run0_eq (box17503_11_gram336_run8_eq)

def box17503_11_gram336 : Tree 11 := .close 13 0x927692a1a9819781a251725121a051a8918487a184a1a0818031
private theorem box17503_11_gram336_checked : box17503_11_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram335_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram336_run (by decide +kernel)

private def box17503_11_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram335_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a2517251a94182a021a051a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_11_gram337_run0 : Option (Grid 11) := box17503_11_gram337_run0Rows.map Grid.ofRows
private theorem box17503_11_gram337_run0_eq : (box17503_11_gram335_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a2517251a94182a021a051a8918487a184a1a0818031)) = box17503_11_gram337_run0 := by decide +kernel

private def box17503_11_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram337_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a2517251a941))).map Grid.toRows)
private def box17503_11_gram337_run8 : Option (Grid 11) := box17503_11_gram337_run8Rows.map Grid.ofRows
private theorem box17503_11_gram337_run8_eq : (box17503_11_gram337_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a2517251a941)) = box17503_11_gram337_run8 := by decide +kernel

private def box17503_11_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram337_run8.bind (run row17503Orientation.signs 3 0x219882a721a7))).map Grid.toRows)
private def box17503_11_gram337_run16 : Option (Grid 11) := box17503_11_gram337_run16Rows.map Grid.ofRows
private theorem box17503_11_gram337_run16_eq : (box17503_11_gram337_run8.bind (run row17503Orientation.signs 3 0x219882a721a7)) = box17503_11_gram337_run16 := by decide +kernel

private theorem box17503_11_gram337_run : box17503_11_gram335_right.bind (run row17503Orientation.signs 19 0x219882a721a772969276a28597a192a1a2517251a94182a021a051a8918487a184a1a0818031) = box17503_11_gram337_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x219882a721a772969276a28597a192a1a2517251a94182a021a051a8918487a184a1a0818031 box17503_11_gram337_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x219882a721a772969276a28597a192a1a2517251a941 box17503_11_gram337_run8_eq (box17503_11_gram337_run16_eq))

def box17503_11_gram337 : Tree 11 := .close 19 0x219882a721a772969276a28597a192a1a2517251a94182a021a051a8918487a184a1a0818031
private theorem box17503_11_gram337_checked : box17503_11_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram335_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram337_run (by decide +kernel)

def box17503_11_gram335 : Tree 11 := .split 8 0x87a582a575a1a25151a8518353a8a381 1 8 (163049309957412) box17503_11_gram336 box17503_11_gram337
private theorem box17503_11_gram335_checked : box17503_11_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram331_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram335_run box17503_11_gram335_left_eq box17503_11_gram335_right_eq box17503_11_gram336_checked box17503_11_gram337_checked

def box17503_11_gram331 : Tree 11 := .split 2 0xa041a371 8 10 (-136994537865101) box17503_11_gram332 box17503_11_gram335
private theorem box17503_11_gram331_checked : box17503_11_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram325_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram331_run box17503_11_gram331_left_eq box17503_11_gram331_right_eq box17503_11_gram332_checked box17503_11_gram335_checked

def box17503_11_gram325 : Tree 11 := .split 4 0x4031438184a18031 1 10 (62136645636465) box17503_11_gram326 box17503_11_gram331
private theorem box17503_11_gram325_checked : box17503_11_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram324_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram325_run box17503_11_gram325_left_eq box17503_11_gram325_right_eq box17503_11_gram326_checked box17503_11_gram331_checked

private def box17503_11_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram324_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031))).map Grid.toRows)
private def box17503_11_gram338_run0 : Option (Grid 11) := box17503_11_gram338_run0Rows.map Grid.ofRows
private theorem box17503_11_gram338_run0_eq : (box17503_11_gram324_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031)) = box17503_11_gram338_run0 := by decide +kernel

private theorem box17503_11_gram338_run : box17503_11_gram324_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031) = box17503_11_gram338_run0 :=
  box17503_11_gram338_run0_eq

private def box17503_11_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram338_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram338_left : Option (Grid 11) := box17503_11_gram338_leftRows.map Grid.ofRows
private theorem box17503_11_gram338_left_eq : splitChild? row17503Orientation.signs box17503_11_gram338_run0 0 0 1 10 (62136645636465) false = box17503_11_gram338_left := by decide +kernel

private def box17503_11_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram338_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram338_right : Option (Grid 11) := box17503_11_gram338_rightRows.map Grid.ofRows
private theorem box17503_11_gram338_right_eq : splitChild? row17503Orientation.signs box17503_11_gram338_run0 0 0 1 10 (62136645636465) true = box17503_11_gram338_right := by decide +kernel

private def box17503_11_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram338_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1))).map Grid.toRows)
private def box17503_11_gram339_run0 : Option (Grid 11) := box17503_11_gram339_run0Rows.map Grid.ofRows
private theorem box17503_11_gram339_run0_eq : (box17503_11_gram338_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1)) = box17503_11_gram339_run0 := by decide +kernel

private theorem box17503_11_gram339_run : box17503_11_gram338_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1) = box17503_11_gram339_run0 :=
  box17503_11_gram339_run0_eq

private def box17503_11_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram339_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram339_left : Option (Grid 11) := box17503_11_gram339_leftRows.map Grid.ofRows
private theorem box17503_11_gram339_left_eq : splitChild? row17503Orientation.signs box17503_11_gram339_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram339_left := by decide +kernel

private def box17503_11_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram339_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram339_right : Option (Grid 11) := box17503_11_gram339_rightRows.map Grid.ofRows
private theorem box17503_11_gram339_right_eq : splitChild? row17503Orientation.signs box17503_11_gram339_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram339_right := by decide +kernel

private def box17503_11_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram339_left.bind (run row17503Orientation.signs 8 0x512050a8a0414031a9804381a28584a1a081))).map Grid.toRows)
private def box17503_11_gram340_run0 : Option (Grid 11) := box17503_11_gram340_run0Rows.map Grid.ofRows
private theorem box17503_11_gram340_run0_eq : (box17503_11_gram339_left.bind (run row17503Orientation.signs 8 0x512050a8a0414031a9804381a28584a1a081)) = box17503_11_gram340_run0 := by decide +kernel

private def box17503_11_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram340_run0.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_11_gram340_run8 : Option (Grid 11) := box17503_11_gram340_run8Rows.map Grid.ofRows
private theorem box17503_11_gram340_run8_eq : (box17503_11_gram340_run0.bind (run row17503Orientation.signs 1 0x5120)) = box17503_11_gram340_run8 := by decide +kernel

private theorem box17503_11_gram340_run : box17503_11_gram339_left.bind (run row17503Orientation.signs 9 0x512050a8a0414031a9804381a28584a1a081) = box17503_11_gram340_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x512050a8a0414031a9804381a28584a1a081 box17503_11_gram340_run0_eq (box17503_11_gram340_run8_eq)

private def box17503_11_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram340_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram340_left : Option (Grid 11) := box17503_11_gram340_leftRows.map Grid.ofRows
private theorem box17503_11_gram340_left_eq : splitChild? row17503Orientation.signs box17503_11_gram340_run8 0 0 1 8 (187267179800668) false = box17503_11_gram340_left := by decide +kernel

private def box17503_11_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram340_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram340_right : Option (Grid 11) := box17503_11_gram340_rightRows.map Grid.ofRows
private theorem box17503_11_gram340_right_eq : splitChild? row17503Orientation.signs box17503_11_gram340_run8 0 0 1 8 (187267179800668) true = box17503_11_gram340_right := by decide +kernel

private def box17503_11_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram340_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram341_run0 : Option (Grid 11) := box17503_11_gram341_run0Rows.map Grid.ofRows
private theorem box17503_11_gram341_run0_eq : (box17503_11_gram340_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031)) = box17503_11_gram341_run0 := by decide +kernel

private def box17503_11_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram341_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a25121a0))).map Grid.toRows)
private def box17503_11_gram341_run8 : Option (Grid 11) := box17503_11_gram341_run8Rows.map Grid.ofRows
private theorem box17503_11_gram341_run8_eq : (box17503_11_gram341_run0.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a25121a0)) = box17503_11_gram341_run8 := by decide +kernel

private theorem box17503_11_gram341_run : box17503_11_gram340_left.bind (run row17503Orientation.signs 15 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031) = box17503_11_gram341_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031 box17503_11_gram341_run0_eq (box17503_11_gram341_run8_eq)

def box17503_11_gram341 : Tree 11 := .close 15 0xa21021a9927697a172a1a25121a0a98051a8908484a190a140a1a0818031
private theorem box17503_11_gram341_checked : box17503_11_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram340_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram341_run (by decide +kernel)

private def box17503_11_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram340_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a89084a081408184318031))).map Grid.toRows)
private def box17503_11_gram342_run0 : Option (Grid 11) := box17503_11_gram342_run0Rows.map Grid.ofRows
private theorem box17503_11_gram342_run0_eq : (box17503_11_gram340_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a89084a081408184318031)) = box17503_11_gram342_run0 := by decide +kernel

private def box17503_11_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram342_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_11_gram342_run8 : Option (Grid 11) := box17503_11_gram342_run8Rows.map Grid.ofRows
private theorem box17503_11_gram342_run8_eq : (box17503_11_gram342_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120)) = box17503_11_gram342_run8 := by decide +kernel

private theorem box17503_11_gram342_run : box17503_11_gram340_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a0a980512091a851a850a89084a081408184318031) = box17503_11_gram342_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a0a980512091a851a850a89084a081408184318031 box17503_11_gram342_run0_eq (box17503_11_gram342_run8_eq)

def box17503_11_gram342 : Tree 11 := .close 16 0x927697a192a172a1a25121a0a980512091a851a850a89084a081408184318031
private theorem box17503_11_gram342_checked : box17503_11_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram340_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram342_run (by decide +kernel)

def box17503_11_gram340 : Tree 11 := .split 9 0x512050a8a0414031a9804381a28584a1a081 1 8 (187267179800668) box17503_11_gram341 box17503_11_gram342
private theorem box17503_11_gram340_checked : box17503_11_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram339_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram340_run box17503_11_gram340_left_eq box17503_11_gram340_right_eq box17503_11_gram341_checked box17503_11_gram342_checked

private def box17503_11_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram339_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_11_gram343_run0 : Option (Grid 11) := box17503_11_gram343_run0Rows.map Grid.ofRows
private theorem box17503_11_gram343_run0_eq : (box17503_11_gram339_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_11_gram343_run0 := by decide +kernel

private theorem box17503_11_gram343_run : box17503_11_gram339_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_11_gram343_run0 :=
  box17503_11_gram343_run0_eq

private def box17503_11_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram343_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram343_left : Option (Grid 11) := box17503_11_gram343_leftRows.map Grid.ofRows
private theorem box17503_11_gram343_left_eq : splitChild? row17503Orientation.signs box17503_11_gram343_run0 0 0 1 8 (187267179800668) false = box17503_11_gram343_left := by decide +kernel

private def box17503_11_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram343_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram343_right : Option (Grid 11) := box17503_11_gram343_rightRows.map Grid.ofRows
private theorem box17503_11_gram343_right_eq : splitChild? row17503Orientation.signs box17503_11_gram343_run0 0 0 1 8 (187267179800668) true = box17503_11_gram343_right := by decide +kernel

private def box17503_11_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram343_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251403121a0927697a172a14381a25121a0a98051a8908484a190a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram344_run0 : Option (Grid 11) := box17503_11_gram344_run0Rows.map Grid.ofRows
private theorem box17503_11_gram344_run0_eq : (box17503_11_gram343_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251403121a0927697a172a14381a25121a0a98051a8908484a190a1a981a0818031)) = box17503_11_gram344_run0 := by decide +kernel

private def box17503_11_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram344_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251403121a0927697a172a14381a25121a0))).map Grid.toRows)
private def box17503_11_gram344_run8 : Option (Grid 11) := box17503_11_gram344_run8Rows.map Grid.ofRows
private theorem box17503_11_gram344_run8_eq : (box17503_11_gram344_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251403121a0927697a172a14381a25121a0)) = box17503_11_gram344_run8 := by decide +kernel

private def box17503_11_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram344_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a251))).map Grid.toRows)
private def box17503_11_gram344_run16 : Option (Grid 11) := box17503_11_gram344_run16Rows.map Grid.ofRows
private theorem box17503_11_gram344_run16_eq : (box17503_11_gram344_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a251)) = box17503_11_gram344_run16 := by decide +kernel

private theorem box17503_11_gram344_run : box17503_11_gram343_left.bind (run row17503Orientation.signs 21 0x809490a2905292a1a251403121a0927697a172a14381a25121a0a98051a8908484a190a1a981a0818031) = box17503_11_gram344_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a251403121a0927697a172a14381a25121a0a98051a8908484a190a1a981a0818031 box17503_11_gram344_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a251403121a0927697a172a14381a25121a0 box17503_11_gram344_run8_eq (box17503_11_gram344_run16_eq))

def box17503_11_gram344 : Tree 11 := .close 21 0x809490a2905292a1a251403121a0927697a172a14381a25121a0a98051a8908484a190a1a981a0818031
private theorem box17503_11_gram344_checked : box17503_11_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram343_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram344_run (by decide +kernel)

private def box17503_11_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram343_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a14381a08184318031))).map Grid.toRows)
private def box17503_11_gram345_run0 : Option (Grid 11) := box17503_11_gram345_run0Rows.map Grid.ofRows
private theorem box17503_11_gram345_run0_eq : (box17503_11_gram343_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a14381a08184318031)) = box17503_11_gram345_run0 := by decide +kernel

private def box17503_11_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram345_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031))).map Grid.toRows)
private def box17503_11_gram345_run8 : Option (Grid 11) := box17503_11_gram345_run8Rows.map Grid.ofRows
private theorem box17503_11_gram345_run8_eq : (box17503_11_gram345_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031)) = box17503_11_gram345_run8 := by decide +kernel

private def box17503_11_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram345_run8.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1))).map Grid.toRows)
private def box17503_11_gram345_run16 : Option (Grid 11) := box17503_11_gram345_run16Rows.map Grid.ofRows
private theorem box17503_11_gram345_run16_eq : (box17503_11_gram345_run8.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1)) = box17503_11_gram345_run16 := by decide +kernel

private theorem box17503_11_gram345_run : box17503_11_gram343_right.bind (run row17503Orientation.signs 21 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a14381a08184318031) = box17503_11_gram345_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a14381a08184318031 box17503_11_gram345_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031 box17503_11_gram345_run8_eq (box17503_11_gram345_run16_eq))

def box17503_11_gram345 : Tree 11 := .close 21 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a884a14381a08184318031
private theorem box17503_11_gram345_checked : box17503_11_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram343_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram345_run (by decide +kernel)

def box17503_11_gram343 : Tree 11 := .split 2 0x512050a8 1 8 (187267179800668) box17503_11_gram344 box17503_11_gram345
private theorem box17503_11_gram343_checked : box17503_11_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram339_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram343_run box17503_11_gram343_left_eq box17503_11_gram343_right_eq box17503_11_gram344_checked box17503_11_gram345_checked

def box17503_11_gram339 : Tree 11 := .split 7 0xa041403143819041918484a140a1 8 10 (-136994537865101) box17503_11_gram340 box17503_11_gram343
private theorem box17503_11_gram339_checked : box17503_11_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram338_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram339_run box17503_11_gram339_left_eq box17503_11_gram339_right_eq box17503_11_gram340_checked box17503_11_gram343_checked

private def box17503_11_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram338_right.bind (run row17503Orientation.signs 6 0xa341a04140314381904184a1))).map Grid.toRows)
private def box17503_11_gram346_run0 : Option (Grid 11) := box17503_11_gram346_run0Rows.map Grid.ofRows
private theorem box17503_11_gram346_run0_eq : (box17503_11_gram338_right.bind (run row17503Orientation.signs 6 0xa341a04140314381904184a1)) = box17503_11_gram346_run0 := by decide +kernel

private theorem box17503_11_gram346_run : box17503_11_gram338_right.bind (run row17503Orientation.signs 6 0xa341a04140314381904184a1) = box17503_11_gram346_run0 :=
  box17503_11_gram346_run0_eq

private def box17503_11_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram346_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram346_left : Option (Grid 11) := box17503_11_gram346_leftRows.map Grid.ofRows
private theorem box17503_11_gram346_left_eq : splitChild? row17503Orientation.signs box17503_11_gram346_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram346_left := by decide +kernel

private def box17503_11_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram346_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram346_right : Option (Grid 11) := box17503_11_gram346_rightRows.map Grid.ofRows
private theorem box17503_11_gram346_right_eq : splitChild? row17503Orientation.signs box17503_11_gram346_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram346_right := by decide +kernel

private def box17503_11_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram346_left.bind (run row17503Orientation.signs 8 0x321021a0a04140314381a94191a8a28584a1a081))).map Grid.toRows)
private def box17503_11_gram347_run0 : Option (Grid 11) := box17503_11_gram347_run0Rows.map Grid.ofRows
private theorem box17503_11_gram347_run0_eq : (box17503_11_gram346_left.bind (run row17503Orientation.signs 8 0x321021a0a04140314381a94191a8a28584a1a081)) = box17503_11_gram347_run0 := by decide +kernel

private def box17503_11_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram347_run0.bind (run row17503Orientation.signs 2 0x321021a0))).map Grid.toRows)
private def box17503_11_gram347_run8 : Option (Grid 11) := box17503_11_gram347_run8Rows.map Grid.ofRows
private theorem box17503_11_gram347_run8_eq : (box17503_11_gram347_run0.bind (run row17503Orientation.signs 2 0x321021a0)) = box17503_11_gram347_run8 := by decide +kernel

private theorem box17503_11_gram347_run : box17503_11_gram346_left.bind (run row17503Orientation.signs 10 0x321021a0a04140314381a94191a8a28584a1a081) = box17503_11_gram347_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x321021a0a04140314381a94191a8a28584a1a081 box17503_11_gram347_run0_eq (box17503_11_gram347_run8_eq)

private def box17503_11_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram347_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram347_left : Option (Grid 11) := box17503_11_gram347_leftRows.map Grid.ofRows
private theorem box17503_11_gram347_left_eq : splitChild? row17503Orientation.signs box17503_11_gram347_run8 0 0 1 8 (187267179800668) false = box17503_11_gram347_left := by decide +kernel

private def box17503_11_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram347_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram347_right : Option (Grid 11) := box17503_11_gram347_rightRows.map Grid.ofRows
private theorem box17503_11_gram347_right_eq : splitChild? row17503Orientation.signs box17503_11_gram347_run8 0 0 1 8 (187267179800668) true = box17503_11_gram347_right := by decide +kernel

private def box17503_11_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram347_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a14381a0418231403121a0512053a851a850a8938484a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram348_run0 : Option (Grid 11) := box17503_11_gram348_run0Rows.map Grid.ofRows
private theorem box17503_11_gram348_run0_eq : (box17503_11_gram347_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a14381a0418231403121a0512053a851a850a8938484a140a1a3814381a0818031)) = box17503_11_gram348_run0 := by decide +kernel

private def box17503_11_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram348_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a14381a0418231403121a0512053a851a8))).map Grid.toRows)
private def box17503_11_gram348_run8 : Option (Grid 11) := box17503_11_gram348_run8Rows.map Grid.ofRows
private theorem box17503_11_gram348_run8_eq : (box17503_11_gram348_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a14381a0418231403121a0512053a851a8)) = box17503_11_gram348_run8 := by decide +kernel

private def box17503_11_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram348_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a1))).map Grid.toRows)
private def box17503_11_gram348_run16 : Option (Grid 11) := box17503_11_gram348_run16Rows.map Grid.ofRows
private theorem box17503_11_gram348_run16_eq : (box17503_11_gram348_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a1)) = box17503_11_gram348_run16 := by decide +kernel

private def box17503_11_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram348_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0))).map Grid.toRows)
private def box17503_11_gram348_run24 : Option (Grid 11) := box17503_11_gram348_run24Rows.map Grid.ofRows
private theorem box17503_11_gram348_run24_eq : (box17503_11_gram348_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0)) = box17503_11_gram348_run24 := by decide +kernel

private def box17503_11_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram348_run24.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_11_gram348_run32 : Option (Grid 11) := box17503_11_gram348_run32Rows.map Grid.ofRows
private theorem box17503_11_gram348_run32_eq : (box17503_11_gram348_run24.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_11_gram348_run32 := by decide +kernel

private theorem box17503_11_gram348_run : box17503_11_gram347_left.bind (run row17503Orientation.signs 35 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a14381a0418231403121a0512053a851a850a8938484a140a1a3814381a0818031) = box17503_11_gram348_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a14381a0418231403121a0512053a851a850a8938484a140a1a3814381a0818031 box17503_11_gram348_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a14381a0418231403121a0512053a851a8 box17503_11_gram348_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a1 box17503_11_gram348_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a772969276a28597a192a172a1a251823121a0 box17503_11_gram348_run24_eq (box17503_11_gram348_run32_eq))))

def box17503_11_gram348 : Tree 11 := .close 35 0x21a921a772969276a28597a192a172a1a251823121a0a98032105198a2859084954354a190a14381a0418231403121a0512053a851a850a8938484a140a1a3814381a0818031
private theorem box17503_11_gram348_checked : box17503_11_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram347_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram348_run (by decide +kernel)

private def box17503_11_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram347_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a08184318031))).map Grid.toRows)
private def box17503_11_gram349_run0 : Option (Grid 11) := box17503_11_gram349_run0Rows.map Grid.ofRows
private theorem box17503_11_gram349_run0_eq : (box17503_11_gram347_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a08184318031)) = box17503_11_gram349_run0 := by decide +kernel

private def box17503_11_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram349_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a05120))).map Grid.toRows)
private def box17503_11_gram349_run8 : Option (Grid 11) := box17503_11_gram349_run8Rows.map Grid.ofRows
private theorem box17503_11_gram349_run8_eq : (box17503_11_gram349_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a05120)) = box17503_11_gram349_run8 := by decide +kernel

private theorem box17503_11_gram349_run : box17503_11_gram347_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a08184318031) = box17503_11_gram349_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a08184318031 box17503_11_gram349_run0_eq (box17503_11_gram349_run8_eq)

def box17503_11_gram349 : Tree 11 := .close 16 0x927697a192a172a1a251a94121a05120a21091a851a850a89184a08184318031
private theorem box17503_11_gram349_checked : box17503_11_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram347_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram349_run (by decide +kernel)

def box17503_11_gram347 : Tree 11 := .split 10 0x321021a0a04140314381a94191a8a28584a1a081 1 8 (187267179800668) box17503_11_gram348 box17503_11_gram349
private theorem box17503_11_gram347_checked : box17503_11_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram346_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram347_run box17503_11_gram347_left_eq box17503_11_gram347_right_eq box17503_11_gram348_checked box17503_11_gram349_checked

private def box17503_11_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram346_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_11_gram350_run0 : Option (Grid 11) := box17503_11_gram350_run0Rows.map Grid.ofRows
private theorem box17503_11_gram350_run0_eq : (box17503_11_gram346_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_11_gram350_run0 := by decide +kernel

private theorem box17503_11_gram350_run : box17503_11_gram346_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_11_gram350_run0 :=
  box17503_11_gram350_run0_eq

private def box17503_11_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram350_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram350_left : Option (Grid 11) := box17503_11_gram350_leftRows.map Grid.ofRows
private theorem box17503_11_gram350_left_eq : splitChild? row17503Orientation.signs box17503_11_gram350_run0 0 0 1 8 (187267179800668) false = box17503_11_gram350_left := by decide +kernel

private def box17503_11_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram350_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram350_right : Option (Grid 11) := box17503_11_gram350_rightRows.map Grid.ofRows
private theorem box17503_11_gram350_right_eq : splitChild? row17503Orientation.signs box17503_11_gram350_run0 0 0 1 8 (187267179800668) true = box17503_11_gram350_right := by decide +kernel

private def box17503_11_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram350_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a25151a821a0512050a8a0818031))).map Grid.toRows)
private def box17503_11_gram351_run0 : Option (Grid 11) := box17503_11_gram351_run0Rows.map Grid.ofRows
private theorem box17503_11_gram351_run0_eq : (box17503_11_gram350_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a25151a821a0512050a8a0818031)) = box17503_11_gram351_run0 := by decide +kernel

private def box17503_11_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram351_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a251725121a097a1))).map Grid.toRows)
private def box17503_11_gram351_run8 : Option (Grid 11) := box17503_11_gram351_run8Rows.map Grid.ofRows
private theorem box17503_11_gram351_run8_eq : (box17503_11_gram351_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a251725121a097a1)) = box17503_11_gram351_run8 := by decide +kernel

private theorem box17503_11_gram351_run : box17503_11_gram350_left.bind (run row17503Orientation.signs 15 0xa21021a99276a251725121a097a175a1a25151a821a0512050a8a0818031) = box17503_11_gram351_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a251725121a097a175a1a25151a821a0512050a8a0818031 box17503_11_gram351_run0_eq (box17503_11_gram351_run8_eq)

def box17503_11_gram351 : Tree 11 := .close 15 0xa21021a99276a251725121a097a175a1a25151a821a0512050a8a0818031
private theorem box17503_11_gram351_checked : box17503_11_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram350_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram351_run (by decide +kernel)

private def box17503_11_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram350_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_11_gram352_run0 : Option (Grid 11) := box17503_11_gram352_run0Rows.map Grid.ofRows
private theorem box17503_11_gram352_run0_eq : (box17503_11_gram350_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031)) = box17503_11_gram352_run0 := by decide +kernel

private def box17503_11_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram352_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram352_run8 : Option (Grid 11) := box17503_11_gram352_run8Rows.map Grid.ofRows
private theorem box17503_11_gram352_run8_eq : (box17503_11_gram352_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8)) = box17503_11_gram352_run8 := by decide +kernel

private def box17503_11_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram352_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941))).map Grid.toRows)
private def box17503_11_gram352_run16 : Option (Grid 11) := box17503_11_gram352_run16Rows.map Grid.ofRows
private theorem box17503_11_gram352_run16_eq : (box17503_11_gram352_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941)) = box17503_11_gram352_run16 := by decide +kernel

private def box17503_11_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram352_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a28572a1a251823121a0))).map Grid.toRows)
private def box17503_11_gram352_run24 : Option (Grid 11) := box17503_11_gram352_run24Rows.map Grid.ofRows
private theorem box17503_11_gram352_run24_eq : (box17503_11_gram352_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276a28572a1a251823121a0)) = box17503_11_gram352_run24 := by decide +kernel

private def box17503_11_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram352_run24.bind (run row17503Orientation.signs 4 0xa52121a05120a210))).map Grid.toRows)
private def box17503_11_gram352_run32 : Option (Grid 11) := box17503_11_gram352_run32Rows.map Grid.ofRows
private theorem box17503_11_gram352_run32_eq : (box17503_11_gram352_run24.bind (run row17503Orientation.signs 4 0xa52121a05120a210)) = box17503_11_gram352_run32 := by decide +kernel

private theorem box17503_11_gram352_run : box17503_11_gram350_right.bind (run row17503Orientation.signs 36 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031) = box17503_11_gram352_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031 box17503_11_gram352_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8 box17503_11_gram352_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941 box17503_11_gram352_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa52121a05120a21021a950a89276a28572a1a251823121a0 box17503_11_gram352_run24_eq (box17503_11_gram352_run32_eq))))

def box17503_11_gram352 : Tree 11 := .close 36 0xa52121a05120a21021a950a89276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031
private theorem box17503_11_gram352_checked : box17503_11_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram350_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram352_run (by decide +kernel)

def box17503_11_gram350 : Tree 11 := .split 2 0xa94191a8 1 8 (187267179800668) box17503_11_gram351 box17503_11_gram352
private theorem box17503_11_gram350_checked : box17503_11_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram346_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram350_run box17503_11_gram350_left_eq box17503_11_gram350_right_eq box17503_11_gram351_checked box17503_11_gram352_checked

def box17503_11_gram346 : Tree 11 := .split 6 0xa341a04140314381904184a1 8 10 (-136994537865101) box17503_11_gram347 box17503_11_gram350
private theorem box17503_11_gram346_checked : box17503_11_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram338_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram346_run box17503_11_gram346_left_eq box17503_11_gram346_right_eq box17503_11_gram347_checked box17503_11_gram350_checked

def box17503_11_gram338 : Tree 11 := .split 5 0x40314381a08184318031 1 10 (62136645636465) box17503_11_gram339 box17503_11_gram346
private theorem box17503_11_gram338_checked : box17503_11_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram324_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram338_run box17503_11_gram338_left_eq box17503_11_gram338_right_eq box17503_11_gram339_checked box17503_11_gram346_checked

def box17503_11_gram324 : Tree 11 := .split 1 0xa285 1 8 (175158244879040) box17503_11_gram325 box17503_11_gram338
private theorem box17503_11_gram324_checked : box17503_11_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram323_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram324_run box17503_11_gram324_left_eq box17503_11_gram324_right_eq box17503_11_gram325_checked box17503_11_gram338_checked

private theorem box17503_11_gram353_run : box17503_11_gram323_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram323_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram323_right

private def box17503_11_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram323_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram353_left : Option (Grid 11) := box17503_11_gram353_leftRows.map Grid.ofRows
private theorem box17503_11_gram353_left_eq : splitChild? row17503Orientation.signs box17503_11_gram323_right 0 0 1 8 (175158244879040) false = box17503_11_gram353_left := by decide +kernel

private def box17503_11_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram323_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram353_right : Option (Grid 11) := box17503_11_gram353_rightRows.map Grid.ofRows
private theorem box17503_11_gram353_right_eq : splitChild? row17503Orientation.signs box17503_11_gram323_right 0 0 1 8 (175158244879040) true = box17503_11_gram353_right := by decide +kernel

private def box17503_11_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram353_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_11_gram354_run0 : Option (Grid 11) := box17503_11_gram354_run0Rows.map Grid.ofRows
private theorem box17503_11_gram354_run0_eq : (box17503_11_gram353_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_11_gram354_run0 := by decide +kernel

private theorem box17503_11_gram354_run : box17503_11_gram353_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_11_gram354_run0 :=
  box17503_11_gram354_run0_eq

private def box17503_11_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram354_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram354_left : Option (Grid 11) := box17503_11_gram354_leftRows.map Grid.ofRows
private theorem box17503_11_gram354_left_eq : splitChild? row17503Orientation.signs box17503_11_gram354_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram354_left := by decide +kernel

private def box17503_11_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram354_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram354_right : Option (Grid 11) := box17503_11_gram354_rightRows.map Grid.ofRows
private theorem box17503_11_gram354_right_eq : splitChild? row17503Orientation.signs box17503_11_gram354_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram354_right := by decide +kernel

private def box17503_11_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram354_left.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a087708387a187a582a575a154a1a2519041403151a8518390434381a08153a8a08384a1))).map Grid.toRows)
private def box17503_11_gram355_run0 : Option (Grid 11) := box17503_11_gram355_run0Rows.map Grid.ofRows
private theorem box17503_11_gram355_run0_eq : (box17503_11_gram354_left.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a087708387a187a582a575a154a1a2519041403151a8518390434381a08153a8a08384a1)) = box17503_11_gram355_run0 := by decide +kernel

private def box17503_11_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram355_run0.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a087708387a187a582a575a154a1a25190414031))).map Grid.toRows)
private def box17503_11_gram355_run8 : Option (Grid 11) := box17503_11_gram355_run8Rows.map Grid.ofRows
private theorem box17503_11_gram355_run8_eq : (box17503_11_gram355_run0.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a087708387a187a582a575a154a1a25190414031)) = box17503_11_gram355_run8 := by decide +kernel

private def box17503_11_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram355_run8.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a0877083))).map Grid.toRows)
private def box17503_11_gram355_run16 : Option (Grid 11) := box17503_11_gram355_run16Rows.map Grid.ofRows
private theorem box17503_11_gram355_run16_eq : (box17503_11_gram355_run8.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a0877083)) = box17503_11_gram355_run16 := by decide +kernel

private def box17503_11_gram355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram355_run16.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram355_run24 : Option (Grid 11) := box17503_11_gram355_run24Rows.map Grid.ofRows
private theorem box17503_11_gram355_run24_eq : (box17503_11_gram355_run16.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0)) = box17503_11_gram355_run24 := by decide +kernel

private def box17503_11_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram355_run24.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a285))).map Grid.toRows)
private def box17503_11_gram355_run32 : Option (Grid 11) := box17503_11_gram355_run32Rows.map Grid.ofRows
private theorem box17503_11_gram355_run32_eq : (box17503_11_gram355_run24.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a285)) = box17503_11_gram355_run32 := by decide +kernel

private def box17503_11_gram355_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram355_run32.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781))).map Grid.toRows)
private def box17503_11_gram355_run40 : Option (Grid 11) := box17503_11_gram355_run40Rows.map Grid.ofRows
private theorem box17503_11_gram355_run40_eq : (box17503_11_gram355_run32.bind (run row17503Orientation.signs 8 0x943242a1938192414321321021a94298927691a2976292a172a142a19781)) = box17503_11_gram355_run40 := by decide +kernel

private def box17503_11_gram355_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram355_run40.bind (run row17503Orientation.signs 7 0x943242a1938192414321321021a9))).map Grid.toRows)
private def box17503_11_gram355_run48 : Option (Grid 11) := box17503_11_gram355_run48Rows.map Grid.ofRows
private theorem box17503_11_gram355_run48_eq : (box17503_11_gram355_run40.bind (run row17503Orientation.signs 7 0x943242a1938192414321321021a9)) = box17503_11_gram355_run48 := by decide +kernel

private theorem box17503_11_gram355_run : box17503_11_gram354_left.bind (run row17503Orientation.signs 55 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a087708387a187a582a575a154a1a2519041403151a8518390434381a08153a8a08384a1) = box17503_11_gram355_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a087708387a187a582a575a154a1a2519041403151a8518390434381a08153a8a08384a1 box17503_11_gram355_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a087708387a187a582a575a154a1a25190414031 box17503_11_gram355_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a0877083 box17503_11_gram355_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0 box17503_11_gram355_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a285 box17503_11_gram355_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x943242a1938192414321321021a94298927691a2976292a172a142a19781 box17503_11_gram355_run40_eq (box17503_11_gram355_run48_eq))))))

def box17503_11_gram355 : Tree 11 := .close 55 0x943242a1938192414321321021a94298927691a2976292a172a142a19781a94121a0a28591a282a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a05187a28582a0a980a087708387a187a582a575a154a1a2519041403151a8518390434381a08153a8a08384a1
private theorem box17503_11_gram355_checked : box17503_11_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram354_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram355_run (by decide +kernel)

private def box17503_11_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram354_right.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a28587a182a0a08787a575a1a251904151a8518390434381408153a870a884a1a081))).map Grid.toRows)
private def box17503_11_gram356_run0 : Option (Grid 11) := box17503_11_gram356_run0Rows.map Grid.ofRows
private theorem box17503_11_gram356_run0_eq : (box17503_11_gram354_right.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a28587a182a0a08787a575a1a251904151a8518390434381408153a870a884a1a081)) = box17503_11_gram356_run0 := by decide +kernel

private def box17503_11_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram356_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a28587a182a0a08787a575a1a251904151a8))).map Grid.toRows)
private def box17503_11_gram356_run8 : Option (Grid 11) := box17503_11_gram356_run8Rows.map Grid.ofRows
private theorem box17503_11_gram356_run8_eq : (box17503_11_gram356_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a28587a182a0a08787a575a1a251904151a8)) = box17503_11_gram356_run8 := by decide +kernel

private def box17503_11_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram356_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a285))).map Grid.toRows)
private def box17503_11_gram356_run16 : Option (Grid 11) := box17503_11_gram356_run16Rows.map Grid.ofRows
private theorem box17503_11_gram356_run16_eq : (box17503_11_gram356_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a285)) = box17503_11_gram356_run16 := by decide +kernel

private def box17503_11_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram356_run16.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a941a28591a282a021a09276))).map Grid.toRows)
private def box17503_11_gram356_run24 : Option (Grid 11) := box17503_11_gram356_run24Rows.map Grid.ofRows
private theorem box17503_11_gram356_run24_eq : (box17503_11_gram356_run16.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a941a28591a282a021a09276)) = box17503_11_gram356_run24 := by decide +kernel

private def box17503_11_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram356_run24.bind (run row17503Orientation.signs 3 0x9276976292a1))).map Grid.toRows)
private def box17503_11_gram356_run32 : Option (Grid 11) := box17503_11_gram356_run32Rows.map Grid.ofRows
private theorem box17503_11_gram356_run32_eq : (box17503_11_gram356_run24.bind (run row17503Orientation.signs 3 0x9276976292a1)) = box17503_11_gram356_run32 := by decide +kernel

private theorem box17503_11_gram356_run : box17503_11_gram354_right.bind (run row17503Orientation.signs 35 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a28587a182a0a08787a575a1a251904151a8518390434381408153a870a884a1a081) = box17503_11_gram356_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a28587a182a0a08787a575a1a251904151a8518390434381408153a870a884a1a081 box17503_11_gram356_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a28587a182a0a08787a575a1a251904151a8 box17503_11_gram356_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a285 box17503_11_gram356_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9276976292a172a19781a941a28591a282a021a09276 box17503_11_gram356_run24_eq (box17503_11_gram356_run32_eq))))

def box17503_11_gram356 : Tree 11 := .close 35 0x9276976292a172a19781a941a28591a282a021a09276a285725182a021a0a9805187a087a28587a182a0a08787a575a1a251904151a8518390434381408153a870a884a1a081
private theorem box17503_11_gram356_checked : box17503_11_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram354_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram356_run (by decide +kernel)

def box17503_11_gram354 : Tree 11 := .split 3 0xa083a3818031 8 10 (-112041907122223) box17503_11_gram355 box17503_11_gram356
private theorem box17503_11_gram354_checked : box17503_11_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram353_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram354_run box17503_11_gram354_left_eq box17503_11_gram354_right_eq box17503_11_gram355_checked box17503_11_gram356_checked

private def box17503_11_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram353_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_11_gram357_run0 : Option (Grid 11) := box17503_11_gram357_run0Rows.map Grid.ofRows
private theorem box17503_11_gram357_run0_eq : (box17503_11_gram353_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram357_run0 := by decide +kernel

private theorem box17503_11_gram357_run : box17503_11_gram353_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram357_run0 :=
  box17503_11_gram357_run0_eq

private def box17503_11_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram357_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram357_left : Option (Grid 11) := box17503_11_gram357_leftRows.map Grid.ofRows
private theorem box17503_11_gram357_left_eq : splitChild? row17503Orientation.signs box17503_11_gram357_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram357_left := by decide +kernel

private def box17503_11_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram357_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram357_right : Option (Grid 11) := box17503_11_gram357_rightRows.map Grid.ofRows
private theorem box17503_11_gram357_right_eq : splitChild? row17503Orientation.signs box17503_11_gram357_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram357_right := by decide +kernel

private theorem box17503_11_gram358_run : box17503_11_gram357_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram357_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram357_left

private def box17503_11_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram357_left 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram358_left : Option (Grid 11) := box17503_11_gram358_leftRows.map Grid.ofRows
private theorem box17503_11_gram358_left_eq : splitChild? row17503Orientation.signs box17503_11_gram357_left 0 0 1 10 (62136645636465) false = box17503_11_gram358_left := by decide +kernel

private def box17503_11_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram357_left 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram358_right : Option (Grid 11) := box17503_11_gram358_rightRows.map Grid.ofRows
private theorem box17503_11_gram358_right_eq : splitChild? row17503Orientation.signs box17503_11_gram357_left 0 0 1 10 (62136645636465) true = box17503_11_gram358_right := by decide +kernel

private def box17503_11_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram358_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381))).map Grid.toRows)
private def box17503_11_gram359_run0 : Option (Grid 11) := box17503_11_gram359_run0Rows.map Grid.ofRows
private theorem box17503_11_gram359_run0_eq : (box17503_11_gram358_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381)) = box17503_11_gram359_run0 := by decide +kernel

private theorem box17503_11_gram359_run : box17503_11_gram358_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381) = box17503_11_gram359_run0 :=
  box17503_11_gram359_run0_eq

private def box17503_11_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram359_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram359_left : Option (Grid 11) := box17503_11_gram359_leftRows.map Grid.ofRows
private theorem box17503_11_gram359_left_eq : splitChild? row17503Orientation.signs box17503_11_gram359_run0 0 0 1 8 (187267179800668) false = box17503_11_gram359_left := by decide +kernel

private def box17503_11_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram359_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram359_right : Option (Grid 11) := box17503_11_gram359_rightRows.map Grid.ofRows
private theorem box17503_11_gram359_right_eq : splitChild? row17503Orientation.signs box17503_11_gram359_run0 0 0 1 8 (187267179800668) true = box17503_11_gram359_right := by decide +kernel

private def box17503_11_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram359_left.bind (run row17503Orientation.signs 8 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a190a143814081a251a9419031215051a850a893849184518384a170a1a0818031))).map Grid.toRows)
private def box17503_11_gram360_run0 : Option (Grid 11) := box17503_11_gram360_run0Rows.map Grid.ofRows
private theorem box17503_11_gram360_run0_eq : (box17503_11_gram359_left.bind (run row17503Orientation.signs 8 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a190a143814081a251a9419031215051a850a893849184518384a170a1a0818031)) = box17503_11_gram360_run0 := by decide +kernel

private def box17503_11_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram360_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a190a143814081a251a9419031215051a8))).map Grid.toRows)
private def box17503_11_gram360_run8 : Option (Grid 11) := box17503_11_gram360_run8Rows.map Grid.ofRows
private theorem box17503_11_gram360_run8_eq : (box17503_11_gram360_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a190a143814081a251a9419031215051a8)) = box17503_11_gram360_run8 := by decide +kernel

private def box17503_11_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram360_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a1))).map Grid.toRows)
private def box17503_11_gram360_run16 : Option (Grid 11) := box17503_11_gram360_run16Rows.map Grid.ofRows
private theorem box17503_11_gram360_run16_eq : (box17503_11_gram360_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a1)) = box17503_11_gram360_run16 := by decide +kernel

private def box17503_11_gram360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram360_run16.bind (run row17503Orientation.signs 8 0x907390a270929762905292a1a251725121a0))).map Grid.toRows)
private def box17503_11_gram360_run24 : Option (Grid 11) := box17503_11_gram360_run24Rows.map Grid.ofRows
private theorem box17503_11_gram360_run24_eq : (box17503_11_gram360_run16.bind (run row17503Orientation.signs 8 0x907390a270929762905292a1a251725121a0)) = box17503_11_gram360_run24 := by decide +kernel

private def box17503_11_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram360_run24.bind (run row17503Orientation.signs 1 0x9073))).map Grid.toRows)
private def box17503_11_gram360_run32 : Option (Grid 11) := box17503_11_gram360_run32Rows.map Grid.ofRows
private theorem box17503_11_gram360_run32_eq : (box17503_11_gram360_run24.bind (run row17503Orientation.signs 1 0x9073)) = box17503_11_gram360_run32 := by decide +kernel

private theorem box17503_11_gram360_run : box17503_11_gram359_left.bind (run row17503Orientation.signs 33 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a190a143814081a251a9419031215051a850a893849184518384a170a1a0818031) = box17503_11_gram360_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a190a143814081a251a9419031215051a850a893849184518384a170a1a0818031 box17503_11_gram360_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a190a143814081a251a9419031215051a8 box17503_11_gram360_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a1 box17503_11_gram360_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x907390a270929762905292a1a251725121a0 box17503_11_gram360_run24_eq (box17503_11_gram360_run32_eq))))

def box17503_11_gram360 : Tree 11 := .close 33 0x907390a270929762905292a1a251725121a0a980927693849084904397a175a172a190a143814081a251a9419031215051a850a893849184518384a170a1a0818031
private theorem box17503_11_gram360_checked : box17503_11_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram359_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram360_run (by decide +kernel)

private def box17503_11_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram359_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a9809084a251403151a875a1438190412150512051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram361_run0 : Option (Grid 11) := box17503_11_gram361_run0Rows.map Grid.ofRows
private theorem box17503_11_gram361_run0_eq : (box17503_11_gram359_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a9809084a251403151a875a1438190412150512051a850a8918484a140a1a0818031)) = box17503_11_gram361_run0 := by decide +kernel

private def box17503_11_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram361_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a9809084a251403151a875a1438190412150))).map Grid.toRows)
private def box17503_11_gram361_run8 : Option (Grid 11) := box17503_11_gram361_run8Rows.map Grid.ofRows
private theorem box17503_11_gram361_run8_eq : (box17503_11_gram361_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a9809084a251403151a875a1438190412150)) = box17503_11_gram361_run8 := by decide +kernel

private def box17503_11_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram361_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a980))).map Grid.toRows)
private def box17503_11_gram361_run16 : Option (Grid 11) := box17503_11_gram361_run16Rows.map Grid.ofRows
private theorem box17503_11_gram361_run16_eq : (box17503_11_gram361_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a251725121a0a980)) = box17503_11_gram361_run16 := by decide +kernel

private def box17503_11_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram361_run16.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_11_gram361_run24 : Option (Grid 11) := box17503_11_gram361_run24Rows.map Grid.ofRows
private theorem box17503_11_gram361_run24_eq : (box17503_11_gram361_run16.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_11_gram361_run24 := by decide +kernel

private theorem box17503_11_gram361_run : box17503_11_gram359_right.bind (run row17503Orientation.signs 26 0x21a921a77296927697a192a1a251725121a0a9809084a251403151a875a1438190412150512051a850a8918484a140a1a0818031) = box17503_11_gram361_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a921a77296927697a192a1a251725121a0a9809084a251403151a875a1438190412150512051a850a8918484a140a1a0818031 box17503_11_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a921a77296927697a192a1a251725121a0a9809084a251403151a875a1438190412150 box17503_11_gram361_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a77296927697a192a1a251725121a0a980 box17503_11_gram361_run16_eq (box17503_11_gram361_run24_eq)))

def box17503_11_gram361 : Tree 11 := .close 26 0x21a921a77296927697a192a1a251725121a0a9809084a251403151a875a1438190412150512051a850a8918484a140a1a0818031
private theorem box17503_11_gram361_checked : box17503_11_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram359_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram361_run (by decide +kernel)

def box17503_11_gram359 : Tree 11 := .split 5 0xa0414031438153a8a381 1 8 (187267179800668) box17503_11_gram360 box17503_11_gram361
private theorem box17503_11_gram359_checked : box17503_11_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram358_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram359_run box17503_11_gram359_left_eq box17503_11_gram359_right_eq box17503_11_gram360_checked box17503_11_gram361_checked

private def box17503_11_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram358_right.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_11_gram362_run0 : Option (Grid 11) := box17503_11_gram362_run0Rows.map Grid.ofRows
private theorem box17503_11_gram362_run0_eq : (box17503_11_gram358_right.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_11_gram362_run0 := by decide +kernel

private theorem box17503_11_gram362_run : box17503_11_gram358_right.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_11_gram362_run0 :=
  box17503_11_gram362_run0_eq

private def box17503_11_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram362_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram362_left : Option (Grid 11) := box17503_11_gram362_leftRows.map Grid.ofRows
private theorem box17503_11_gram362_left_eq : splitChild? row17503Orientation.signs box17503_11_gram362_run0 0 0 1 8 (187267179800668) false = box17503_11_gram362_left := by decide +kernel

private def box17503_11_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram362_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram362_right : Option (Grid 11) := box17503_11_gram362_rightRows.map Grid.ofRows
private theorem box17503_11_gram362_right_eq : splitChild? row17503Orientation.signs box17503_11_gram362_run0 0 0 1 8 (187267179800668) true = box17503_11_gram362_right := by decide +kernel

private def box17503_11_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram362_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a98097a175a1a25151a8908490a1a9419041512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram363_run0 : Option (Grid 11) := box17503_11_gram363_run0Rows.map Grid.ofRows
private theorem box17503_11_gram363_run0_eq : (box17503_11_gram362_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a98097a175a1a25151a8908490a1a9419041512050a8918484a140a1a0818031)) = box17503_11_gram363_run0 := by decide +kernel

private def box17503_11_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram363_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a98097a175a1a25151a8908490a1a941))).map Grid.toRows)
private def box17503_11_gram363_run8 : Option (Grid 11) := box17503_11_gram363_run8Rows.map Grid.ofRows
private theorem box17503_11_gram363_run8_eq : (box17503_11_gram363_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a98097a175a1a25151a8908490a1a941)) = box17503_11_gram363_run8 := by decide +kernel

private def box17503_11_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram363_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a251725121a0))).map Grid.toRows)
private def box17503_11_gram363_run16 : Option (Grid 11) := box17503_11_gram363_run16Rows.map Grid.ofRows
private theorem box17503_11_gram363_run16_eq : (box17503_11_gram363_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a251725121a0)) = box17503_11_gram363_run16 := by decide +kernel

private theorem box17503_11_gram363_run : box17503_11_gram362_left.bind (run row17503Orientation.signs 22 0xa21021a99276a251725121a0a98097a175a1a25151a8908490a1a9419041512050a8918484a140a1a0818031) = box17503_11_gram363_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a251725121a0a98097a175a1a25151a8908490a1a9419041512050a8918484a140a1a0818031 box17503_11_gram363_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a251725121a0a98097a175a1a25151a8908490a1a941 box17503_11_gram363_run8_eq (box17503_11_gram363_run16_eq))

def box17503_11_gram363 : Tree 11 := .close 22 0xa21021a99276a251725121a0a98097a175a1a25151a8908490a1a9419041512050a8918484a140a1a0818031
private theorem box17503_11_gram363_checked : box17503_11_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram362_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram363_run (by decide +kernel)

private def box17503_11_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram362_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a251a0414031215051a897a14381a941512091a850a884a1a08184318031))).map Grid.toRows)
private def box17503_11_gram364_run0 : Option (Grid 11) := box17503_11_gram364_run0Rows.map Grid.ofRows
private theorem box17503_11_gram364_run0_eq : (box17503_11_gram362_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a251a0414031215051a897a14381a941512091a850a884a1a08184318031)) = box17503_11_gram364_run0 := by decide +kernel

private def box17503_11_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram364_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a251a0414031215051a897a14381))).map Grid.toRows)
private def box17503_11_gram364_run8 : Option (Grid 11) := box17503_11_gram364_run8Rows.map Grid.ofRows
private theorem box17503_11_gram364_run8_eq : (box17503_11_gram364_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a251a0414031215051a897a14381)) = box17503_11_gram364_run8 := by decide +kernel

private def box17503_11_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram364_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a0))).map Grid.toRows)
private def box17503_11_gram364_run16 : Option (Grid 11) := box17503_11_gram364_run16Rows.map Grid.ofRows
private theorem box17503_11_gram364_run16_eq : (box17503_11_gram364_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a0)) = box17503_11_gram364_run16 := by decide +kernel

private def box17503_11_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram364_run16.bind (run row17503Orientation.signs 1 0xa521))).map Grid.toRows)
private def box17503_11_gram364_run24 : Option (Grid 11) := box17503_11_gram364_run24Rows.map Grid.ofRows
private theorem box17503_11_gram364_run24_eq : (box17503_11_gram364_run16.bind (run row17503Orientation.signs 1 0xa521)) = box17503_11_gram364_run24 := by decide +kernel

private theorem box17503_11_gram364_run : box17503_11_gram362_right.bind (run row17503Orientation.signs 25 0xa52121a05120a21021a99276a251725121a075a1a251a0414031215051a897a14381a941512091a850a884a1a08184318031) = box17503_11_gram364_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa52121a05120a21021a99276a251725121a075a1a251a0414031215051a897a14381a941512091a850a884a1a08184318031 box17503_11_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa52121a05120a21021a99276a251725121a075a1a251a0414031215051a897a14381 box17503_11_gram364_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa52121a05120a21021a99276a251725121a0 box17503_11_gram364_run16_eq (box17503_11_gram364_run24_eq)))

def box17503_11_gram364 : Tree 11 := .close 25 0xa52121a05120a21021a99276a251725121a075a1a251a0414031215051a897a14381a941512091a850a884a1a08184318031
private theorem box17503_11_gram364_checked : box17503_11_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram362_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram364_run (by decide +kernel)

def box17503_11_gram362 : Tree 11 := .split 3 0xa04140314381 1 8 (187267179800668) box17503_11_gram363 box17503_11_gram364
private theorem box17503_11_gram362_checked : box17503_11_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram358_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram362_run box17503_11_gram362_left_eq box17503_11_gram362_right_eq box17503_11_gram363_checked box17503_11_gram364_checked

def box17503_11_gram358 : Tree 11 := .split 0 0x0 1 10 (62136645636465) box17503_11_gram359 box17503_11_gram362
private theorem box17503_11_gram358_checked : box17503_11_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram357_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram358_run box17503_11_gram358_left_eq box17503_11_gram358_right_eq box17503_11_gram359_checked box17503_11_gram362_checked

private def box17503_11_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram357_right.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_11_gram365_run0 : Option (Grid 11) := box17503_11_gram365_run0Rows.map Grid.ofRows
private theorem box17503_11_gram365_run0_eq : (box17503_11_gram357_right.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_11_gram365_run0 := by decide +kernel

private theorem box17503_11_gram365_run : box17503_11_gram357_right.bind (run row17503Orientation.signs 2 0x40314381) = box17503_11_gram365_run0 :=
  box17503_11_gram365_run0_eq

private def box17503_11_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram365_run0 0 0 1 10 (62136645636465) false).map Grid.toRows)
private def box17503_11_gram365_left : Option (Grid 11) := box17503_11_gram365_leftRows.map Grid.ofRows
private theorem box17503_11_gram365_left_eq : splitChild? row17503Orientation.signs box17503_11_gram365_run0 0 0 1 10 (62136645636465) false = box17503_11_gram365_left := by decide +kernel

private def box17503_11_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram365_run0 0 0 1 10 (62136645636465) true).map Grid.toRows)
private def box17503_11_gram365_right : Option (Grid 11) := box17503_11_gram365_rightRows.map Grid.ofRows
private theorem box17503_11_gram365_right_eq : splitChild? row17503Orientation.signs box17503_11_gram365_run0 0 0 1 10 (62136645636465) true = box17503_11_gram365_right := by decide +kernel

private def box17503_11_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram365_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381a041))).map Grid.toRows)
private def box17503_11_gram366_run0 : Option (Grid 11) := box17503_11_gram366_run0Rows.map Grid.ofRows
private theorem box17503_11_gram366_run0_eq : (box17503_11_gram365_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381a041)) = box17503_11_gram366_run0 := by decide +kernel

private def box17503_11_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram366_run0.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_11_gram366_run8 : Option (Grid 11) := box17503_11_gram366_run8Rows.map Grid.ofRows
private theorem box17503_11_gram366_run8_eq : (box17503_11_gram366_run0.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_11_gram366_run8 := by decide +kernel

private theorem box17503_11_gram366_run : box17503_11_gram365_left.bind (run row17503Orientation.signs 9 0x87a187a575a1a25151a8518353a8a381a041) = box17503_11_gram366_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a187a575a1a25151a8518353a8a381a041 box17503_11_gram366_run0_eq (box17503_11_gram366_run8_eq)

private def box17503_11_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram366_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram366_left : Option (Grid 11) := box17503_11_gram366_leftRows.map Grid.ofRows
private theorem box17503_11_gram366_left_eq : splitChild? row17503Orientation.signs box17503_11_gram366_run8 0 0 1 8 (187267179800668) false = box17503_11_gram366_left := by decide +kernel

private def box17503_11_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram366_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram366_right : Option (Grid 11) := box17503_11_gram366_rightRows.map Grid.ofRows
private theorem box17503_11_gram366_right_eq : splitChild? row17503Orientation.signs box17503_11_gram366_run8 0 0 1 8 (187267179800668) true = box17503_11_gram366_right := by decide +kernel

private def box17503_11_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram366_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram367_run0 : Option (Grid 11) := box17503_11_gram367_run0Rows.map Grid.ofRows
private theorem box17503_11_gram367_run0_eq : (box17503_11_gram366_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031)) = box17503_11_gram367_run0 := by decide +kernel

private def box17503_11_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram367_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a1a981))).map Grid.toRows)
private def box17503_11_gram367_run8 : Option (Grid 11) := box17503_11_gram367_run8Rows.map Grid.ofRows
private theorem box17503_11_gram367_run8_eq : (box17503_11_gram367_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a1a981)) = box17503_11_gram367_run8 := by decide +kernel

private theorem box17503_11_gram367_run : box17503_11_gram366_left.bind (run row17503Orientation.signs 14 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031) = box17503_11_gram367_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031 box17503_11_gram367_run0_eq (box17503_11_gram367_run8_eq)

def box17503_11_gram367 : Tree 11 := .close 14 0xa21021a99276a28597a1a981725182a021a051a8918484a1a0818031
private theorem box17503_11_gram367_checked : box17503_11_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram366_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram367_run (by decide +kernel)

private def box17503_11_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram366_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a19781a2517251a94121a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram368_run0 : Option (Grid 11) := box17503_11_gram368_run0Rows.map Grid.ofRows
private theorem box17503_11_gram368_run0_eq : (box17503_11_gram366_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a19781a2517251a94121a051a850a8918484a1a0818031)) = box17503_11_gram368_run0 := by decide +kernel

private def box17503_11_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram368_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a19781a2517251))).map Grid.toRows)
private def box17503_11_gram368_run8 : Option (Grid 11) := box17503_11_gram368_run8Rows.map Grid.ofRows
private theorem box17503_11_gram368_run8_eq : (box17503_11_gram368_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a19781a2517251)) = box17503_11_gram368_run8 := by decide +kernel

private def box17503_11_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram368_run8.bind (run row17503Orientation.signs 2 0xa52121a0))).map Grid.toRows)
private def box17503_11_gram368_run16 : Option (Grid 11) := box17503_11_gram368_run16Rows.map Grid.ofRows
private theorem box17503_11_gram368_run16_eq : (box17503_11_gram368_run8.bind (run row17503Orientation.signs 2 0xa52121a0)) = box17503_11_gram368_run16 := by decide +kernel

private theorem box17503_11_gram368_run : box17503_11_gram366_right.bind (run row17503Orientation.signs 18 0xa52121a05120a21021a9927697a19781a2517251a94121a051a850a8918484a1a0818031) = box17503_11_gram368_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa52121a05120a21021a9927697a19781a2517251a94121a051a850a8918484a1a0818031 box17503_11_gram368_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa52121a05120a21021a9927697a19781a2517251 box17503_11_gram368_run8_eq (box17503_11_gram368_run16_eq))

def box17503_11_gram368 : Tree 11 := .close 18 0xa52121a05120a21021a9927697a19781a2517251a94121a051a850a8918484a1a0818031
private theorem box17503_11_gram368_checked : box17503_11_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram366_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram368_run (by decide +kernel)

def box17503_11_gram366 : Tree 11 := .split 9 0x87a187a575a1a25151a8518353a8a381a041 1 8 (187267179800668) box17503_11_gram367 box17503_11_gram368
private theorem box17503_11_gram366_checked : box17503_11_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram365_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram366_run box17503_11_gram366_left_eq box17503_11_gram366_right_eq box17503_11_gram367_checked box17503_11_gram368_checked

private def box17503_11_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram365_right.bind (run row17503Orientation.signs 3 0xa04153a8a381))).map Grid.toRows)
private def box17503_11_gram369_run0 : Option (Grid 11) := box17503_11_gram369_run0Rows.map Grid.ofRows
private theorem box17503_11_gram369_run0_eq : (box17503_11_gram365_right.bind (run row17503Orientation.signs 3 0xa04153a8a381)) = box17503_11_gram369_run0 := by decide +kernel

private theorem box17503_11_gram369_run : box17503_11_gram365_right.bind (run row17503Orientation.signs 3 0xa04153a8a381) = box17503_11_gram369_run0 :=
  box17503_11_gram369_run0_eq

private def box17503_11_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram369_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram369_left : Option (Grid 11) := box17503_11_gram369_leftRows.map Grid.ofRows
private theorem box17503_11_gram369_left_eq : splitChild? row17503Orientation.signs box17503_11_gram369_run0 0 0 1 8 (187267179800668) false = box17503_11_gram369_left := by decide +kernel

private def box17503_11_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram369_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram369_right : Option (Grid 11) := box17503_11_gram369_rightRows.map Grid.ofRows
private theorem box17503_11_gram369_right_eq : splitChild? row17503Orientation.signs box17503_11_gram369_run0 0 0 1 8 (187267179800668) true = box17503_11_gram369_right := by decide +kernel

private def box17503_11_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram369_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a0927697a175a172a1a981a25151a89184518384a1a0818031))).map Grid.toRows)
private def box17503_11_gram370_run0 : Option (Grid 11) := box17503_11_gram370_run0Rows.map Grid.ofRows
private theorem box17503_11_gram370_run0_eq : (box17503_11_gram369_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a0927697a175a172a1a981a25151a89184518384a1a0818031)) = box17503_11_gram370_run0 := by decide +kernel

private def box17503_11_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram370_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a0927697a175a172a1))).map Grid.toRows)
private def box17503_11_gram370_run8 : Option (Grid 11) := box17503_11_gram370_run8Rows.map Grid.ofRows
private theorem box17503_11_gram370_run8_eq : (box17503_11_gram370_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a0927697a175a172a1)) = box17503_11_gram370_run8 := by decide +kernel

private def box17503_11_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram370_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276a285976292a1))).map Grid.toRows)
private def box17503_11_gram370_run16 : Option (Grid 11) := box17503_11_gram370_run16Rows.map Grid.ofRows
private theorem box17503_11_gram370_run16_eq : (box17503_11_gram370_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276a285976292a1)) = box17503_11_gram370_run16 := by decide +kernel

private theorem box17503_11_gram370_run : box17503_11_gram369_left.bind (run row17503Orientation.signs 23 0x21a7219772969276a285976292a1a251725182a021a0927697a175a172a1a981a25151a89184518384a1a0818031) = box17503_11_gram370_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a285976292a1a251725182a021a0927697a175a172a1a981a25151a89184518384a1a0818031 box17503_11_gram370_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a285976292a1a251725182a021a0927697a175a172a1 box17503_11_gram370_run8_eq (box17503_11_gram370_run16_eq))

def box17503_11_gram370 : Tree 11 := .close 23 0x21a7219772969276a285976292a1a251725182a021a0927697a175a172a1a981a25151a89184518384a1a0818031
private theorem box17503_11_gram370_checked : box17503_11_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram369_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram370_run (by decide +kernel)

private def box17503_11_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram369_right.bind (run row17503Orientation.signs 8 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1a251403151a89384438190412150512091a851a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram371_run0 : Option (Grid 11) := box17503_11_gram371_run0Rows.map Grid.ofRows
private theorem box17503_11_gram371_run0_eq : (box17503_11_gram369_right.bind (run row17503Orientation.signs 8 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1a251403151a89384438190412150512091a851a850a8918484a140a1a0818031)) = box17503_11_gram371_run0 := by decide +kernel

private def box17503_11_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram371_run0.bind (run row17503Orientation.signs 8 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1a251403151a893844381904121505120))).map Grid.toRows)
private def box17503_11_gram371_run8 : Option (Grid 11) := box17503_11_gram371_run8Rows.map Grid.ofRows
private theorem box17503_11_gram371_run8_eq : (box17503_11_gram371_run0.bind (run row17503Orientation.signs 8 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1a251403151a893844381904121505120)) = box17503_11_gram371_run8 := by decide +kernel

private def box17503_11_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram371_run8.bind (run row17503Orientation.signs 8 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1))).map Grid.toRows)
private def box17503_11_gram371_run16 : Option (Grid 11) := box17503_11_gram371_run16Rows.map Grid.ofRows
private theorem box17503_11_gram371_run16_eq : (box17503_11_gram371_run8.bind (run row17503Orientation.signs 8 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1)) = box17503_11_gram371_run16 := by decide +kernel

private def box17503_11_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram371_run16.bind (run row17503Orientation.signs 8 0x934242a121a0321021a94298927697a192a1))).map Grid.toRows)
private def box17503_11_gram371_run24 : Option (Grid 11) := box17503_11_gram371_run24Rows.map Grid.ofRows
private theorem box17503_11_gram371_run24_eq : (box17503_11_gram371_run16.bind (run row17503Orientation.signs 8 0x934242a121a0321021a94298927697a192a1)) = box17503_11_gram371_run24 := by decide +kernel

private def box17503_11_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram371_run24.bind (run row17503Orientation.signs 1 0x9342))).map Grid.toRows)
private def box17503_11_gram371_run32 : Option (Grid 11) := box17503_11_gram371_run32Rows.map Grid.ofRows
private theorem box17503_11_gram371_run32_eq : (box17503_11_gram371_run24.bind (run row17503Orientation.signs 1 0x9342)) = box17503_11_gram371_run32 := by decide +kernel

private theorem box17503_11_gram371_run : box17503_11_gram369_right.bind (run row17503Orientation.signs 33 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1a251403151a89384438190412150512091a851a850a8918484a140a1a0818031) = box17503_11_gram371_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1a251403151a89384438190412150512091a851a850a8918484a140a1a0818031 box17503_11_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1a251403151a893844381904121505120 box17503_11_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1 box17503_11_gram371_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x934242a121a0321021a94298927697a192a1 box17503_11_gram371_run24_eq (box17503_11_gram371_run32_eq))))

def box17503_11_gram371 : Tree 11 := .close 33 0x934242a121a0321021a94298927697a192a1a251725182a042a021a0a980908475a1a251403151a89384438190412150512091a851a850a8918484a140a1a0818031
private theorem box17503_11_gram371_checked : box17503_11_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram369_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram371_run (by decide +kernel)

def box17503_11_gram369 : Tree 11 := .split 3 0xa04153a8a381 1 8 (187267179800668) box17503_11_gram370 box17503_11_gram371
private theorem box17503_11_gram369_checked : box17503_11_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram365_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram369_run box17503_11_gram369_left_eq box17503_11_gram369_right_eq box17503_11_gram370_checked box17503_11_gram371_checked

def box17503_11_gram365 : Tree 11 := .split 2 0x40314381 1 10 (62136645636465) box17503_11_gram366 box17503_11_gram369
private theorem box17503_11_gram365_checked : box17503_11_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram357_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram365_run box17503_11_gram365_left_eq box17503_11_gram365_right_eq box17503_11_gram366_checked box17503_11_gram369_checked

def box17503_11_gram357 : Tree 11 := .split 1 0x8431 8 10 (-112041907122223) box17503_11_gram358 box17503_11_gram365
private theorem box17503_11_gram357_checked : box17503_11_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram353_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram357_run box17503_11_gram357_left_eq box17503_11_gram357_right_eq box17503_11_gram358_checked box17503_11_gram365_checked

def box17503_11_gram353 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram354 box17503_11_gram357
private theorem box17503_11_gram353_checked : box17503_11_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram323_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram353_run box17503_11_gram353_left_eq box17503_11_gram353_right_eq box17503_11_gram354_checked box17503_11_gram357_checked

def box17503_11_gram323 : Tree 11 := .split 0 0x0 8 10 (-124518222493662) box17503_11_gram324 box17503_11_gram353
theorem box17503_11_gram323_checked : box17503_11_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram322_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram323_run box17503_11_gram323_left_eq box17503_11_gram323_right_eq box17503_11_gram324_checked box17503_11_gram353_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
