module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_31_gram30_run : box30328_31_gram29_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram29_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram29_left

private def box30328_31_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram29_left 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram30_left : Option (Grid 12) := box30328_31_gram30_leftRows.map Grid.ofRows
private theorem box30328_31_gram30_left_eq : splitChild? row30328Orientation.signs box30328_31_gram29_left 0 0 5 7 (-190008291879914) false = box30328_31_gram30_left := by decide +kernel

private def box30328_31_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram29_left 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram30_right : Option (Grid 12) := box30328_31_gram30_rightRows.map Grid.ofRows
private theorem box30328_31_gram30_right_eq : splitChild? row30328Orientation.signs box30328_31_gram29_left 0 0 5 7 (-190008291879914) true = box30328_31_gram30_right := by decide +kernel

private def box30328_31_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram30_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram31_run0 : Option (Grid 12) := box30328_31_gram31_run0Rows.map Grid.ofRows
private theorem box30328_31_gram31_run0_eq : (box30328_31_gram30_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram31_run0 := by decide +kernel

private theorem box30328_31_gram31_run : box30328_31_gram30_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram31_run0 :=
  box30328_31_gram31_run0_eq

private def box30328_31_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram31_run0 0 0 0 5 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram31_left : Option (Grid 12) := box30328_31_gram31_leftRows.map Grid.ofRows
private theorem box30328_31_gram31_left_eq : splitChild? row30328Orientation.signs box30328_31_gram31_run0 0 0 0 5 (86448839603442) false = box30328_31_gram31_left := by decide +kernel

private def box30328_31_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram31_run0 0 0 0 5 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram31_right : Option (Grid 12) := box30328_31_gram31_rightRows.map Grid.ofRows
private theorem box30328_31_gram31_right_eq : splitChild? row30328Orientation.signs box30328_31_gram31_run0 0 0 0 5 (86448839603442) true = box30328_31_gram31_right := by decide +kernel

private def box30328_31_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram31_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_31_gram32_run0 : Option (Grid 12) := box30328_31_gram32_run0Rows.map Grid.ofRows
private theorem box30328_31_gram32_run0_eq : (box30328_31_gram31_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_31_gram32_run0 := by decide +kernel

private theorem box30328_31_gram32_run : box30328_31_gram31_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_31_gram32_run0 :=
  box30328_31_gram32_run0_eq

private def box30328_31_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram32_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram32_left : Option (Grid 12) := box30328_31_gram32_leftRows.map Grid.ofRows
private theorem box30328_31_gram32_left_eq : splitChild? row30328Orientation.signs box30328_31_gram32_run0 0 0 0 7 (86448839603442) false = box30328_31_gram32_left := by decide +kernel

private def box30328_31_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram32_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram32_right : Option (Grid 12) := box30328_31_gram32_rightRows.map Grid.ofRows
private theorem box30328_31_gram32_right_eq : splitChild? row30328Orientation.signs box30328_31_gram32_run0 0 0 0 7 (86448839603442) true = box30328_31_gram32_right := by decide +kernel

private def box30328_31_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram32_left.bind (run row30328Orientation.signs 3 0xa075a0727210))).map Grid.toRows)
private def box30328_31_gram33_run0 : Option (Grid 12) := box30328_31_gram33_run0Rows.map Grid.ofRows
private theorem box30328_31_gram33_run0_eq : (box30328_31_gram32_left.bind (run row30328Orientation.signs 3 0xa075a0727210)) = box30328_31_gram33_run0 := by decide +kernel

private theorem box30328_31_gram33_run : box30328_31_gram32_left.bind (run row30328Orientation.signs 3 0xa075a0727210) = box30328_31_gram33_run0 :=
  box30328_31_gram33_run0_eq

def box30328_31_gram33 : Tree 12 := .close 3 0xa075a0727210
private theorem box30328_31_gram33_checked : box30328_31_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram32_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram33_run (by decide +kernel)

private def box30328_31_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram32_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_31_gram34_run0 : Option (Grid 12) := box30328_31_gram34_run0Rows.map Grid.ofRows
private theorem box30328_31_gram34_run0_eq : (box30328_31_gram32_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_31_gram34_run0 := by decide +kernel

private theorem box30328_31_gram34_run : box30328_31_gram32_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_31_gram34_run0 :=
  box30328_31_gram34_run0_eq

private def box30328_31_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram34_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram34_left : Option (Grid 12) := box30328_31_gram34_leftRows.map Grid.ofRows
private theorem box30328_31_gram34_left_eq : splitChild? row30328Orientation.signs box30328_31_gram34_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram34_left := by decide +kernel

private def box30328_31_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram34_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram34_right : Option (Grid 12) := box30328_31_gram34_rightRows.map Grid.ofRows
private theorem box30328_31_gram34_right_eq : splitChild? row30328Orientation.signs box30328_31_gram34_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram34_right := by decide +kernel

private def box30328_31_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram34_left.bind (run row30328Orientation.signs 10 0xa075a072a051721072b5a1b5b2a571a5ba757120))).map Grid.toRows)
private def box30328_31_gram35_run0 : Option (Grid 12) := box30328_31_gram35_run0Rows.map Grid.ofRows
private theorem box30328_31_gram35_run0_eq : (box30328_31_gram34_left.bind (run row30328Orientation.signs 10 0xa075a072a051721072b5a1b5b2a571a5ba757120)) = box30328_31_gram35_run0 := by decide +kernel

private theorem box30328_31_gram35_run : box30328_31_gram34_left.bind (run row30328Orientation.signs 10 0xa075a072a051721072b5a1b5b2a571a5ba757120) = box30328_31_gram35_run0 :=
  box30328_31_gram35_run0_eq

def box30328_31_gram35 : Tree 12 := .close 10 0xa075a072a051721072b5a1b5b2a571a5ba757120
private theorem box30328_31_gram35_checked : box30328_31_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram35_run (by decide +kernel)

private def box30328_31_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram34_right.bind (run row30328Orientation.signs 2 0xa075a072))).map Grid.toRows)
private def box30328_31_gram36_run0 : Option (Grid 12) := box30328_31_gram36_run0Rows.map Grid.ofRows
private theorem box30328_31_gram36_run0_eq : (box30328_31_gram34_right.bind (run row30328Orientation.signs 2 0xa075a072)) = box30328_31_gram36_run0 := by decide +kernel

private theorem box30328_31_gram36_run : box30328_31_gram34_right.bind (run row30328Orientation.signs 2 0xa075a072) = box30328_31_gram36_run0 :=
  box30328_31_gram36_run0_eq

def box30328_31_gram36 : Tree 12 := .close 2 0xa075a072
private theorem box30328_31_gram36_checked : box30328_31_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram34_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram36_run (by decide +kernel)

def box30328_31_gram34 : Tree 12 := .split 1 0x7230 5 7 (-199853574764677) box30328_31_gram35 box30328_31_gram36
private theorem box30328_31_gram34_checked : box30328_31_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram32_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram34_run box30328_31_gram34_left_eq box30328_31_gram34_right_eq box30328_31_gram35_checked box30328_31_gram36_checked

def box30328_31_gram32 : Tree 12 := .split 2 0xa0512150 0 7 (86448839603442) box30328_31_gram33 box30328_31_gram34
private theorem box30328_31_gram32_checked : box30328_31_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram31_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram32_run box30328_31_gram32_left_eq box30328_31_gram32_right_eq box30328_31_gram33_checked box30328_31_gram34_checked

private def box30328_31_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram31_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram37_run0 : Option (Grid 12) := box30328_31_gram37_run0Rows.map Grid.ofRows
private theorem box30328_31_gram37_run0_eq : (box30328_31_gram31_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram37_run0 := by decide +kernel

private theorem box30328_31_gram37_run : box30328_31_gram31_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram37_run0 :=
  box30328_31_gram37_run0_eq

private def box30328_31_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram37_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram37_left : Option (Grid 12) := box30328_31_gram37_leftRows.map Grid.ofRows
private theorem box30328_31_gram37_left_eq : splitChild? row30328Orientation.signs box30328_31_gram37_run0 0 0 0 7 (86448839603442) false = box30328_31_gram37_left := by decide +kernel

private def box30328_31_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram37_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram37_right : Option (Grid 12) := box30328_31_gram37_rightRows.map Grid.ofRows
private theorem box30328_31_gram37_right_eq : splitChild? row30328Orientation.signs box30328_31_gram37_run0 0 0 0 7 (86448839603442) true = box30328_31_gram37_right := by decide +kernel

private def box30328_31_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram37_left.bind (run row30328Orientation.signs 16 0xb071b051b170712072b571a5b075b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_31_gram38_run0 : Option (Grid 12) := box30328_31_gram38_run0Rows.map Grid.ofRows
private theorem box30328_31_gram38_run0_eq : (box30328_31_gram37_left.bind (run row30328Orientation.signs 16 0xb071b051b170712072b571a5b075b073b3a2a372a172b052b271327071207210)) = box30328_31_gram38_run0 := by decide +kernel

private theorem box30328_31_gram38_run : box30328_31_gram37_left.bind (run row30328Orientation.signs 16 0xb071b051b170712072b571a5b075b073b3a2a372a172b052b271327071207210) = box30328_31_gram38_run0 :=
  box30328_31_gram38_run0_eq

def box30328_31_gram38 : Tree 12 := .close 16 0xb071b051b170712072b571a5b075b073b3a2a372a172b052b271327071207210
private theorem box30328_31_gram38_checked : box30328_31_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram37_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram38_run (by decide +kernel)

private def box30328_31_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram37_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_31_gram39_run0 : Option (Grid 12) := box30328_31_gram39_run0Rows.map Grid.ofRows
private theorem box30328_31_gram39_run0_eq : (box30328_31_gram37_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_31_gram39_run0 := by decide +kernel

private theorem box30328_31_gram39_run : box30328_31_gram37_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_31_gram39_run0 :=
  box30328_31_gram39_run0_eq

private def box30328_31_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram39_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram39_left : Option (Grid 12) := box30328_31_gram39_leftRows.map Grid.ofRows
private theorem box30328_31_gram39_left_eq : splitChild? row30328Orientation.signs box30328_31_gram39_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram39_left := by decide +kernel

private def box30328_31_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram39_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram39_right : Option (Grid 12) := box30328_31_gram39_rightRows.map Grid.ofRows
private theorem box30328_31_gram39_right_eq : splitChild? row30328Orientation.signs box30328_31_gram39_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram39_right := by decide +kernel

private def box30328_31_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram39_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram40_run0 : Option (Grid 12) := box30328_31_gram40_run0Rows.map Grid.ofRows
private theorem box30328_31_gram40_run0_eq : (box30328_31_gram39_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram40_run0 := by decide +kernel

private theorem box30328_31_gram40_run : box30328_31_gram39_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram40_run0 :=
  box30328_31_gram40_run0_eq

private def box30328_31_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram40_run0 0 0 0 5 (92051113150987) false).map Grid.toRows)
private def box30328_31_gram40_left : Option (Grid 12) := box30328_31_gram40_leftRows.map Grid.ofRows
private theorem box30328_31_gram40_left_eq : splitChild? row30328Orientation.signs box30328_31_gram40_run0 0 0 0 5 (92051113150987) false = box30328_31_gram40_left := by decide +kernel

private def box30328_31_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram40_run0 0 0 0 5 (92051113150987) true).map Grid.toRows)
private def box30328_31_gram40_right : Option (Grid 12) := box30328_31_gram40_rightRows.map Grid.ofRows
private theorem box30328_31_gram40_right_eq : splitChild? row30328Orientation.signs box30328_31_gram40_run0 0 0 0 5 (92051113150987) true = box30328_31_gram40_right := by decide +kernel

private def box30328_31_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram40_left.bind (run row30328Orientation.signs 5 0xb0a5b075a075b052a051))).map Grid.toRows)
private def box30328_31_gram41_run0 : Option (Grid 12) := box30328_31_gram41_run0Rows.map Grid.ofRows
private theorem box30328_31_gram41_run0_eq : (box30328_31_gram40_left.bind (run row30328Orientation.signs 5 0xb0a5b075a075b052a051)) = box30328_31_gram41_run0 := by decide +kernel

private theorem box30328_31_gram41_run : box30328_31_gram40_left.bind (run row30328Orientation.signs 5 0xb0a5b075a075b052a051) = box30328_31_gram41_run0 :=
  box30328_31_gram41_run0_eq

def box30328_31_gram41 : Tree 12 := .close 5 0xb0a5b075a075b052a051
private theorem box30328_31_gram41_checked : box30328_31_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram40_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram41_run (by decide +kernel)

private def box30328_31_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram40_right.bind (run row30328Orientation.signs 32 0x53b731b7b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7a372b3a03120321031b7b073b3a0b073a372a072b3a03270712031207210a372a072327071207210b0524251a0512150))).map Grid.toRows)
private def box30328_31_gram42_run0 : Option (Grid 12) := box30328_31_gram42_run0Rows.map Grid.ofRows
private theorem box30328_31_gram42_run0_eq : (box30328_31_gram40_right.bind (run row30328Orientation.signs 32 0x53b731b7b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7a372b3a03120321031b7b073b3a0b073a372a072b3a03270712031207210a372a072327071207210b0524251a0512150)) = box30328_31_gram42_run0 := by decide +kernel

private def box30328_31_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram42_run0.bind (run row30328Orientation.signs 8 0x53b731b7b3a0a372321031b7b073b3a0))).map Grid.toRows)
private def box30328_31_gram42_run32 : Option (Grid 12) := box30328_31_gram42_run32Rows.map Grid.ofRows
private theorem box30328_31_gram42_run32_eq : (box30328_31_gram42_run0.bind (run row30328Orientation.signs 8 0x53b731b7b3a0a372321031b7b073b3a0)) = box30328_31_gram42_run32 := by decide +kernel

private theorem box30328_31_gram42_run : box30328_31_gram40_right.bind (run row30328Orientation.signs 40 0x53b731b7b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7a372b3a03120321031b7b073b3a0b073a372a072b3a03270712031207210a372a072327071207210b0524251a0512150) = box30328_31_gram42_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x53b731b7b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7a372b3a03120321031b7b073b3a0b073a372a072b3a03270712031207210a372a072327071207210b0524251a0512150 box30328_31_gram42_run0_eq (box30328_31_gram42_run32_eq)

private def box30328_31_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram42_run32 0 0 0 7 (92051113150987) false).map Grid.toRows)
private def box30328_31_gram42_left : Option (Grid 12) := box30328_31_gram42_leftRows.map Grid.ofRows
private theorem box30328_31_gram42_left_eq : splitChild? row30328Orientation.signs box30328_31_gram42_run32 0 0 0 7 (92051113150987) false = box30328_31_gram42_left := by decide +kernel

private def box30328_31_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram42_run32 0 0 0 7 (92051113150987) true).map Grid.toRows)
private def box30328_31_gram42_right : Option (Grid 12) := box30328_31_gram42_rightRows.map Grid.ofRows
private theorem box30328_31_gram42_right_eq : splitChild? row30328Orientation.signs box30328_31_gram42_run32 0 0 0 7 (92051113150987) true = box30328_31_gram42_right := by decide +kernel

private def box30328_31_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram42_left.bind (run row30328Orientation.signs 2 0x21707250))).map Grid.toRows)
private def box30328_31_gram43_run0 : Option (Grid 12) := box30328_31_gram43_run0Rows.map Grid.ofRows
private theorem box30328_31_gram43_run0_eq : (box30328_31_gram42_left.bind (run row30328Orientation.signs 2 0x21707250)) = box30328_31_gram43_run0 := by decide +kernel

private theorem box30328_31_gram43_run : box30328_31_gram42_left.bind (run row30328Orientation.signs 2 0x21707250) = box30328_31_gram43_run0 :=
  box30328_31_gram43_run0_eq

def box30328_31_gram43 : Tree 12 := .close 2 0x21707250
private theorem box30328_31_gram43_checked : box30328_31_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram43_run (by decide +kernel)

private def box30328_31_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram42_right.bind (run row30328Orientation.signs 32 0x63426432427174614361634164a963b8865374a243a2748243826172a6326532a43276b142714231713063b843b88276b375b4838653a25343a274824382a3726372617287326532743276b1427142315320312074107210321063b882b6b3758653a253825343a2a37263726172635265324231403165b063708230713053203120321043b853b7b0738073875363726072b3703170723071207210))).map Grid.toRows)
private def box30328_31_gram44_run0 : Option (Grid 12) := box30328_31_gram44_run0Rows.map Grid.ofRows
private theorem box30328_31_gram44_run0_eq : (box30328_31_gram42_right.bind (run row30328Orientation.signs 32 0x63426432427174614361634164a963b8865374a243a2748243826172a6326532a43276b142714231713063b843b88276b375b4838653a25343a274824382a3726372617287326532743276b1427142315320312074107210321063b882b6b3758653a253825343a2a37263726172635265324231403165b063708230713053203120321043b853b7b0738073875363726072b3703170723071207210)) = box30328_31_gram44_run0 := by decide +kernel

private def box30328_31_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram44_run0.bind (run row30328Orientation.signs 32 0x63426432427174614361634164a963b8865374a243a2748243826172a6326532a43276b142714231713063b843b88276b375b4838653a25343a274824382a3726372617287326532743276b1427142315320312074107210321063b8))).map Grid.toRows)
private def box30328_31_gram44_run32 : Option (Grid 12) := box30328_31_gram44_run32Rows.map Grid.ofRows
private theorem box30328_31_gram44_run32_eq : (box30328_31_gram44_run0.bind (run row30328Orientation.signs 32 0x63426432427174614361634164a963b8865374a243a2748243826172a6326532a43276b142714231713063b843b88276b375b4838653a25343a274824382a3726372617287326532743276b1427142315320312074107210321063b8)) = box30328_31_gram44_run32 := by decide +kernel

private def box30328_31_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram44_run32.bind (run row30328Orientation.signs 14 0x63426432427174614361634164a963b8865374a243a2748243826172))).map Grid.toRows)
private def box30328_31_gram44_run64 : Option (Grid 12) := box30328_31_gram44_run64Rows.map Grid.ofRows
private theorem box30328_31_gram44_run64_eq : (box30328_31_gram44_run32.bind (run row30328Orientation.signs 14 0x63426432427174614361634164a963b8865374a243a2748243826172)) = box30328_31_gram44_run64 := by decide +kernel

private theorem box30328_31_gram44_run : box30328_31_gram42_right.bind (run row30328Orientation.signs 78 0x63426432427174614361634164a963b8865374a243a2748243826172a6326532a43276b142714231713063b843b88276b375b4838653a25343a274824382a3726372617287326532743276b1427142315320312074107210321063b882b6b3758653a253825343a2a37263726172635265324231403165b063708230713053203120321043b853b7b0738073875363726072b3703170723071207210) = box30328_31_gram44_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x63426432427174614361634164a963b8865374a243a2748243826172a6326532a43276b142714231713063b843b88276b375b4838653a25343a274824382a3726372617287326532743276b1427142315320312074107210321063b882b6b3758653a253825343a2a37263726172635265324231403165b063708230713053203120321043b853b7b0738073875363726072b3703170723071207210 box30328_31_gram44_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x63426432427174614361634164a963b8865374a243a2748243826172a6326532a43276b142714231713063b843b88276b375b4838653a25343a274824382a3726372617287326532743276b1427142315320312074107210321063b8 box30328_31_gram44_run32_eq (box30328_31_gram44_run64_eq))

def box30328_31_gram44 : Tree 12 := .close 78 0x63426432427174614361634164a963b8865374a243a2748243826172a6326532a43276b142714231713063b843b88276b375b4838653a25343a274824382a3726372617287326532743276b1427142315320312074107210321063b882b6b3758653a253825343a2a37263726172635265324231403165b063708230713053203120321043b853b7b0738073875363726072b3703170723071207210
private theorem box30328_31_gram44_checked : box30328_31_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram44_run (by decide +kernel)

def box30328_31_gram42 : Tree 12 := .split 40 0x53b731b7b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7a372b3a03120321031b7b073b3a0b073a372a072b3a03270712031207210a372a072327071207210b0524251a0512150 0 7 (92051113150987) box30328_31_gram43 box30328_31_gram44
private theorem box30328_31_gram42_checked : box30328_31_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram42_run box30328_31_gram42_left_eq box30328_31_gram42_right_eq box30328_31_gram43_checked box30328_31_gram44_checked

def box30328_31_gram40 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (92051113150987) box30328_31_gram41 box30328_31_gram42
private theorem box30328_31_gram40_checked : box30328_31_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram40_run box30328_31_gram40_left_eq box30328_31_gram40_right_eq box30328_31_gram41_checked box30328_31_gram42_checked

private def box30328_31_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram39_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0517210))).map Grid.toRows)
private def box30328_31_gram45_run0 : Option (Grid 12) := box30328_31_gram45_run0Rows.map Grid.ofRows
private theorem box30328_31_gram45_run0_eq : (box30328_31_gram39_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0517210)) = box30328_31_gram45_run0 := by decide +kernel

private theorem box30328_31_gram45_run : box30328_31_gram39_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0517210) = box30328_31_gram45_run0 :=
  box30328_31_gram45_run0_eq

def box30328_31_gram45 : Tree 12 := .close 5 0x70a5a075a072a0517210
private theorem box30328_31_gram45_checked : box30328_31_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram39_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram45_run (by decide +kernel)

def box30328_31_gram39 : Tree 12 := .split 1 0x7230 5 7 (-199853574764677) box30328_31_gram40 box30328_31_gram45
private theorem box30328_31_gram39_checked : box30328_31_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram37_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram39_run box30328_31_gram39_left_eq box30328_31_gram39_right_eq box30328_31_gram40_checked box30328_31_gram45_checked

def box30328_31_gram37 : Tree 12 := .split 1 0x2150 0 7 (86448839603442) box30328_31_gram38 box30328_31_gram39
private theorem box30328_31_gram37_checked : box30328_31_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram31_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram37_run box30328_31_gram37_left_eq box30328_31_gram37_right_eq box30328_31_gram38_checked box30328_31_gram39_checked

def box30328_31_gram31 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (86448839603442) box30328_31_gram32 box30328_31_gram37
private theorem box30328_31_gram31_checked : box30328_31_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram31_run box30328_31_gram31_left_eq box30328_31_gram31_right_eq box30328_31_gram32_checked box30328_31_gram37_checked

private def box30328_31_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram30_right.bind (run row30328Orientation.signs 17 0x70a5a075a072721072b571a5a1b7b2a772107120721071a5a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram46_run0 : Option (Grid 12) := box30328_31_gram46_run0Rows.map Grid.ofRows
private theorem box30328_31_gram46_run0_eq : (box30328_31_gram30_right.bind (run row30328Orientation.signs 17 0x70a5a075a072721072b571a5a1b7b2a772107120721071a5a05172b5a1b5b2a5ba75)) = box30328_31_gram46_run0 := by decide +kernel

private theorem box30328_31_gram46_run : box30328_31_gram30_right.bind (run row30328Orientation.signs 17 0x70a5a075a072721072b571a5a1b7b2a772107120721071a5a05172b5a1b5b2a5ba75) = box30328_31_gram46_run0 :=
  box30328_31_gram46_run0_eq

def box30328_31_gram46 : Tree 12 := .close 17 0x70a5a075a072721072b571a5a1b7b2a772107120721071a5a05172b5a1b5b2a5ba75
private theorem box30328_31_gram46_checked : box30328_31_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram30_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram46_run (by decide +kernel)

def box30328_31_gram30 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram31 box30328_31_gram46
theorem box30328_31_gram30_checked : box30328_31_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram29_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram30_run box30328_31_gram30_left_eq box30328_31_gram30_right_eq box30328_31_gram31_checked box30328_31_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
