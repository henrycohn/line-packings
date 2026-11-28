module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram9_left.bind (run row30328Orientation.signs 5 0x3270a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_17_gram10_run0 : Option (Grid 12) := box30328_17_gram10_run0Rows.map Grid.ofRows
private theorem box30328_17_gram10_run0_eq : (box30328_17_gram9_left.bind (run row30328Orientation.signs 5 0x3270a1b5b2a572a5ba75)) = box30328_17_gram10_run0 := by decide +kernel

private theorem box30328_17_gram10_run : box30328_17_gram9_left.bind (run row30328Orientation.signs 5 0x3270a1b5b2a572a5ba75) = box30328_17_gram10_run0 :=
  box30328_17_gram10_run0_eq

private def box30328_17_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram10_run0 0 0 0 5 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram10_left : Option (Grid 12) := box30328_17_gram10_leftRows.map Grid.ofRows
private theorem box30328_17_gram10_left_eq : splitChild? row30328Orientation.signs box30328_17_gram10_run0 0 0 0 5 (91901038730146) false = box30328_17_gram10_left := by decide +kernel

private def box30328_17_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram10_run0 0 0 0 5 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram10_right : Option (Grid 12) := box30328_17_gram10_rightRows.map Grid.ofRows
private theorem box30328_17_gram10_right_eq : splitChild? row30328Orientation.signs box30328_17_gram10_run0 0 0 0 5 (91901038730146) true = box30328_17_gram10_right := by decide +kernel

private def box30328_17_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram10_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram11_run0 : Option (Grid 12) := box30328_17_gram11_run0Rows.map Grid.ofRows
private theorem box30328_17_gram11_run0_eq : (box30328_17_gram10_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram11_run0 := by decide +kernel

private theorem box30328_17_gram11_run : box30328_17_gram10_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram11_run0 :=
  box30328_17_gram11_run0_eq

private def box30328_17_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram11_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram11_left : Option (Grid 12) := box30328_17_gram11_leftRows.map Grid.ofRows
private theorem box30328_17_gram11_left_eq : splitChild? row30328Orientation.signs box30328_17_gram11_run0 0 0 0 7 (91901038730146) false = box30328_17_gram11_left := by decide +kernel

private def box30328_17_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram11_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram11_right : Option (Grid 12) := box30328_17_gram11_rightRows.map Grid.ofRows
private theorem box30328_17_gram11_right_eq : splitChild? row30328Orientation.signs box30328_17_gram11_run0 0 0 0 7 (91901038730146) true = box30328_17_gram11_right := by decide +kernel

private theorem box30328_17_gram12_run : box30328_17_gram11_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram11_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram11_left

private def box30328_17_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram11_left 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram12_left : Option (Grid 12) := box30328_17_gram12_leftRows.map Grid.ofRows
private theorem box30328_17_gram12_left_eq : splitChild? row30328Orientation.signs box30328_17_gram11_left 0 0 5 7 (-185622415560506) false = box30328_17_gram12_left := by decide +kernel

private def box30328_17_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram11_left 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram12_right : Option (Grid 12) := box30328_17_gram12_rightRows.map Grid.ofRows
private theorem box30328_17_gram12_right_eq : splitChild? row30328Orientation.signs box30328_17_gram11_left 0 0 5 7 (-185622415560506) true = box30328_17_gram12_right := by decide +kernel

private def box30328_17_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram12_left.bind (run row30328Orientation.signs 15 0x70a5a075a072a051721072b5b27121707120721071a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram13_run0 : Option (Grid 12) := box30328_17_gram13_run0Rows.map Grid.ofRows
private theorem box30328_17_gram13_run0_eq : (box30328_17_gram12_left.bind (run row30328Orientation.signs 15 0x70a5a075a072a051721072b5b27121707120721071a572b5a1b5b2a5ba75)) = box30328_17_gram13_run0 := by decide +kernel

private theorem box30328_17_gram13_run : box30328_17_gram12_left.bind (run row30328Orientation.signs 15 0x70a5a075a072a051721072b5b27121707120721071a572b5a1b5b2a5ba75) = box30328_17_gram13_run0 :=
  box30328_17_gram13_run0_eq

def box30328_17_gram13 : Tree 12 := .close 15 0x70a5a075a072a051721072b5b27121707120721071a572b5a1b5b2a5ba75
private theorem box30328_17_gram13_checked : box30328_17_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram13_run (by decide +kernel)

private def box30328_17_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram12_right.bind (run row30328Orientation.signs 8 0x507171507120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_17_gram14_run0 : Option (Grid 12) := box30328_17_gram14_run0Rows.map Grid.ofRows
private theorem box30328_17_gram14_run0_eq : (box30328_17_gram12_right.bind (run row30328Orientation.signs 8 0x507171507120721072b5b2a571a5ba75)) = box30328_17_gram14_run0 := by decide +kernel

private theorem box30328_17_gram14_run : box30328_17_gram12_right.bind (run row30328Orientation.signs 8 0x507171507120721072b5b2a571a5ba75) = box30328_17_gram14_run0 :=
  box30328_17_gram14_run0_eq

def box30328_17_gram14 : Tree 12 := .close 8 0x507171507120721072b5b2a571a5ba75
private theorem box30328_17_gram14_checked : box30328_17_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram14_run (by decide +kernel)

def box30328_17_gram12 : Tree 12 := .split 0 0x0 5 7 (-185622415560506) box30328_17_gram13 box30328_17_gram14
private theorem box30328_17_gram12_checked : box30328_17_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram12_run box30328_17_gram12_left_eq box30328_17_gram12_right_eq box30328_17_gram13_checked box30328_17_gram14_checked

private def box30328_17_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram11_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_17_gram15_run0 : Option (Grid 12) := box30328_17_gram15_run0Rows.map Grid.ofRows
private theorem box30328_17_gram15_run0_eq : (box30328_17_gram11_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_17_gram15_run0 := by decide +kernel

private theorem box30328_17_gram15_run : box30328_17_gram11_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_17_gram15_run0 :=
  box30328_17_gram15_run0_eq

private def box30328_17_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram15_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram15_left : Option (Grid 12) := box30328_17_gram15_leftRows.map Grid.ofRows
private theorem box30328_17_gram15_left_eq : splitChild? row30328Orientation.signs box30328_17_gram15_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram15_left := by decide +kernel

private def box30328_17_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram15_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram15_right : Option (Grid 12) := box30328_17_gram15_rightRows.map Grid.ofRows
private theorem box30328_17_gram15_right_eq : splitChild? row30328Orientation.signs box30328_17_gram15_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram15_right := by decide +kernel

private def box30328_17_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram15_left.bind (run row30328Orientation.signs 8 0x71a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram16_run0 : Option (Grid 12) := box30328_17_gram16_run0Rows.map Grid.ofRows
private theorem box30328_17_gram16_run0_eq : (box30328_17_gram15_left.bind (run row30328Orientation.signs 8 0x71a5b052a051712072b5a1b5b2a5ba75)) = box30328_17_gram16_run0 := by decide +kernel

private theorem box30328_17_gram16_run : box30328_17_gram15_left.bind (run row30328Orientation.signs 8 0x71a5b052a051712072b5a1b5b2a5ba75) = box30328_17_gram16_run0 :=
  box30328_17_gram16_run0_eq

private def box30328_17_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram16_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram16_left : Option (Grid 12) := box30328_17_gram16_leftRows.map Grid.ofRows
private theorem box30328_17_gram16_left_eq : splitChild? row30328Orientation.signs box30328_17_gram16_run0 0 0 0 7 (103422215487222) false = box30328_17_gram16_left := by decide +kernel

private def box30328_17_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram16_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram16_right : Option (Grid 12) := box30328_17_gram16_rightRows.map Grid.ofRows
private theorem box30328_17_gram16_right_eq : splitChild? row30328Orientation.signs box30328_17_gram16_run0 0 0 0 7 (103422215487222) true = box30328_17_gram16_right := by decide +kernel

private def box30328_17_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram16_left.bind (run row30328Orientation.signs 32 0x64316120312064a963b86073865343a24382a6326532a43242714231321063b88276748342838753a2538253a372637287b086b08650823071302130532031207210321043b853b7b073805365b0b37031705320321053b731b771a5b0736072b052b3a0a12071203120b2107210b073b3a2a372a072327071207210))).map Grid.toRows)
private def box30328_17_gram17_run0 : Option (Grid 12) := box30328_17_gram17_run0Rows.map Grid.ofRows
private theorem box30328_17_gram17_run0_eq : (box30328_17_gram16_left.bind (run row30328Orientation.signs 32 0x64316120312064a963b86073865343a24382a6326532a43242714231321063b88276748342838753a2538253a372637287b086b08650823071302130532031207210321043b853b7b073805365b0b37031705320321053b731b771a5b0736072b052b3a0a12071203120b2107210b073b3a2a372a072327071207210)) = box30328_17_gram17_run0 := by decide +kernel

private def box30328_17_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram17_run0.bind (run row30328Orientation.signs 30 0x64316120312064a963b86073865343a24382a6326532a43242714231321063b88276748342838753a2538253a372637287b086b08650823071302130))).map Grid.toRows)
private def box30328_17_gram17_run32 : Option (Grid 12) := box30328_17_gram17_run32Rows.map Grid.ofRows
private theorem box30328_17_gram17_run32_eq : (box30328_17_gram17_run0.bind (run row30328Orientation.signs 30 0x64316120312064a963b86073865343a24382a6326532a43242714231321063b88276748342838753a2538253a372637287b086b08650823071302130)) = box30328_17_gram17_run32 := by decide +kernel

private theorem box30328_17_gram17_run : box30328_17_gram16_left.bind (run row30328Orientation.signs 62 0x64316120312064a963b86073865343a24382a6326532a43242714231321063b88276748342838753a2538253a372637287b086b08650823071302130532031207210321043b853b7b073805365b0b37031705320321053b731b771a5b0736072b052b3a0a12071203120b2107210b073b3a2a372a072327071207210) = box30328_17_gram17_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x64316120312064a963b86073865343a24382a6326532a43242714231321063b88276748342838753a2538253a372637287b086b08650823071302130532031207210321043b853b7b073805365b0b37031705320321053b731b771a5b0736072b052b3a0a12071203120b2107210b073b3a2a372a072327071207210 box30328_17_gram17_run0_eq (box30328_17_gram17_run32_eq)

def box30328_17_gram17 : Tree 12 := .close 62 0x64316120312064a963b86073865343a24382a6326532a43242714231321063b88276748342838753a2538253a372637287b086b08650823071302130532031207210321043b853b7b073805365b0b37031705320321053b731b771a5b0736072b052b3a0a12071203120b2107210b073b3a2a372a072327071207210
private theorem box30328_17_gram17_checked : box30328_17_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram16_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram17_run (by decide +kernel)

private def box30328_17_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram16_right.bind (run row30328Orientation.signs 32 0x42a3428343a24382a372a4324271425174b0748054807260713021303120321080b68276876565837483607372638732403186b065b03150321063b843b853b782b631a5b07386538053a3726072635265b0b370637053203120b2107210321053b731b771a5b073b3a0a12071203120b073b3a2a3726372a072607232707230))).map Grid.toRows)
private def box30328_17_gram18_run0 : Option (Grid 12) := box30328_17_gram18_run0Rows.map Grid.ofRows
private theorem box30328_17_gram18_run0_eq : (box30328_17_gram16_right.bind (run row30328Orientation.signs 32 0x42a3428343a24382a372a4324271425174b0748054807260713021303120321080b68276876565837483607372638732403186b065b03150321063b843b853b782b631a5b07386538053a3726072635265b0b370637053203120b2107210321053b731b771a5b073b3a0a12071203120b073b3a2a3726372a072607232707230)) = box30328_17_gram18_run0 := by decide +kernel

private def box30328_17_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram18_run0.bind (run row30328Orientation.signs 32 0x42a3428343a24382a372a4324271425174b0748054807260713021303120321080b68276876565837483607372638732403186b065b03150321063b843b853b7))).map Grid.toRows)
private def box30328_17_gram18_run32 : Option (Grid 12) := box30328_17_gram18_run32Rows.map Grid.ofRows
private theorem box30328_17_gram18_run32_eq : (box30328_17_gram18_run0.bind (run row30328Orientation.signs 32 0x42a3428343a24382a372a4324271425174b0748054807260713021303120321080b68276876565837483607372638732403186b065b03150321063b843b853b7)) = box30328_17_gram18_run32 := by decide +kernel

private theorem box30328_17_gram18_run : box30328_17_gram16_right.bind (run row30328Orientation.signs 64 0x42a3428343a24382a372a4324271425174b0748054807260713021303120321080b68276876565837483607372638732403186b065b03150321063b843b853b782b631a5b07386538053a3726072635265b0b370637053203120b2107210321053b731b771a5b073b3a0a12071203120b073b3a2a3726372a072607232707230) = box30328_17_gram18_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x42a3428343a24382a372a4324271425174b0748054807260713021303120321080b68276876565837483607372638732403186b065b03150321063b843b853b782b631a5b07386538053a3726072635265b0b370637053203120b2107210321053b731b771a5b073b3a0a12071203120b073b3a2a3726372a072607232707230 box30328_17_gram18_run0_eq (box30328_17_gram18_run32_eq)

def box30328_17_gram18 : Tree 12 := .close 64 0x42a3428343a24382a372a4324271425174b0748054807260713021303120321080b68276876565837483607372638732403186b065b03150321063b843b853b782b631a5b07386538053a3726072635265b0b370637053203120b2107210321053b731b771a5b073b3a0a12071203120b073b3a2a3726372a072607232707230
private theorem box30328_17_gram18_checked : box30328_17_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram16_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram18_run (by decide +kernel)

def box30328_17_gram16 : Tree 12 := .split 8 0x71a5b052a051712072b5a1b5b2a5ba75 0 7 (103422215487222) box30328_17_gram17 box30328_17_gram18
private theorem box30328_17_gram16_checked : box30328_17_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram16_run box30328_17_gram16_left_eq box30328_17_gram16_right_eq box30328_17_gram17_checked box30328_17_gram18_checked

private def box30328_17_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_17_gram19_run0 : Option (Grid 12) := box30328_17_gram19_run0Rows.map Grid.ofRows
private theorem box30328_17_gram19_run0_eq : (box30328_17_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_17_gram19_run0 := by decide +kernel

private theorem box30328_17_gram19_run : box30328_17_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_17_gram19_run0 :=
  box30328_17_gram19_run0_eq

private def box30328_17_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram19_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram19_left : Option (Grid 12) := box30328_17_gram19_leftRows.map Grid.ofRows
private theorem box30328_17_gram19_left_eq : splitChild? row30328Orientation.signs box30328_17_gram19_run0 0 0 0 7 (103422215487222) false = box30328_17_gram19_left := by decide +kernel

private def box30328_17_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram19_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram19_right : Option (Grid 12) := box30328_17_gram19_rightRows.map Grid.ofRows
private theorem box30328_17_gram19_right_eq : splitChild? row30328Orientation.signs box30328_17_gram19_run0 0 0 0 7 (103422215487222) true = box30328_17_gram19_right := by decide +kernel

private def box30328_17_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram19_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210))).map Grid.toRows)
private def box30328_17_gram20_run0 : Option (Grid 12) := box30328_17_gram20_run0Rows.map Grid.ofRows
private theorem box30328_17_gram20_run0_eq : (box30328_17_gram19_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210)) = box30328_17_gram20_run0 := by decide +kernel

private theorem box30328_17_gram20_run : box30328_17_gram19_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210) = box30328_17_gram20_run0 :=
  box30328_17_gram20_run0_eq

def box30328_17_gram20 : Tree 12 := .close 9 0xb075b073b3a2a372b052b271327071207210
private theorem box30328_17_gram20_checked : box30328_17_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram19_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram20_run (by decide +kernel)

private def box30328_17_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram19_right.bind (run row30328Orientation.signs 10 0xb0a5b075a075b073b3a2a372a072327072307210))).map Grid.toRows)
private def box30328_17_gram21_run0 : Option (Grid 12) := box30328_17_gram21_run0Rows.map Grid.ofRows
private theorem box30328_17_gram21_run0_eq : (box30328_17_gram19_right.bind (run row30328Orientation.signs 10 0xb0a5b075a075b073b3a2a372a072327072307210)) = box30328_17_gram21_run0 := by decide +kernel

private theorem box30328_17_gram21_run : box30328_17_gram19_right.bind (run row30328Orientation.signs 10 0xb0a5b075a075b073b3a2a372a072327072307210) = box30328_17_gram21_run0 :=
  box30328_17_gram21_run0_eq

def box30328_17_gram21 : Tree 12 := .close 10 0xb0a5b075a075b073b3a2a372a072327072307210
private theorem box30328_17_gram21_checked : box30328_17_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram19_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram21_run (by decide +kernel)

def box30328_17_gram19 : Tree 12 := .split 3 0x71a5a1b5ba75 0 7 (103422215487222) box30328_17_gram20 box30328_17_gram21
private theorem box30328_17_gram19_checked : box30328_17_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram19_run box30328_17_gram19_left_eq box30328_17_gram19_right_eq box30328_17_gram20_checked box30328_17_gram21_checked

def box30328_17_gram15 : Tree 12 := .split 2 0x80737230 5 7 (-185622415560506) box30328_17_gram16 box30328_17_gram19
private theorem box30328_17_gram15_checked : box30328_17_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram15_run box30328_17_gram15_left_eq box30328_17_gram15_right_eq box30328_17_gram16_checked box30328_17_gram19_checked

def box30328_17_gram11 : Tree 12 := .split 1 0x2150 0 7 (91901038730146) box30328_17_gram12 box30328_17_gram15
private theorem box30328_17_gram11_checked : box30328_17_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram10_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram11_run box30328_17_gram11_left_eq box30328_17_gram11_right_eq box30328_17_gram12_checked box30328_17_gram15_checked

private def box30328_17_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram10_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_17_gram22_run0 : Option (Grid 12) := box30328_17_gram22_run0Rows.map Grid.ofRows
private theorem box30328_17_gram22_run0_eq : (box30328_17_gram10_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_17_gram22_run0 := by decide +kernel

private theorem box30328_17_gram22_run : box30328_17_gram10_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_17_gram22_run0 :=
  box30328_17_gram22_run0_eq

private def box30328_17_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram22_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram22_left : Option (Grid 12) := box30328_17_gram22_leftRows.map Grid.ofRows
private theorem box30328_17_gram22_left_eq : splitChild? row30328Orientation.signs box30328_17_gram22_run0 0 0 0 7 (91901038730146) false = box30328_17_gram22_left := by decide +kernel

private def box30328_17_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram22_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram22_right : Option (Grid 12) := box30328_17_gram22_rightRows.map Grid.ofRows
private theorem box30328_17_gram22_right_eq : splitChild? row30328Orientation.signs box30328_17_gram22_run0 0 0 0 7 (91901038730146) true = box30328_17_gram22_right := by decide +kernel

private theorem box30328_17_gram23_run : box30328_17_gram22_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram22_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram22_left

private def box30328_17_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram22_left 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram23_left : Option (Grid 12) := box30328_17_gram23_leftRows.map Grid.ofRows
private theorem box30328_17_gram23_left_eq : splitChild? row30328Orientation.signs box30328_17_gram22_left 0 0 5 7 (-185622415560506) false = box30328_17_gram23_left := by decide +kernel

private def box30328_17_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram22_left 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram23_right : Option (Grid 12) := box30328_17_gram23_rightRows.map Grid.ofRows
private theorem box30328_17_gram23_right_eq : splitChild? row30328Orientation.signs box30328_17_gram22_left 0 0 5 7 (-185622415560506) true = box30328_17_gram23_right := by decide +kernel

private def box30328_17_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram23_left.bind (run row30328Orientation.signs 32 0x86baa853a372637240315310321043b8b370317053b731b76072b071b3a0712072b5a372a072b052b271b0713270721072b571a5b073b3a2a372b271a0513270a120721071a5a0727120a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram24_run0 : Option (Grid 12) := box30328_17_gram24_run0Rows.map Grid.ofRows
private theorem box30328_17_gram24_run0_eq : (box30328_17_gram23_left.bind (run row30328Orientation.signs 32 0x86baa853a372637240315310321043b8b370317053b731b76072b071b3a0712072b5a372a072b052b271b0713270721072b571a5b073b3a2a372b271a0513270a120721071a5a0727120a8b572b5a1b5b2a5ba75)) = box30328_17_gram24_run0 := by decide +kernel

private def box30328_17_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram24_run0.bind (run row30328Orientation.signs 10 0x86baa853a372637240315310321043b8b3703170))).map Grid.toRows)
private def box30328_17_gram24_run32 : Option (Grid 12) := box30328_17_gram24_run32Rows.map Grid.ofRows
private theorem box30328_17_gram24_run32_eq : (box30328_17_gram24_run0.bind (run row30328Orientation.signs 10 0x86baa853a372637240315310321043b8b3703170)) = box30328_17_gram24_run32 := by decide +kernel

private theorem box30328_17_gram24_run : box30328_17_gram23_left.bind (run row30328Orientation.signs 42 0x86baa853a372637240315310321043b8b370317053b731b76072b071b3a0712072b5a372a072b052b271b0713270721072b571a5b073b3a2a372b271a0513270a120721071a5a0727120a8b572b5a1b5b2a5ba75) = box30328_17_gram24_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x86baa853a372637240315310321043b8b370317053b731b76072b071b3a0712072b5a372a072b052b271b0713270721072b571a5b073b3a2a372b271a0513270a120721071a5a0727120a8b572b5a1b5b2a5ba75 box30328_17_gram24_run0_eq (box30328_17_gram24_run32_eq)

private def box30328_17_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram24_run32 0 0 0 5 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram24_left : Option (Grid 12) := box30328_17_gram24_leftRows.map Grid.ofRows
private theorem box30328_17_gram24_left_eq : splitChild? row30328Orientation.signs box30328_17_gram24_run32 0 0 0 5 (103422215487222) false = box30328_17_gram24_left := by decide +kernel

private def box30328_17_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram24_run32 0 0 0 5 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram24_right : Option (Grid 12) := box30328_17_gram24_rightRows.map Grid.ofRows
private theorem box30328_17_gram24_right_eq : splitChild? row30328Orientation.signs box30328_17_gram24_run32 0 0 0 5 (103422215487222) true = box30328_17_gram24_right := by decide +kernel

private def box30328_17_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram24_left.bind (run row30328Orientation.signs 32 0xa432427143616431746064a963b843b8b4867483865343a263726172b3528732a6326532a432427164314231403171203120741072104210321063b882b68653a25361726352403165b0b250315021505320))).map Grid.toRows)
private def box30328_17_gram25_run0 : Option (Grid 12) := box30328_17_gram25_run0Rows.map Grid.ofRows
private theorem box30328_17_gram25_run0_eq : (box30328_17_gram24_left.bind (run row30328Orientation.signs 32 0xa432427143616431746064a963b843b8b4867483865343a263726172b3528732a6326532a432427164314231403171203120741072104210321063b882b68653a25361726352403165b0b250315021505320)) = box30328_17_gram25_run0 := by decide +kernel

private def box30328_17_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram25_run0.bind (run row30328Orientation.signs 9 0xa432427143616431746064a963b843b8b486))).map Grid.toRows)
private def box30328_17_gram25_run32 : Option (Grid 12) := box30328_17_gram25_run32Rows.map Grid.ofRows
private theorem box30328_17_gram25_run32_eq : (box30328_17_gram25_run0.bind (run row30328Orientation.signs 9 0xa432427143616431746064a963b843b8b486)) = box30328_17_gram25_run32 := by decide +kernel

private theorem box30328_17_gram25_run : box30328_17_gram24_left.bind (run row30328Orientation.signs 41 0xa432427143616431746064a963b843b8b4867483865343a263726172b3528732a6326532a432427164314231403171203120741072104210321063b882b68653a25361726352403165b0b250315021505320) = box30328_17_gram25_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa432427143616431746064a963b843b8b4867483865343a263726172b3528732a6326532a432427164314231403171203120741072104210321063b882b68653a25361726352403165b0b250315021505320 box30328_17_gram25_run0_eq (box30328_17_gram25_run32_eq)

def box30328_17_gram25 : Tree 12 := .close 41 0xa432427143616431746064a963b843b8b4867483865343a263726172b3528732a6326532a432427164314231403171203120741072104210321063b882b68653a25361726352403165b0b250315021505320
private theorem box30328_17_gram25_checked : box30328_17_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram25_run (by decide +kernel)

private def box30328_17_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram24_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a253824382a372637276324271643164a963b882767483865382538732a6326532a43263b882b68653a253a3726372423165b0b2505320712031207210421032106172b0522150))).map Grid.toRows)
private def box30328_17_gram26_run0 : Option (Grid 12) := box30328_17_gram26_run0Rows.map Grid.ofRows
private theorem box30328_17_gram26_run0_eq : (box30328_17_gram24_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a253824382a372637276324271643164a963b882767483865382538732a6326532a43263b882b68653a253a3726372423165b0b2505320712031207210421032106172b0522150)) = box30328_17_gram26_run0 := by decide +kernel

private def box30328_17_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram26_run0.bind (run row30328Orientation.signs 7 0x42a34263a25343a253824382a372))).map Grid.toRows)
private def box30328_17_gram26_run32 : Option (Grid 12) := box30328_17_gram26_run32Rows.map Grid.ofRows
private theorem box30328_17_gram26_run32_eq : (box30328_17_gram26_run0.bind (run row30328Orientation.signs 7 0x42a34263a25343a253824382a372)) = box30328_17_gram26_run32 := by decide +kernel

private theorem box30328_17_gram26_run : box30328_17_gram24_right.bind (run row30328Orientation.signs 39 0x42a34263a25343a253824382a372637276324271643164a963b882767483865382538732a6326532a43263b882b68653a253a3726372423165b0b2505320712031207210421032106172b0522150) = box30328_17_gram26_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x42a34263a25343a253824382a372637276324271643164a963b882767483865382538732a6326532a43263b882b68653a253a3726372423165b0b2505320712031207210421032106172b0522150 box30328_17_gram26_run0_eq (box30328_17_gram26_run32_eq)

def box30328_17_gram26 : Tree 12 := .close 39 0x42a34263a25343a253824382a372637276324271643164a963b882767483865382538732a6326532a43263b882b68653a253a3726372423165b0b2505320712031207210421032106172b0522150
private theorem box30328_17_gram26_checked : box30328_17_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram24_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram26_run (by decide +kernel)

def box30328_17_gram24 : Tree 12 := .split 42 0x86baa853a372637240315310321043b8b370317053b731b76072b071b3a0712072b5a372a072b052b271b0713270721072b571a5b073b3a2a372b271a0513270a120721071a5a0727120a8b572b5a1b5b2a5ba75 0 5 (103422215487222) box30328_17_gram25 box30328_17_gram26
private theorem box30328_17_gram24_checked : box30328_17_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram23_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram24_run box30328_17_gram24_left_eq box30328_17_gram24_right_eq box30328_17_gram25_checked box30328_17_gram26_checked

private def box30328_17_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram23_right.bind (run row30328Orientation.signs 13 0x70a5a075a072a051a1207210a0b7b0a772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_17_gram27_run0 : Option (Grid 12) := box30328_17_gram27_run0Rows.map Grid.ofRows
private theorem box30328_17_gram27_run0_eq : (box30328_17_gram23_right.bind (run row30328Orientation.signs 13 0x70a5a075a072a051a1207210a0b7b0a772b5a0b5b2a571a5ba75)) = box30328_17_gram27_run0 := by decide +kernel

private theorem box30328_17_gram27_run : box30328_17_gram23_right.bind (run row30328Orientation.signs 13 0x70a5a075a072a051a1207210a0b7b0a772b5a0b5b2a571a5ba75) = box30328_17_gram27_run0 :=
  box30328_17_gram27_run0_eq

def box30328_17_gram27 : Tree 12 := .close 13 0x70a5a075a072a051a1207210a0b7b0a772b5a0b5b2a571a5ba75
private theorem box30328_17_gram27_checked : box30328_17_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram23_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram27_run (by decide +kernel)

def box30328_17_gram23 : Tree 12 := .split 0 0x0 5 7 (-185622415560506) box30328_17_gram24 box30328_17_gram27
private theorem box30328_17_gram23_checked : box30328_17_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram22_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram23_run box30328_17_gram23_left_eq box30328_17_gram23_right_eq box30328_17_gram24_checked box30328_17_gram27_checked

private def box30328_17_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram22_right.bind (run row30328Orientation.signs 3 0x712080737230))).map Grid.toRows)
private def box30328_17_gram28_run0 : Option (Grid 12) := box30328_17_gram28_run0Rows.map Grid.ofRows
private theorem box30328_17_gram28_run0_eq : (box30328_17_gram22_right.bind (run row30328Orientation.signs 3 0x712080737230)) = box30328_17_gram28_run0 := by decide +kernel

private theorem box30328_17_gram28_run : box30328_17_gram22_right.bind (run row30328Orientation.signs 3 0x712080737230) = box30328_17_gram28_run0 :=
  box30328_17_gram28_run0_eq

private def box30328_17_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram28_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram28_left : Option (Grid 12) := box30328_17_gram28_leftRows.map Grid.ofRows
private theorem box30328_17_gram28_left_eq : splitChild? row30328Orientation.signs box30328_17_gram28_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram28_left := by decide +kernel

private def box30328_17_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram28_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram28_right : Option (Grid 12) := box30328_17_gram28_rightRows.map Grid.ofRows
private theorem box30328_17_gram28_right_eq : splitChild? row30328Orientation.signs box30328_17_gram28_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram28_right := by decide +kernel

private def box30328_17_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram28_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_17_gram29_run0 : Option (Grid 12) := box30328_17_gram29_run0Rows.map Grid.ofRows
private theorem box30328_17_gram29_run0_eq : (box30328_17_gram28_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75)) = box30328_17_gram29_run0 := by decide +kernel

private theorem box30328_17_gram29_run : box30328_17_gram28_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75) = box30328_17_gram29_run0 :=
  box30328_17_gram29_run0_eq

private def box30328_17_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram29_run0 0 0 0 5 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram29_left : Option (Grid 12) := box30328_17_gram29_leftRows.map Grid.ofRows
private theorem box30328_17_gram29_left_eq : splitChild? row30328Orientation.signs box30328_17_gram29_run0 0 0 0 5 (103422215487222) false = box30328_17_gram29_left := by decide +kernel

private def box30328_17_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram29_run0 0 0 0 5 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram29_right : Option (Grid 12) := box30328_17_gram29_rightRows.map Grid.ofRows
private theorem box30328_17_gram29_right_eq : splitChild? row30328Orientation.signs box30328_17_gram29_run0 0 0 0 5 (103422215487222) true = box30328_17_gram29_right := by decide +kernel

private def box30328_17_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram29_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_17_gram30_run0 : Option (Grid 12) := box30328_17_gram30_run0Rows.map Grid.ofRows
private theorem box30328_17_gram30_run0_eq : (box30328_17_gram29_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_17_gram30_run0 := by decide +kernel

private theorem box30328_17_gram30_run : box30328_17_gram29_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_17_gram30_run0 :=
  box30328_17_gram30_run0_eq

private def box30328_17_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram30_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram30_left : Option (Grid 12) := box30328_17_gram30_leftRows.map Grid.ofRows
private theorem box30328_17_gram30_left_eq : splitChild? row30328Orientation.signs box30328_17_gram30_run0 0 0 0 7 (103422215487222) false = box30328_17_gram30_left := by decide +kernel

private def box30328_17_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram30_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram30_right : Option (Grid 12) := box30328_17_gram30_rightRows.map Grid.ofRows
private theorem box30328_17_gram30_right_eq : splitChild? row30328Orientation.signs box30328_17_gram30_run0 0 0 0 7 (103422215487222) true = box30328_17_gram30_right := by decide +kernel

private def box30328_17_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram30_left.bind (run row30328Orientation.signs 32 0x643164a963b8865343a243826152a6326532a432423163b882b665838653a2538253a37263726320532031207210321043b8605265b0b3703150823053203120321053b731b7b073b3a071a5b073b3a2a372a172a0726072b271327071207210))).map Grid.toRows)
private def box30328_17_gram31_run0 : Option (Grid 12) := box30328_17_gram31_run0Rows.map Grid.ofRows
private theorem box30328_17_gram31_run0_eq : (box30328_17_gram30_left.bind (run row30328Orientation.signs 32 0x643164a963b8865343a243826152a6326532a432423163b882b665838653a2538253a37263726320532031207210321043b8605265b0b3703150823053203120321053b731b7b073b3a071a5b073b3a2a372a172a0726072b271327071207210)) = box30328_17_gram31_run0 := by decide +kernel

private def box30328_17_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram31_run0.bind (run row30328Orientation.signs 16 0x643164a963b8865343a243826152a6326532a432423163b882b665838653a253))).map Grid.toRows)
private def box30328_17_gram31_run32 : Option (Grid 12) := box30328_17_gram31_run32Rows.map Grid.ofRows
private theorem box30328_17_gram31_run32_eq : (box30328_17_gram31_run0.bind (run row30328Orientation.signs 16 0x643164a963b8865343a243826152a6326532a432423163b882b665838653a253)) = box30328_17_gram31_run32 := by decide +kernel

private theorem box30328_17_gram31_run : box30328_17_gram30_left.bind (run row30328Orientation.signs 48 0x643164a963b8865343a243826152a6326532a432423163b882b665838653a2538253a37263726320532031207210321043b8605265b0b3703150823053203120321053b731b7b073b3a071a5b073b3a2a372a172a0726072b271327071207210) = box30328_17_gram31_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x643164a963b8865343a243826152a6326532a432423163b882b665838653a2538253a37263726320532031207210321043b8605265b0b3703150823053203120321053b731b7b073b3a071a5b073b3a2a372a172a0726072b271327071207210 box30328_17_gram31_run0_eq (box30328_17_gram31_run32_eq)

def box30328_17_gram31 : Tree 12 := .close 48 0x643164a963b8865343a243826152a6326532a432423163b882b665838653a2538253a37263726320532031207210321043b8605265b0b3703150823053203120321053b731b7b073b3a071a5b073b3a2a372a172a0726072b271327071207210
private theorem box30328_17_gram31_checked : box30328_17_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram30_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram31_run (by decide +kernel)

private def box30328_17_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram30_right.bind (run row30328Orientation.signs 32 0x32858265658385636372763265325320321063b882b672b56583865382536372635265b0b2503150823053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_17_gram32_run0 : Option (Grid 12) := box30328_17_gram32_run0Rows.map Grid.ofRows
private theorem box30328_17_gram32_run0_eq : (box30328_17_gram30_right.bind (run row30328Orientation.signs 32 0x32858265658385636372763265325320321063b882b672b56583865382536372635265b0b2503150823053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a2a372a07232707230)) = box30328_17_gram32_run0 := by decide +kernel

private def box30328_17_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram32_run0.bind (run row30328Orientation.signs 13 0x32858265658385636372763265325320321063b882b672b56583))).map Grid.toRows)
private def box30328_17_gram32_run32 : Option (Grid 12) := box30328_17_gram32_run32Rows.map Grid.ofRows
private theorem box30328_17_gram32_run32_eq : (box30328_17_gram32_run0.bind (run row30328Orientation.signs 13 0x32858265658385636372763265325320321063b882b672b56583)) = box30328_17_gram32_run32 := by decide +kernel

private theorem box30328_17_gram32_run : box30328_17_gram30_right.bind (run row30328Orientation.signs 45 0x32858265658385636372763265325320321063b882b672b56583865382536372635265b0b2503150823053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a2a372a07232707230) = box30328_17_gram32_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x32858265658385636372763265325320321063b882b672b56583865382536372635265b0b2503150823053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a2a372a07232707230 box30328_17_gram32_run0_eq (box30328_17_gram32_run32_eq)

def box30328_17_gram32 : Tree 12 := .close 45 0x32858265658385636372763265325320321063b882b672b56583865382536372635265b0b2503150823053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a2a372a07232707230
private theorem box30328_17_gram32_checked : box30328_17_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram30_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram32_run (by decide +kernel)

def box30328_17_gram30 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (103422215487222) box30328_17_gram31 box30328_17_gram32
private theorem box30328_17_gram30_checked : box30328_17_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram29_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram30_run box30328_17_gram30_left_eq box30328_17_gram30_right_eq box30328_17_gram31_checked box30328_17_gram32_checked

private def box30328_17_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram29_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_17_gram33_run0 : Option (Grid 12) := box30328_17_gram33_run0Rows.map Grid.ofRows
private theorem box30328_17_gram33_run0_eq : (box30328_17_gram29_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_17_gram33_run0 := by decide +kernel

private theorem box30328_17_gram33_run : box30328_17_gram29_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_17_gram33_run0 :=
  box30328_17_gram33_run0_eq

private def box30328_17_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram33_run0 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram33_left : Option (Grid 12) := box30328_17_gram33_leftRows.map Grid.ofRows
private theorem box30328_17_gram33_left_eq : splitChild? row30328Orientation.signs box30328_17_gram33_run0 0 0 0 7 (103422215487222) false = box30328_17_gram33_left := by decide +kernel

private def box30328_17_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram33_run0 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram33_right : Option (Grid 12) := box30328_17_gram33_rightRows.map Grid.ofRows
private theorem box30328_17_gram33_right_eq : splitChild? row30328Orientation.signs box30328_17_gram33_run0 0 0 0 7 (103422215487222) true = box30328_17_gram33_right := by decide +kernel

private def box30328_17_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram33_left.bind (run row30328Orientation.signs 32 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a632763285326532a4324271643163b882b6658374838653a3726372617287b065b072a063b88673a2538053a3726372a072607280528732423172a06320421087b3a2538253a372a0726052403165b0b250823071305320321043b853b7607272a0b370317031b7b073a051b3a071a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_17_gram34_run0 : Option (Grid 12) := box30328_17_gram34_run0Rows.map Grid.ofRows
private theorem box30328_17_gram34_run0_eq : (box30328_17_gram33_left.bind (run row30328Orientation.signs 32 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a632763285326532a4324271643163b882b6658374838653a3726372617287b065b072a063b88673a2538053a3726372a072607280528732423172a06320421087b3a2538253a372a0726052403165b0b250823071305320321043b853b7607272a0b370317031b7b073a051b3a071a5b073b3a2a372a172a072b052b271327071207210)) = box30328_17_gram34_run0 := by decide +kernel

private def box30328_17_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram34_run0.bind (run row30328Orientation.signs 32 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a632763285326532a4324271643163b882b6658374838653a3726372617287b065b072a063b88673a2538053a3726372a072607280528732423172a06320421087b3a253))).map Grid.toRows)
private def box30328_17_gram34_run32 : Option (Grid 12) := box30328_17_gram34_run32Rows.map Grid.ofRows
private theorem box30328_17_gram34_run32_eq : (box30328_17_gram34_run0.bind (run row30328Orientation.signs 32 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a632763285326532a4324271643163b882b6658374838653a3726372617287b065b072a063b88673a2538053a3726372a072607280528732423172a06320421087b3a253)) = box30328_17_gram34_run32 := by decide +kernel

private def box30328_17_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram34_run32.bind (run row30328Orientation.signs 21 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a6327632))).map Grid.toRows)
private def box30328_17_gram34_run64 : Option (Grid 12) := box30328_17_gram34_run64Rows.map Grid.ofRows
private theorem box30328_17_gram34_run64_eq : (box30328_17_gram34_run32.bind (run row30328Orientation.signs 21 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a6327632)) = box30328_17_gram34_run64 := by decide +kernel

private theorem box30328_17_gram34_run : box30328_17_gram33_left.bind (run row30328Orientation.signs 85 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a632763285326532a4324271643163b882b6658374838653a3726372617287b065b072a063b88673a2538053a3726372a072607280528732423172a06320421087b3a2538253a372a0726052403165b0b250823071305320321043b853b7607272a0b370317031b7b073a051b3a071a5b073b3a2a372a172a072b052b271327071207210) = box30328_17_gram34_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a632763285326532a4324271643163b882b6658374838653a3726372617287b065b072a063b88673a2538053a3726372a072607280528732423172a06320421087b3a2538253a372a0726052403165b0b250823071305320321043b853b7607272a0b370317031b7b073a051b3a071a5b073b3a2a372a172a072b052b271327071207210 box30328_17_gram34_run0_eq (run_from_eq row30328Orientation.signs 32 21 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a632763285326532a4324271643163b882b6658374838653a3726372617287b065b072a063b88673a2538053a3726372a072607280528732423172a06320421087b3a253 box30328_17_gram34_run32_eq (box30328_17_gram34_run64_eq))

def box30328_17_gram34 : Tree 12 := .close 85 0xa43242717461436164317460612064a963b843b8b48674836073726386535382637260528732a632763285326532a4324271643163b882b6658374838653a3726372617287b065b072a063b88673a2538053a3726372a072607280528732423172a06320421087b3a2538253a372a0726052403165b0b250823071305320321043b853b7607272a0b370317031b7b073a051b3a071a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_17_gram34_checked : box30328_17_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram33_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram34_run (by decide +kernel)

private def box30328_17_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram33_right.bind (run row30328Orientation.signs 32 0x327672b576856385b265658385635382867263728732763285326520321063b8827660738653825363728732653231505320321063b882b631a58653a3726370865063205320321072b531a5a3726072605265b05310b210321053b731b772b571a5b0736072b052b3a0a1207120b210b0738073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_17_gram35_run0 : Option (Grid 12) := box30328_17_gram35_run0Rows.map Grid.ofRows
private theorem box30328_17_gram35_run0_eq : (box30328_17_gram33_right.bind (run row30328Orientation.signs 32 0x327672b576856385b265658385635382867263728732763285326520321063b8827660738653825363728732653231505320321063b882b631a58653a3726370865063205320321072b531a5a3726072605265b05310b210321053b731b772b571a5b0736072b052b3a0a1207120b210b0738073b3a2a372a072327072507230)) = box30328_17_gram35_run0 := by decide +kernel

private def box30328_17_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram35_run0.bind (run row30328Orientation.signs 32 0x327672b576856385b265658385635382867263728732763285326520321063b8827660738653825363728732653231505320321063b882b631a58653a3726370))).map Grid.toRows)
private def box30328_17_gram35_run32 : Option (Grid 12) := box30328_17_gram35_run32Rows.map Grid.ofRows
private theorem box30328_17_gram35_run32_eq : (box30328_17_gram35_run0.bind (run row30328Orientation.signs 32 0x327672b576856385b265658385635382867263728732763285326520321063b8827660738653825363728732653231505320321063b882b631a58653a3726370)) = box30328_17_gram35_run32 := by decide +kernel

private theorem box30328_17_gram35_run : box30328_17_gram33_right.bind (run row30328Orientation.signs 64 0x327672b576856385b265658385635382867263728732763285326520321063b8827660738653825363728732653231505320321063b882b631a58653a3726370865063205320321072b531a5a3726072605265b05310b210321053b731b772b571a5b0736072b052b3a0a1207120b210b0738073b3a2a372a072327072507230) = box30328_17_gram35_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x327672b576856385b265658385635382867263728732763285326520321063b8827660738653825363728732653231505320321063b882b631a58653a3726370865063205320321072b531a5a3726072605265b05310b210321053b731b772b571a5b0736072b052b3a0a1207120b210b0738073b3a2a372a072327072507230 box30328_17_gram35_run0_eq (box30328_17_gram35_run32_eq)

def box30328_17_gram35 : Tree 12 := .close 64 0x327672b576856385b265658385635382867263728732763285326520321063b8827660738653825363728732653231505320321063b882b631a58653a3726370865063205320321072b531a5a3726072605265b05310b210321053b731b772b571a5b0736072b052b3a0a1207120b210b0738073b3a2a372a072327072507230
private theorem box30328_17_gram35_checked : box30328_17_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram33_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram35_run (by decide +kernel)

def box30328_17_gram33 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (103422215487222) box30328_17_gram34 box30328_17_gram35
private theorem box30328_17_gram33_checked : box30328_17_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram29_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram33_run box30328_17_gram33_left_eq box30328_17_gram33_right_eq box30328_17_gram34_checked box30328_17_gram35_checked

def box30328_17_gram29 : Tree 12 := .split 5 0x71a5a1b5b2a572a5ba75 0 5 (103422215487222) box30328_17_gram30 box30328_17_gram33
private theorem box30328_17_gram29_checked : box30328_17_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram28_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram29_run box30328_17_gram29_left_eq box30328_17_gram29_right_eq box30328_17_gram30_checked box30328_17_gram33_checked

private def box30328_17_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram28_right.bind (run row30328Orientation.signs 4 0x71a5a8b5a1b5ba75))).map Grid.toRows)
private def box30328_17_gram36_run0 : Option (Grid 12) := box30328_17_gram36_run0Rows.map Grid.ofRows
private theorem box30328_17_gram36_run0_eq : (box30328_17_gram28_right.bind (run row30328Orientation.signs 4 0x71a5a8b5a1b5ba75)) = box30328_17_gram36_run0 := by decide +kernel

private theorem box30328_17_gram36_run : box30328_17_gram28_right.bind (run row30328Orientation.signs 4 0x71a5a8b5a1b5ba75) = box30328_17_gram36_run0 :=
  box30328_17_gram36_run0_eq

private def box30328_17_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram36_run0 0 0 0 5 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram36_left : Option (Grid 12) := box30328_17_gram36_leftRows.map Grid.ofRows
private theorem box30328_17_gram36_left_eq : splitChild? row30328Orientation.signs box30328_17_gram36_run0 0 0 0 5 (103422215487222) false = box30328_17_gram36_left := by decide +kernel

private def box30328_17_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram36_run0 0 0 0 5 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram36_right : Option (Grid 12) := box30328_17_gram36_rightRows.map Grid.ofRows
private theorem box30328_17_gram36_right_eq : splitChild? row30328Orientation.signs box30328_17_gram36_run0 0 0 0 5 (103422215487222) true = box30328_17_gram36_right := by decide +kernel

private def box30328_17_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram36_left.bind (run row30328Orientation.signs 32 0x705353705320321053b7b35231505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150))).map Grid.toRows)
private def box30328_17_gram37_run0 : Option (Grid 12) := box30328_17_gram37_run0Rows.map Grid.ofRows
private theorem box30328_17_gram37_run0_eq : (box30328_17_gram36_left.bind (run row30328Orientation.signs 32 0x705353705320321053b7b35231505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150)) = box30328_17_gram37_run0 := by decide +kernel

private def box30328_17_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram37_run0.bind (run row30328Orientation.signs 1 0x7053))).map Grid.toRows)
private def box30328_17_gram37_run32 : Option (Grid 12) := box30328_17_gram37_run32Rows.map Grid.ofRows
private theorem box30328_17_gram37_run32_eq : (box30328_17_gram37_run0.bind (run row30328Orientation.signs 1 0x7053)) = box30328_17_gram37_run32 := by decide +kernel

private theorem box30328_17_gram37_run : box30328_17_gram36_left.bind (run row30328Orientation.signs 33 0x705353705320321053b7b35231505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150) = box30328_17_gram37_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x705353705320321053b7b35231505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150 box30328_17_gram37_run0_eq (box30328_17_gram37_run32_eq)

def box30328_17_gram37 : Tree 12 := .close 33 0x705353705320321053b7b35231505320321053b731b7b3a0712072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150
private theorem box30328_17_gram37_checked : box30328_17_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram37_run (by decide +kernel)

private def box30328_17_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram36_right.bind (run row30328Orientation.signs 32 0x827672b5b265658387538653825363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073b3a2a372a172a072b052b271a0513270712072b5b271721071a5a172712072102150))).map Grid.toRows)
private def box30328_17_gram38_run0 : Option (Grid 12) := box30328_17_gram38_run0Rows.map Grid.ofRows
private theorem box30328_17_gram38_run0_eq : (box30328_17_gram36_right.bind (run row30328Orientation.signs 32 0x827672b5b265658387538653825363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073b3a2a372a172a072b052b271a0513270712072b5b271721071a5a172712072102150)) = box30328_17_gram38_run0 := by decide +kernel

private def box30328_17_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram38_run0.bind (run row30328Orientation.signs 26 0x827672b5b265658387538653825363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a071207210))).map Grid.toRows)
private def box30328_17_gram38_run32 : Option (Grid 12) := box30328_17_gram38_run32Rows.map Grid.ofRows
private theorem box30328_17_gram38_run32_eq : (box30328_17_gram38_run0.bind (run row30328Orientation.signs 26 0x827672b5b265658387538653825363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a071207210)) = box30328_17_gram38_run32 := by decide +kernel

private theorem box30328_17_gram38_run : box30328_17_gram36_right.bind (run row30328Orientation.signs 58 0x827672b5b265658387538653825363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073b3a2a372a172a072b052b271a0513270712072b5b271721071a5a172712072102150) = box30328_17_gram38_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x827672b5b265658387538653825363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073b3a2a372a172a072b052b271a0513270712072b5b271721071a5a172712072102150 box30328_17_gram38_run0_eq (box30328_17_gram38_run32_eq)

def box30328_17_gram38 : Tree 12 := .close 58 0x827672b5b265658387538653825363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073b3a2a372a172a072b052b271a0513270712072b5b271721071a5a172712072102150
private theorem box30328_17_gram38_checked : box30328_17_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram36_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram38_run (by decide +kernel)

def box30328_17_gram36 : Tree 12 := .split 4 0x71a5a8b5a1b5ba75 0 5 (103422215487222) box30328_17_gram37 box30328_17_gram38
private theorem box30328_17_gram36_checked : box30328_17_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram28_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram36_run box30328_17_gram36_left_eq box30328_17_gram36_right_eq box30328_17_gram37_checked box30328_17_gram38_checked

def box30328_17_gram28 : Tree 12 := .split 3 0x712080737230 5 7 (-185622415560506) box30328_17_gram29 box30328_17_gram36
private theorem box30328_17_gram28_checked : box30328_17_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram22_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram28_run box30328_17_gram28_left_eq box30328_17_gram28_right_eq box30328_17_gram29_checked box30328_17_gram36_checked

def box30328_17_gram22 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (91901038730146) box30328_17_gram23 box30328_17_gram28
private theorem box30328_17_gram22_checked : box30328_17_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram10_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram22_run box30328_17_gram22_left_eq box30328_17_gram22_right_eq box30328_17_gram23_checked box30328_17_gram28_checked

def box30328_17_gram10 : Tree 12 := .split 5 0x3270a1b5b2a572a5ba75 0 5 (91901038730146) box30328_17_gram11 box30328_17_gram22
theorem box30328_17_gram10_checked : box30328_17_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram9_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram10_run box30328_17_gram10_left_eq box30328_17_gram10_right_eq box30328_17_gram11_checked box30328_17_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
