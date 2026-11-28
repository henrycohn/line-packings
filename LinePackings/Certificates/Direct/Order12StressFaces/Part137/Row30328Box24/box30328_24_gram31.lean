module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_24_gram31_run : box30328_24_gram30_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram30_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram30_left

private def box30328_24_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram30_left 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram31_left : Option (Grid 12) := box30328_24_gram31_leftRows.map Grid.ofRows
private theorem box30328_24_gram31_left_eq : splitChild? row30328Orientation.signs box30328_24_gram30_left 0 0 5 7 (-187768606334403) false = box30328_24_gram31_left := by decide +kernel

private def box30328_24_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram30_left 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram31_right : Option (Grid 12) := box30328_24_gram31_rightRows.map Grid.ofRows
private theorem box30328_24_gram31_right_eq : splitChild? row30328Orientation.signs box30328_24_gram30_left 0 0 5 7 (-187768606334403) true = box30328_24_gram31_right := by decide +kernel

private def box30328_24_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram31_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram32_run0 : Option (Grid 12) := box30328_24_gram32_run0Rows.map Grid.ofRows
private theorem box30328_24_gram32_run0_eq : (box30328_24_gram31_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_24_gram32_run0 := by decide +kernel

private theorem box30328_24_gram32_run : box30328_24_gram31_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_24_gram32_run0 :=
  box30328_24_gram32_run0_eq

private def box30328_24_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram32_run0 0 0 0 5 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram32_left : Option (Grid 12) := box30328_24_gram32_leftRows.map Grid.ofRows
private theorem box30328_24_gram32_left_eq : splitChild? row30328Orientation.signs box30328_24_gram32_run0 0 0 0 5 (106133392324145) false = box30328_24_gram32_left := by decide +kernel

private def box30328_24_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram32_run0 0 0 0 5 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram32_right : Option (Grid 12) := box30328_24_gram32_rightRows.map Grid.ofRows
private theorem box30328_24_gram32_right_eq : splitChild? row30328Orientation.signs box30328_24_gram32_run0 0 0 0 5 (106133392324145) true = box30328_24_gram32_right := by decide +kernel

private def box30328_24_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram32_left.bind (run row30328Orientation.signs 32 0x53b731b7b3a0a372a072b0717120321031b7b3a072b571a5b073a372a172a072b052b271b3a0a370327031207210b3a772b571a5b0a5a072b052b271a051a3703270a12071207210a0724251a05121507210))).map Grid.toRows)
private def box30328_24_gram33_run0 : Option (Grid 12) := box30328_24_gram33_run0Rows.map Grid.ofRows
private theorem box30328_24_gram33_run0_eq : (box30328_24_gram32_left.bind (run row30328Orientation.signs 32 0x53b731b7b3a0a372a072b0717120321031b7b3a072b571a5b073a372a172a072b052b271b3a0a370327031207210b3a772b571a5b0a5a072b052b271a051a3703270a12071207210a0724251a05121507210)) = box30328_24_gram33_run0 := by decide +kernel

private def box30328_24_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram33_run0.bind (run row30328Orientation.signs 9 0x53b731b7b3a0a372a072b0717120321031b7))).map Grid.toRows)
private def box30328_24_gram33_run32 : Option (Grid 12) := box30328_24_gram33_run32Rows.map Grid.ofRows
private theorem box30328_24_gram33_run32_eq : (box30328_24_gram33_run0.bind (run row30328Orientation.signs 9 0x53b731b7b3a0a372a072b0717120321031b7)) = box30328_24_gram33_run32 := by decide +kernel

private theorem box30328_24_gram33_run : box30328_24_gram32_left.bind (run row30328Orientation.signs 41 0x53b731b7b3a0a372a072b0717120321031b7b3a072b571a5b073a372a172a072b052b271b3a0a370327031207210b3a772b571a5b0a5a072b052b271a051a3703270a12071207210a0724251a05121507210) = box30328_24_gram33_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x53b731b7b3a0a372a072b0717120321031b7b3a072b571a5b073a372a172a072b052b271b3a0a370327031207210b3a772b571a5b0a5a072b052b271a051a3703270a12071207210a0724251a05121507210 box30328_24_gram33_run0_eq (box30328_24_gram33_run32_eq)

private def box30328_24_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram33_run32 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram33_left : Option (Grid 12) := box30328_24_gram33_leftRows.map Grid.ofRows
private theorem box30328_24_gram33_left_eq : splitChild? row30328Orientation.signs box30328_24_gram33_run32 0 0 0 7 (83406183512805) false = box30328_24_gram33_left := by decide +kernel

private def box30328_24_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram33_run32 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram33_right : Option (Grid 12) := box30328_24_gram33_rightRows.map Grid.ofRows
private theorem box30328_24_gram33_right_eq : splitChild? row30328Orientation.signs box30328_24_gram33_run32 0 0 0 7 (83406183512805) true = box30328_24_gram33_right := by decide +kernel

private def box30328_24_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram33_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_24_gram34_run0 : Option (Grid 12) := box30328_24_gram34_run0Rows.map Grid.ofRows
private theorem box30328_24_gram34_run0_eq : (box30328_24_gram33_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_24_gram34_run0 := by decide +kernel

private theorem box30328_24_gram34_run : box30328_24_gram33_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_24_gram34_run0 :=
  box30328_24_gram34_run0_eq

def box30328_24_gram34 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_24_gram34_checked : box30328_24_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram33_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram34_run (by decide +kernel)

private def box30328_24_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram33_right.bind (run row30328Orientation.signs 32 0xa432436164a94263a632a432427164314231748064a963b874838653805343a2438280528732a6326532a4324271423163b843b882b674838653a2538253617287326532b41063b882b687a3a8538653a372321086baa853a253a3726372403165b0b2507130532031207210321043b8b0736072b3703170))).map Grid.toRows)
private def box30328_24_gram35_run0 : Option (Grid 12) := box30328_24_gram35_run0Rows.map Grid.ofRows
private theorem box30328_24_gram35_run0_eq : (box30328_24_gram33_right.bind (run row30328Orientation.signs 32 0xa432436164a94263a632a432427164314231748064a963b874838653805343a2438280528732a6326532a4324271423163b843b882b674838653a2538253617287326532b41063b882b687a3a8538653a372321086baa853a253a3726372403165b0b2507130532031207210321043b8b0736072b3703170)) = box30328_24_gram35_run0 := by decide +kernel

private def box30328_24_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram35_run0.bind (run row30328Orientation.signs 28 0xa432436164a94263a632a432427164314231748064a963b874838653805343a2438280528732a6326532a4324271423163b843b882b67483))).map Grid.toRows)
private def box30328_24_gram35_run32 : Option (Grid 12) := box30328_24_gram35_run32Rows.map Grid.ofRows
private theorem box30328_24_gram35_run32_eq : (box30328_24_gram35_run0.bind (run row30328Orientation.signs 28 0xa432436164a94263a632a432427164314231748064a963b874838653805343a2438280528732a6326532a4324271423163b843b882b67483)) = box30328_24_gram35_run32 := by decide +kernel

private theorem box30328_24_gram35_run : box30328_24_gram33_right.bind (run row30328Orientation.signs 60 0xa432436164a94263a632a432427164314231748064a963b874838653805343a2438280528732a6326532a4324271423163b843b882b674838653a2538253617287326532b41063b882b687a3a8538653a372321086baa853a253a3726372403165b0b2507130532031207210321043b8b0736072b3703170) = box30328_24_gram35_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa432436164a94263a632a432427164314231748064a963b874838653805343a2438280528732a6326532a4324271423163b843b882b674838653a2538253617287326532b41063b882b687a3a8538653a372321086baa853a253a3726372403165b0b2507130532031207210321043b8b0736072b3703170 box30328_24_gram35_run0_eq (box30328_24_gram35_run32_eq)

def box30328_24_gram35 : Tree 12 := .close 60 0xa432436164a94263a632a432427164314231748064a963b874838653805343a2438280528732a6326532a4324271423163b843b882b674838653a2538253617287326532b41063b882b687a3a8538653a372321086baa853a253a3726372403165b0b2507130532031207210321043b8b0736072b3703170
private theorem box30328_24_gram35_checked : box30328_24_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram33_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram35_run (by decide +kernel)

def box30328_24_gram33 : Tree 12 := .split 41 0x53b731b7b3a0a372a072b0717120321031b7b3a072b571a5b073a372a172a072b052b271b3a0a370327031207210b3a772b571a5b0a5a072b052b271a051a3703270a12071207210a0724251a05121507210 0 7 (83406183512805) box30328_24_gram34 box30328_24_gram35
private theorem box30328_24_gram33_checked : box30328_24_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram32_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram33_run box30328_24_gram33_left_eq box30328_24_gram33_right_eq box30328_24_gram34_checked box30328_24_gram35_checked

private def box30328_24_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram32_right.bind (run row30328Orientation.signs 32 0x43b8b3a0a372321053b731b7b3a0a372321031b7b3a0a372b07132a0b073a372a07274b1a051b3a0a37032707120721072b571a5a172a072b052b271a051712072b571a5b0a5b271a120712031207210a0724251a051327021507210))).map Grid.toRows)
private def box30328_24_gram36_run0 : Option (Grid 12) := box30328_24_gram36_run0Rows.map Grid.ofRows
private theorem box30328_24_gram36_run0_eq : (box30328_24_gram32_right.bind (run row30328Orientation.signs 32 0x43b8b3a0a372321053b731b7b3a0a372321031b7b3a0a372b07132a0b073a372a07274b1a051b3a0a37032707120721072b571a5a172a072b052b271a051712072b571a5b0a5b271a120712031207210a0724251a051327021507210)) = box30328_24_gram36_run0 := by decide +kernel

private def box30328_24_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram36_run0.bind (run row30328Orientation.signs 14 0x43b8b3a0a372321053b731b7b3a0a372321031b7b3a0a372b07132a0))).map Grid.toRows)
private def box30328_24_gram36_run32 : Option (Grid 12) := box30328_24_gram36_run32Rows.map Grid.ofRows
private theorem box30328_24_gram36_run32_eq : (box30328_24_gram36_run0.bind (run row30328Orientation.signs 14 0x43b8b3a0a372321053b731b7b3a0a372321031b7b3a0a372b07132a0)) = box30328_24_gram36_run32 := by decide +kernel

private theorem box30328_24_gram36_run : box30328_24_gram32_right.bind (run row30328Orientation.signs 46 0x43b8b3a0a372321053b731b7b3a0a372321031b7b3a0a372b07132a0b073a372a07274b1a051b3a0a37032707120721072b571a5a172a072b052b271a051712072b571a5b0a5b271a120712031207210a0724251a051327021507210) = box30328_24_gram36_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x43b8b3a0a372321053b731b7b3a0a372321031b7b3a0a372b07132a0b073a372a07274b1a051b3a0a37032707120721072b571a5a172a072b052b271a051712072b571a5b0a5b271a120712031207210a0724251a051327021507210 box30328_24_gram36_run0_eq (box30328_24_gram36_run32_eq)

private def box30328_24_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram36_run32 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram36_left : Option (Grid 12) := box30328_24_gram36_leftRows.map Grid.ofRows
private theorem box30328_24_gram36_left_eq : splitChild? row30328Orientation.signs box30328_24_gram36_run32 0 0 0 7 (83406183512805) false = box30328_24_gram36_left := by decide +kernel

private def box30328_24_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram36_run32 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram36_right : Option (Grid 12) := box30328_24_gram36_rightRows.map Grid.ofRows
private theorem box30328_24_gram36_right_eq : splitChild? row30328Orientation.signs box30328_24_gram36_run32 0 0 0 7 (83406183512805) true = box30328_24_gram36_right := by decide +kernel

private def box30328_24_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram36_left.bind (run row30328Orientation.signs 32 0x74a2a43242717461746064a97483a463a25353824382a37264314231403164a963b843b882768653825387326532a43242714231b410741063b843b882b68653a253a37263724031a6b065b0ba70b3705320b410321043b8a6726172a0726072b271b0714031b3a0ba70317071207210))).map Grid.toRows)
private def box30328_24_gram37_run0 : Option (Grid 12) := box30328_24_gram37_run0Rows.map Grid.ofRows
private theorem box30328_24_gram37_run0_eq : (box30328_24_gram36_left.bind (run row30328Orientation.signs 32 0x74a2a43242717461746064a97483a463a25353824382a37264314231403164a963b843b882768653825387326532a43242714231b410741063b843b882b68653a253a37263724031a6b065b0ba70b3705320b410321043b8a6726172a0726072b271b0714031b3a0ba70317071207210)) = box30328_24_gram37_run0 := by decide +kernel

private def box30328_24_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram37_run0.bind (run row30328Orientation.signs 24 0x74a2a43242717461746064a97483a463a25353824382a37264314231403164a963b843b882768653825387326532a432))).map Grid.toRows)
private def box30328_24_gram37_run32 : Option (Grid 12) := box30328_24_gram37_run32Rows.map Grid.ofRows
private theorem box30328_24_gram37_run32_eq : (box30328_24_gram37_run0.bind (run row30328Orientation.signs 24 0x74a2a43242717461746064a97483a463a25353824382a37264314231403164a963b843b882768653825387326532a432)) = box30328_24_gram37_run32 := by decide +kernel

private theorem box30328_24_gram37_run : box30328_24_gram36_left.bind (run row30328Orientation.signs 56 0x74a2a43242717461746064a97483a463a25353824382a37264314231403164a963b843b882768653825387326532a43242714231b410741063b843b882b68653a253a37263724031a6b065b0ba70b3705320b410321043b8a6726172a0726072b271b0714031b3a0ba70317071207210) = box30328_24_gram37_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x74a2a43242717461746064a97483a463a25353824382a37264314231403164a963b843b882768653825387326532a43242714231b410741063b843b882b68653a253a37263724031a6b065b0ba70b3705320b410321043b8a6726172a0726072b271b0714031b3a0ba70317071207210 box30328_24_gram37_run0_eq (box30328_24_gram37_run32_eq)

def box30328_24_gram37 : Tree 12 := .close 56 0x74a2a43242717461746064a97483a463a25353824382a37264314231403164a963b843b882768653825387326532a43242714231b410741063b843b882b68653a253a37263724031a6b065b0ba70b3705320b410321043b8a6726172a0726072b271b0714031b3a0ba70317071207210
private theorem box30328_24_gram37_checked : box30328_24_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram37_run (by decide +kernel)

private def box30328_24_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram36_right.bind (run row30328Orientation.signs 2 0x43b8b370))).map Grid.toRows)
private def box30328_24_gram38_run0 : Option (Grid 12) := box30328_24_gram38_run0Rows.map Grid.ofRows
private theorem box30328_24_gram38_run0_eq : (box30328_24_gram36_right.bind (run row30328Orientation.signs 2 0x43b8b370)) = box30328_24_gram38_run0 := by decide +kernel

private theorem box30328_24_gram38_run : box30328_24_gram36_right.bind (run row30328Orientation.signs 2 0x43b8b370) = box30328_24_gram38_run0 :=
  box30328_24_gram38_run0_eq

private def box30328_24_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram38_run0 0 0 5 7 (-198087219154788) false).map Grid.toRows)
private def box30328_24_gram38_left : Option (Grid 12) := box30328_24_gram38_leftRows.map Grid.ofRows
private theorem box30328_24_gram38_left_eq : splitChild? row30328Orientation.signs box30328_24_gram38_run0 0 0 5 7 (-198087219154788) false = box30328_24_gram38_left := by decide +kernel

private def box30328_24_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram38_run0 0 0 5 7 (-198087219154788) true).map Grid.toRows)
private def box30328_24_gram38_right : Option (Grid 12) := box30328_24_gram38_rightRows.map Grid.ofRows
private theorem box30328_24_gram38_right_eq : splitChild? row30328Orientation.signs box30328_24_gram38_run0 0 0 5 7 (-198087219154788) true = box30328_24_gram38_right := by decide +kernel

private def box30328_24_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram38_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a4824382a832a632a4324271643163b882767483a2538672a372873282b6865363b865b086baa853a253825365a2a37263724231a6b08230532042103210807387536172a0726072b071403131707120721053b772b571a5ba756572))).map Grid.toRows)
private def box30328_24_gram39_run0 : Option (Grid 12) := box30328_24_gram39_run0Rows.map Grid.ofRows
private theorem box30328_24_gram39_run0_eq : (box30328_24_gram38_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a4824382a832a632a4324271643163b882767483a2538672a372873282b6865363b865b086baa853a253825365a2a37263724231a6b08230532042103210807387536172a0726072b071403131707120721053b772b571a5ba756572)) = box30328_24_gram39_run0 := by decide +kernel

private def box30328_24_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram39_run0.bind (run row30328Orientation.signs 18 0x42a34263436164a9a4824382a832a632a4324271643163b882767483a2538672a3728732))).map Grid.toRows)
private def box30328_24_gram39_run32 : Option (Grid 12) := box30328_24_gram39_run32Rows.map Grid.ofRows
private theorem box30328_24_gram39_run32_eq : (box30328_24_gram39_run0.bind (run row30328Orientation.signs 18 0x42a34263436164a9a4824382a832a632a4324271643163b882767483a2538672a3728732)) = box30328_24_gram39_run32 := by decide +kernel

private theorem box30328_24_gram39_run : box30328_24_gram38_left.bind (run row30328Orientation.signs 50 0x42a34263436164a9a4824382a832a632a4324271643163b882767483a2538672a372873282b6865363b865b086baa853a253825365a2a37263724231a6b08230532042103210807387536172a0726072b071403131707120721053b772b571a5ba756572) = box30328_24_gram39_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x42a34263436164a9a4824382a832a632a4324271643163b882767483a2538672a372873282b6865363b865b086baa853a253825365a2a37263724231a6b08230532042103210807387536172a0726072b071403131707120721053b772b571a5ba756572 box30328_24_gram39_run0_eq (box30328_24_gram39_run32_eq)

def box30328_24_gram39 : Tree 12 := .close 50 0x42a34263436164a9a4824382a832a632a4324271643163b882767483a2538672a372873282b6865363b865b086baa853a253825365a2a37263724231a6b08230532042103210807387536172a0726072b071403131707120721053b772b571a5ba756572
private theorem box30328_24_gram39_checked : box30328_24_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram39_run (by decide +kernel)

private def box30328_24_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram38_right.bind (run row30328Orientation.signs 32 0xa643a43264324361643164a963b843b8865343a2a3726372a4324271a6b065b05320b41074103210a2b5b275a672a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75))).map Grid.toRows)
private def box30328_24_gram40_run0 : Option (Grid 12) := box30328_24_gram40_run0Rows.map Grid.ofRows
private theorem box30328_24_gram40_run0_eq : (box30328_24_gram38_right.bind (run row30328Orientation.signs 32 0xa643a43264324361643164a963b843b8865343a2a3726372a4324271a6b065b05320b41074103210a2b5b275a672a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75)) = box30328_24_gram40_run0 := by decide +kernel

private def box30328_24_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram40_run0.bind (run row30328Orientation.signs 7 0xa643a43264324361643164a963b8))).map Grid.toRows)
private def box30328_24_gram40_run32 : Option (Grid 12) := box30328_24_gram40_run32Rows.map Grid.ofRows
private theorem box30328_24_gram40_run32_eq : (box30328_24_gram40_run0.bind (run row30328Orientation.signs 7 0xa643a43264324361643164a963b8)) = box30328_24_gram40_run32 := by decide +kernel

private theorem box30328_24_gram40_run : box30328_24_gram38_right.bind (run row30328Orientation.signs 39 0xa643a43264324361643164a963b843b8865343a2a3726372a4324271a6b065b05320b41074103210a2b5b275a672a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75) = box30328_24_gram40_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa643a43264324361643164a963b843b8865343a2a3726372a4324271a6b065b05320b41074103210a2b5b275a672a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75 box30328_24_gram40_run0_eq (box30328_24_gram40_run32_eq)

def box30328_24_gram40 : Tree 12 := .close 39 0xa643a43264324361643164a963b843b8865343a2a3726372a4324271a6b065b05320b41074103210a2b5b275a672a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75
private theorem box30328_24_gram40_checked : box30328_24_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram40_run (by decide +kernel)

def box30328_24_gram38 : Tree 12 := .split 2 0x43b8b370 5 7 (-198087219154788) box30328_24_gram39 box30328_24_gram40
private theorem box30328_24_gram38_checked : box30328_24_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram36_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram38_run box30328_24_gram38_left_eq box30328_24_gram38_right_eq box30328_24_gram39_checked box30328_24_gram40_checked

def box30328_24_gram36 : Tree 12 := .split 46 0x43b8b3a0a372321053b731b7b3a0a372321031b7b3a0a372b07132a0b073a372a07274b1a051b3a0a37032707120721072b571a5a172a072b052b271a051712072b571a5b0a5b271a120712031207210a0724251a051327021507210 0 7 (83406183512805) box30328_24_gram37 box30328_24_gram38
private theorem box30328_24_gram36_checked : box30328_24_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram32_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram36_run box30328_24_gram36_left_eq box30328_24_gram36_right_eq box30328_24_gram37_checked box30328_24_gram38_checked

def box30328_24_gram32 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (106133392324145) box30328_24_gram33 box30328_24_gram36
private theorem box30328_24_gram32_checked : box30328_24_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram31_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram32_run box30328_24_gram32_left_eq box30328_24_gram32_right_eq box30328_24_gram33_checked box30328_24_gram36_checked

private def box30328_24_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram31_right.bind (run row30328Orientation.signs 21 0x70a5a075a0725071712072b571a5b271a051a120721071a5a172a072a0517120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_24_gram41_run0 : Option (Grid 12) := box30328_24_gram41_run0Rows.map Grid.ofRows
private theorem box30328_24_gram41_run0_eq : (box30328_24_gram31_right.bind (run row30328Orientation.signs 21 0x70a5a075a0725071712072b571a5b271a051a120721071a5a172a072a0517120721072b5b2a571a5ba75)) = box30328_24_gram41_run0 := by decide +kernel

private theorem box30328_24_gram41_run : box30328_24_gram31_right.bind (run row30328Orientation.signs 21 0x70a5a075a0725071712072b571a5b271a051a120721071a5a172a072a0517120721072b5b2a571a5ba75) = box30328_24_gram41_run0 :=
  box30328_24_gram41_run0_eq

def box30328_24_gram41 : Tree 12 := .close 21 0x70a5a075a0725071712072b571a5b271a051a120721071a5a172a072a0517120721072b5b2a571a5ba75
private theorem box30328_24_gram41_checked : box30328_24_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram41_run (by decide +kernel)

def box30328_24_gram31 : Tree 12 := .split 0 0x0 5 7 (-187768606334403) box30328_24_gram32 box30328_24_gram41
theorem box30328_24_gram31_checked : box30328_24_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram31_run box30328_24_gram31_left_eq box30328_24_gram31_right_eq box30328_24_gram32_checked box30328_24_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
