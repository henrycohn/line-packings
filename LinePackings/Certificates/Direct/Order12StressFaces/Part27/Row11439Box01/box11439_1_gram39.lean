module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.Bounds

/-! # Gram checks for row 11439 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram1_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_1_gram39_run0 : Option (Grid 12) := box11439_1_gram39_run0Rows.map Grid.ofRows
private theorem box11439_1_gram39_run0_eq : (box11439_1_gram1_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_1_gram39_run0 := by decide +kernel

private theorem box11439_1_gram39_run : box11439_1_gram1_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_1_gram39_run0 :=
  box11439_1_gram39_run0_eq

private def box11439_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram39_run0 0 0 3 5 (-104140002608186) false).map Grid.toRows)
private def box11439_1_gram39_left : Option (Grid 12) := box11439_1_gram39_leftRows.map Grid.ofRows
private theorem box11439_1_gram39_left_eq : splitChild? row11439Orientation.signs box11439_1_gram39_run0 0 0 3 5 (-104140002608186) false = box11439_1_gram39_left := by decide +kernel

private def box11439_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram39_run0 0 0 3 5 (-104140002608186) true).map Grid.toRows)
private def box11439_1_gram39_right : Option (Grid 12) := box11439_1_gram39_rightRows.map Grid.ofRows
private theorem box11439_1_gram39_right_eq : splitChild? row11439Orientation.signs box11439_1_gram39_run0 0 0 3 5 (-104140002608186) true = box11439_1_gram39_right := by decide +kernel

private def box11439_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram39_left.bind (run row11439Orientation.signs 12 0x324121303241213032412130324121303241403143a54253))).map Grid.toRows)
private def box11439_1_gram40_run0 : Option (Grid 12) := box11439_1_gram40_run0Rows.map Grid.ofRows
private theorem box11439_1_gram40_run0_eq : (box11439_1_gram39_left.bind (run row11439Orientation.signs 12 0x324121303241213032412130324121303241403143a54253)) = box11439_1_gram40_run0 := by decide +kernel

private theorem box11439_1_gram40_run : box11439_1_gram39_left.bind (run row11439Orientation.signs 12 0x324121303241213032412130324121303241403143a54253) = box11439_1_gram40_run0 :=
  box11439_1_gram40_run0_eq

private def box11439_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram40_run0 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box11439_1_gram40_left : Option (Grid 12) := box11439_1_gram40_leftRows.map Grid.ofRows
private theorem box11439_1_gram40_left_eq : splitChild? row11439Orientation.signs box11439_1_gram40_run0 0 0 3 10 (-62142239410325) false = box11439_1_gram40_left := by decide +kernel

private def box11439_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram40_run0 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box11439_1_gram40_right : Option (Grid 12) := box11439_1_gram40_rightRows.map Grid.ofRows
private theorem box11439_1_gram40_right_eq : splitChild? row11439Orientation.signs box11439_1_gram40_run0 0 0 3 10 (-62142239410325) true = box11439_1_gram40_right := by decide +kernel

private def box11439_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram40_left.bind (run row11439Orientation.signs 12 0x32412130a243324121303241213032412130a18332412130))).map Grid.toRows)
private def box11439_1_gram41_run0 : Option (Grid 12) := box11439_1_gram41_run0Rows.map Grid.ofRows
private theorem box11439_1_gram41_run0_eq : (box11439_1_gram40_left.bind (run row11439Orientation.signs 12 0x32412130a243324121303241213032412130a18332412130)) = box11439_1_gram41_run0 := by decide +kernel

private theorem box11439_1_gram41_run : box11439_1_gram40_left.bind (run row11439Orientation.signs 12 0x32412130a243324121303241213032412130a18332412130) = box11439_1_gram41_run0 :=
  box11439_1_gram41_run0_eq

private def box11439_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram41_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11439_1_gram41_left : Option (Grid 12) := box11439_1_gram41_leftRows.map Grid.ofRows
private theorem box11439_1_gram41_left_eq : splitChild? row11439Orientation.signs box11439_1_gram41_run0 0 0 0 5 (62142239410324) false = box11439_1_gram41_left := by decide +kernel

private def box11439_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram41_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11439_1_gram41_right : Option (Grid 12) := box11439_1_gram41_rightRows.map Grid.ofRows
private theorem box11439_1_gram41_right_eq : splitChild? row11439Orientation.signs box11439_1_gram41_run0 0 0 0 5 (62142239410324) true = box11439_1_gram41_right := by decide +kernel

private def box11439_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram41_left.bind (run row11439Orientation.signs 32 0xa753a372a732a231a721a3212130321021a3a1838143a13243a1a23184a02130321021a3a1838172a152a231a03140314021213043205120321042a3a1838172a152a2314031213043205120321082a542a3a183a243a1728172a152a2712130321082a587a385a3a753a152a05221508230213051205310))).map Grid.toRows)
private def box11439_1_gram42_run0 : Option (Grid 12) := box11439_1_gram42_run0Rows.map Grid.ofRows
private theorem box11439_1_gram42_run0_eq : (box11439_1_gram41_left.bind (run row11439Orientation.signs 32 0xa753a372a732a231a721a3212130321021a3a1838143a13243a1a23184a02130321021a3a1838172a152a231a03140314021213043205120321042a3a1838172a152a2314031213043205120321082a542a3a183a243a1728172a152a2712130321082a587a385a3a753a152a05221508230213051205310)) = box11439_1_gram42_run0 := by decide +kernel

private def box11439_1_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram42_run0.bind (run row11439Orientation.signs 28 0xa753a372a732a231a721a3212130321021a3a1838143a13243a1a23184a02130321021a3a1838172a152a231a03140314021213043205120))).map Grid.toRows)
private def box11439_1_gram42_run32 : Option (Grid 12) := box11439_1_gram42_run32Rows.map Grid.ofRows
private theorem box11439_1_gram42_run32_eq : (box11439_1_gram42_run0.bind (run row11439Orientation.signs 28 0xa753a372a732a231a721a3212130321021a3a1838143a13243a1a23184a02130321021a3a1838172a152a231a03140314021213043205120)) = box11439_1_gram42_run32 := by decide +kernel

private theorem box11439_1_gram42_run : box11439_1_gram41_left.bind (run row11439Orientation.signs 60 0xa753a372a732a231a721a3212130321021a3a1838143a13243a1a23184a02130321021a3a1838172a152a231a03140314021213043205120321042a3a1838172a152a2314031213043205120321082a542a3a183a243a1728172a152a2712130321082a587a385a3a753a152a05221508230213051205310) = box11439_1_gram42_run32 :=
  run_from_eq row11439Orientation.signs 32 28 0xa753a372a732a231a721a3212130321021a3a1838143a13243a1a23184a02130321021a3a1838172a152a231a03140314021213043205120321042a3a1838172a152a2314031213043205120321082a542a3a183a243a1728172a152a2712130321082a587a385a3a753a152a05221508230213051205310 box11439_1_gram42_run0_eq (box11439_1_gram42_run32_eq)

def box11439_1_gram42 : Tree 12 := .close 60 0xa753a372a732a231a721a3212130321021a3a1838143a13243a1a23184a02130321021a3a1838172a152a231a03140314021213043205120321042a3a1838172a152a2314031213043205120321082a542a3a183a243a1728172a152a2712130321082a587a385a3a753a152a05221508230213051205310
private theorem box11439_1_gram42_checked : box11439_1_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram42_run (by decide +kernel)

private def box11439_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram41_right.bind (run row11439Orientation.signs 8 0x50a880a585a3a043a052405285305310))).map Grid.toRows)
private def box11439_1_gram43_run0 : Option (Grid 12) := box11439_1_gram43_run0Rows.map Grid.ofRows
private theorem box11439_1_gram43_run0_eq : (box11439_1_gram41_right.bind (run row11439Orientation.signs 8 0x50a880a585a3a043a052405285305310)) = box11439_1_gram43_run0 := by decide +kernel

private theorem box11439_1_gram43_run : box11439_1_gram41_right.bind (run row11439Orientation.signs 8 0x50a880a585a3a043a052405285305310) = box11439_1_gram43_run0 :=
  box11439_1_gram43_run0_eq

def box11439_1_gram43 : Tree 12 := .close 8 0x50a880a585a3a043a052405285305310
private theorem box11439_1_gram43_checked : box11439_1_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram43_run (by decide +kernel)

def box11439_1_gram41 : Tree 12 := .split 12 0x32412130a243324121303241213032412130a18332412130 0 5 (62142239410324) box11439_1_gram42 box11439_1_gram43
private theorem box11439_1_gram41_checked : box11439_1_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram41_run box11439_1_gram41_left_eq box11439_1_gram41_right_eq box11439_1_gram42_checked box11439_1_gram43_checked

private def box11439_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram40_right.bind (run row11439Orientation.signs 32 0x43204210321032a721a742a3a183a753a4538172a152513232414021a3402140213082a553a485a342a38753a453a243a04332414031213043a553a442a3a24332412130))).map Grid.toRows)
private def box11439_1_gram44_run0 : Option (Grid 12) := box11439_1_gram44_run0Rows.map Grid.ofRows
private theorem box11439_1_gram44_run0_eq : (box11439_1_gram40_right.bind (run row11439Orientation.signs 32 0x43204210321032a721a742a3a183a753a4538172a152513232414021a3402140213082a553a485a342a38753a453a243a04332414031213043a553a442a3a24332412130)) = box11439_1_gram44_run0 := by decide +kernel

private def box11439_1_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram44_run0.bind (run row11439Orientation.signs 2 0x43204210))).map Grid.toRows)
private def box11439_1_gram44_run32 : Option (Grid 12) := box11439_1_gram44_run32Rows.map Grid.ofRows
private theorem box11439_1_gram44_run32_eq : (box11439_1_gram44_run0.bind (run row11439Orientation.signs 2 0x43204210)) = box11439_1_gram44_run32 := by decide +kernel

private theorem box11439_1_gram44_run : box11439_1_gram40_right.bind (run row11439Orientation.signs 34 0x43204210321032a721a742a3a183a753a4538172a152513232414021a3402140213082a553a485a342a38753a453a243a04332414031213043a553a442a3a24332412130) = box11439_1_gram44_run32 :=
  run_from_eq row11439Orientation.signs 32 2 0x43204210321032a721a742a3a183a753a4538172a152513232414021a3402140213082a553a485a342a38753a453a243a04332414031213043a553a442a3a24332412130 box11439_1_gram44_run0_eq (box11439_1_gram44_run32_eq)

def box11439_1_gram44 : Tree 12 := .close 34 0x43204210321032a721a742a3a183a753a4538172a152513232414021a3402140213082a553a485a342a38753a453a243a04332414031213043a553a442a3a24332412130
private theorem box11439_1_gram44_checked : box11439_1_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram44_run (by decide +kernel)

def box11439_1_gram40 : Tree 12 := .split 12 0x324121303241213032412130324121303241403143a54253 3 10 (-62142239410325) box11439_1_gram41 box11439_1_gram44
private theorem box11439_1_gram40_checked : box11439_1_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram40_run box11439_1_gram40_left_eq box11439_1_gram40_right_eq box11439_1_gram41_checked box11439_1_gram44_checked

private theorem box11439_1_gram45_run : box11439_1_gram39_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram39_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram39_right

private def box11439_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram39_right 0 0 3 10 (-62142239410325) false).map Grid.toRows)
private def box11439_1_gram45_left : Option (Grid 12) := box11439_1_gram45_leftRows.map Grid.ofRows
private theorem box11439_1_gram45_left_eq : splitChild? row11439Orientation.signs box11439_1_gram39_right 0 0 3 10 (-62142239410325) false = box11439_1_gram45_left := by decide +kernel

private def box11439_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram39_right 0 0 3 10 (-62142239410325) true).map Grid.toRows)
private def box11439_1_gram45_right : Option (Grid 12) := box11439_1_gram45_rightRows.map Grid.ofRows
private theorem box11439_1_gram45_right_eq : splitChild? row11439Orientation.signs box11439_1_gram39_right 0 0 3 10 (-62142239410325) true = box11439_1_gram45_right := by decide +kernel

private theorem box11439_1_gram46_run : box11439_1_gram45_left.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram45_left :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram45_left

private def box11439_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram45_left 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11439_1_gram46_left : Option (Grid 12) := box11439_1_gram46_leftRows.map Grid.ofRows
private theorem box11439_1_gram46_left_eq : splitChild? row11439Orientation.signs box11439_1_gram45_left 0 0 0 5 (62142239410324) false = box11439_1_gram46_left := by decide +kernel

private def box11439_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram45_left 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11439_1_gram46_right : Option (Grid 12) := box11439_1_gram46_rightRows.map Grid.ofRows
private theorem box11439_1_gram46_right_eq : splitChild? row11439Orientation.signs box11439_1_gram45_left 0 0 0 5 (62142239410324) true = box11439_1_gram46_right := by decide +kernel

private def box11439_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram46_left.bind (run row11439Orientation.signs 7 0x32a5a273a7535320321021505130))).map Grid.toRows)
private def box11439_1_gram47_run0 : Option (Grid 12) := box11439_1_gram47_run0Rows.map Grid.ofRows
private theorem box11439_1_gram47_run0_eq : (box11439_1_gram46_left.bind (run row11439Orientation.signs 7 0x32a5a273a7535320321021505130)) = box11439_1_gram47_run0 := by decide +kernel

private theorem box11439_1_gram47_run : box11439_1_gram46_left.bind (run row11439Orientation.signs 7 0x32a5a273a7535320321021505130) = box11439_1_gram47_run0 :=
  box11439_1_gram47_run0_eq

def box11439_1_gram47 : Tree 12 := .close 7 0x32a5a273a7535320321021505130
private theorem box11439_1_gram47_checked : box11439_1_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram47_run (by decide +kernel)

private theorem box11439_1_gram48_run : box11439_1_gram46_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram46_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram46_right

private def box11439_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram46_right 0 0 3 5 (-59410368418913) false).map Grid.toRows)
private def box11439_1_gram48_left : Option (Grid 12) := box11439_1_gram48_leftRows.map Grid.ofRows
private theorem box11439_1_gram48_left_eq : splitChild? row11439Orientation.signs box11439_1_gram46_right 0 0 3 5 (-59410368418913) false = box11439_1_gram48_left := by decide +kernel

private def box11439_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram46_right 0 0 3 5 (-59410368418913) true).map Grid.toRows)
private def box11439_1_gram48_right : Option (Grid 12) := box11439_1_gram48_rightRows.map Grid.ofRows
private theorem box11439_1_gram48_right_eq : splitChild? row11439Orientation.signs box11439_1_gram46_right 0 0 3 5 (-59410368418913) true = box11439_1_gram48_right := by decide +kernel

private def box11439_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram48_left.bind (run row11439Orientation.signs 6 0x403143a5a27587a3a7534253))).map Grid.toRows)
private def box11439_1_gram49_run0 : Option (Grid 12) := box11439_1_gram49_run0Rows.map Grid.ofRows
private theorem box11439_1_gram49_run0_eq : (box11439_1_gram48_left.bind (run row11439Orientation.signs 6 0x403143a5a27587a3a7534253)) = box11439_1_gram49_run0 := by decide +kernel

private theorem box11439_1_gram49_run : box11439_1_gram48_left.bind (run row11439Orientation.signs 6 0x403143a5a27587a3a7534253) = box11439_1_gram49_run0 :=
  box11439_1_gram49_run0_eq

private def box11439_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram49_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box11439_1_gram49_left : Option (Grid 12) := box11439_1_gram49_leftRows.map Grid.ofRows
private theorem box11439_1_gram49_left_eq : splitChild? row11439Orientation.signs box11439_1_gram49_run0 0 0 0 5 (85872992000666) false = box11439_1_gram49_left := by decide +kernel

private def box11439_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram49_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box11439_1_gram49_right : Option (Grid 12) := box11439_1_gram49_rightRows.map Grid.ofRows
private theorem box11439_1_gram49_right_eq : splitChild? row11439Orientation.signs box11439_1_gram49_run0 0 0 0 5 (85872992000666) true = box11439_1_gram49_right := by decide +kernel

private def box11439_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram49_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130))).map Grid.toRows)
private def box11439_1_gram50_run0 : Option (Grid 12) := box11439_1_gram50_run0Rows.map Grid.ofRows
private theorem box11439_1_gram50_run0_eq : (box11439_1_gram49_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130)) = box11439_1_gram50_run0 := by decide +kernel

private theorem box11439_1_gram50_run : box11439_1_gram49_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130) = box11439_1_gram50_run0 :=
  box11439_1_gram50_run0_eq

def box11439_1_gram50 : Tree 12 := .close 6 0x312032a5a273321021505130
private theorem box11439_1_gram50_checked : box11439_1_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram50_run (by decide +kernel)

private def box11439_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram49_right.bind (run row11439Orientation.signs 28 0xa172a152a271a721a180a1708170a130213032a570a3a052a271a183a24343504250403132708170435070a5a154a0524031435021505130))).map Grid.toRows)
private def box11439_1_gram51_run0 : Option (Grid 12) := box11439_1_gram51_run0Rows.map Grid.ofRows
private theorem box11439_1_gram51_run0_eq : (box11439_1_gram49_right.bind (run row11439Orientation.signs 28 0xa172a152a271a721a180a1708170a130213032a570a3a052a271a183a24343504250403132708170435070a5a154a0524031435021505130)) = box11439_1_gram51_run0 := by decide +kernel

private theorem box11439_1_gram51_run : box11439_1_gram49_right.bind (run row11439Orientation.signs 28 0xa172a152a271a721a180a1708170a130213032a570a3a052a271a183a24343504250403132708170435070a5a154a0524031435021505130) = box11439_1_gram51_run0 :=
  box11439_1_gram51_run0_eq

def box11439_1_gram51 : Tree 12 := .close 28 0xa172a152a271a721a180a1708170a130213032a570a3a052a271a183a24343504250403132708170435070a5a154a0524031435021505130
private theorem box11439_1_gram51_checked : box11439_1_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram51_run (by decide +kernel)

def box11439_1_gram49 : Tree 12 := .split 6 0x403143a5a27587a3a7534253 0 5 (85872992000666) box11439_1_gram50 box11439_1_gram51
private theorem box11439_1_gram49_checked : box11439_1_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram49_run box11439_1_gram49_left_eq box11439_1_gram49_right_eq box11439_1_gram50_checked box11439_1_gram51_checked

private def box11439_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram48_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130))).map Grid.toRows)
private def box11439_1_gram52_run0 : Option (Grid 12) := box11439_1_gram52_run0Rows.map Grid.ofRows
private theorem box11439_1_gram52_run0_eq : (box11439_1_gram48_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130)) = box11439_1_gram52_run0 := by decide +kernel

private theorem box11439_1_gram52_run : box11439_1_gram48_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130) = box11439_1_gram52_run0 :=
  box11439_1_gram52_run0_eq

def box11439_1_gram52 : Tree 12 := .close 7 0x312032a5a2733210a75321505130
private theorem box11439_1_gram52_checked : box11439_1_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram52_run (by decide +kernel)

def box11439_1_gram48 : Tree 12 := .split 0 0x0 3 5 (-59410368418913) box11439_1_gram49 box11439_1_gram52
private theorem box11439_1_gram48_checked : box11439_1_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram46_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram48_run box11439_1_gram48_left_eq box11439_1_gram48_right_eq box11439_1_gram49_checked box11439_1_gram52_checked

def box11439_1_gram46 : Tree 12 := .split 0 0x0 0 5 (62142239410324) box11439_1_gram47 box11439_1_gram48
private theorem box11439_1_gram46_checked : box11439_1_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram45_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram46_run box11439_1_gram46_left_eq box11439_1_gram46_right_eq box11439_1_gram47_checked box11439_1_gram48_checked

private def box11439_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram45_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_1_gram53_run0 : Option (Grid 12) := box11439_1_gram53_run0Rows.map Grid.ofRows
private theorem box11439_1_gram53_run0_eq : (box11439_1_gram45_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_1_gram53_run0 := by decide +kernel

private theorem box11439_1_gram53_run : box11439_1_gram45_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_1_gram53_run0 :=
  box11439_1_gram53_run0_eq

private def box11439_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram53_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11439_1_gram53_left : Option (Grid 12) := box11439_1_gram53_leftRows.map Grid.ofRows
private theorem box11439_1_gram53_left_eq : splitChild? row11439Orientation.signs box11439_1_gram53_run0 0 0 0 5 (62142239410324) false = box11439_1_gram53_left := by decide +kernel

private def box11439_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram53_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11439_1_gram53_right : Option (Grid 12) := box11439_1_gram53_rightRows.map Grid.ofRows
private theorem box11439_1_gram53_right_eq : splitChild? row11439Orientation.signs box11439_1_gram53_run0 0 0 0 5 (62142239410324) true = box11439_1_gram53_right := by decide +kernel

private def box11439_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130))).map Grid.toRows)
private def box11439_1_gram54_run0 : Option (Grid 12) := box11439_1_gram54_run0Rows.map Grid.ofRows
private theorem box11439_1_gram54_run0_eq : (box11439_1_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130)) = box11439_1_gram54_run0 := by decide +kernel

private theorem box11439_1_gram54_run : box11439_1_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130) = box11439_1_gram54_run0 :=
  box11439_1_gram54_run0_eq

def box11439_1_gram54 : Tree 12 := .close 7 0xa273a753a2535320321021505130
private theorem box11439_1_gram54_checked : box11439_1_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram54_run (by decide +kernel)

private theorem box11439_1_gram55_run : box11439_1_gram53_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram53_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram53_right

private def box11439_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram53_right 0 0 3 5 (-59410368418913) false).map Grid.toRows)
private def box11439_1_gram55_left : Option (Grid 12) := box11439_1_gram55_leftRows.map Grid.ofRows
private theorem box11439_1_gram55_left_eq : splitChild? row11439Orientation.signs box11439_1_gram53_right 0 0 3 5 (-59410368418913) false = box11439_1_gram55_left := by decide +kernel

private def box11439_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram53_right 0 0 3 5 (-59410368418913) true).map Grid.toRows)
private def box11439_1_gram55_right : Option (Grid 12) := box11439_1_gram55_rightRows.map Grid.ofRows
private theorem box11439_1_gram55_right_eq : splitChild? row11439Orientation.signs box11439_1_gram53_right 0 0 3 5 (-59410368418913) true = box11439_1_gram55_right := by decide +kernel

private def box11439_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753))).map Grid.toRows)
private def box11439_1_gram56_run0 : Option (Grid 12) := box11439_1_gram56_run0Rows.map Grid.ofRows
private theorem box11439_1_gram56_run0_eq : (box11439_1_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753)) = box11439_1_gram56_run0 := by decide +kernel

private theorem box11439_1_gram56_run : box11439_1_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753) = box11439_1_gram56_run0 :=
  box11439_1_gram56_run0_eq

def box11439_1_gram56 : Tree 12 := .close 7 0x40a3a043a052403143a5a275a753
private theorem box11439_1_gram56_checked : box11439_1_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram56_run (by decide +kernel)

private def box11439_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram55_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130))).map Grid.toRows)
private def box11439_1_gram57_run0 : Option (Grid 12) := box11439_1_gram57_run0Rows.map Grid.ofRows
private theorem box11439_1_gram57_run0_eq : (box11439_1_gram55_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130)) = box11439_1_gram57_run0 := by decide +kernel

private theorem box11439_1_gram57_run : box11439_1_gram55_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130) = box11439_1_gram57_run0 :=
  box11439_1_gram57_run0_eq

def box11439_1_gram57 : Tree 12 := .close 6 0x215442a3a253321021505130
private theorem box11439_1_gram57_checked : box11439_1_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram57_run (by decide +kernel)

def box11439_1_gram55 : Tree 12 := .split 0 0x0 3 5 (-59410368418913) box11439_1_gram56 box11439_1_gram57
private theorem box11439_1_gram55_checked : box11439_1_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram55_run box11439_1_gram55_left_eq box11439_1_gram55_right_eq box11439_1_gram56_checked box11439_1_gram57_checked

def box11439_1_gram53 : Tree 12 := .split 1 0xa083 0 5 (62142239410324) box11439_1_gram54 box11439_1_gram55
private theorem box11439_1_gram53_checked : box11439_1_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram45_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram53_run box11439_1_gram53_left_eq box11439_1_gram53_right_eq box11439_1_gram54_checked box11439_1_gram55_checked

def box11439_1_gram45 : Tree 12 := .split 0 0x0 3 10 (-62142239410325) box11439_1_gram46 box11439_1_gram53
private theorem box11439_1_gram45_checked : box11439_1_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram39_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram45_run box11439_1_gram45_left_eq box11439_1_gram45_right_eq box11439_1_gram46_checked box11439_1_gram53_checked

def box11439_1_gram39 : Tree 12 := .split 1 0xa083 3 5 (-104140002608186) box11439_1_gram40 box11439_1_gram45
theorem box11439_1_gram39_checked : box11439_1_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram39_run box11439_1_gram39_left_eq box11439_1_gram39_right_eq box11439_1_gram40_checked box11439_1_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
