module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram81_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_21_gram82_run0 : Option (Grid 12) := box30328_21_gram82_run0Rows.map Grid.ofRows
private theorem box30328_21_gram82_run0_eq : (box30328_21_gram81_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_21_gram82_run0 := by decide +kernel

private theorem box30328_21_gram82_run : box30328_21_gram81_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_21_gram82_run0 :=
  box30328_21_gram82_run0_eq

private def box30328_21_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram82_run0 0 0 0 5 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram82_left : Option (Grid 12) := box30328_21_gram82_leftRows.map Grid.ofRows
private theorem box30328_21_gram82_left_eq : splitChild? row30328Orientation.signs box30328_21_gram82_run0 0 0 0 5 (93538505663265) false = box30328_21_gram82_left := by decide +kernel

private def box30328_21_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram82_run0 0 0 0 5 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram82_right : Option (Grid 12) := box30328_21_gram82_rightRows.map Grid.ofRows
private theorem box30328_21_gram82_right_eq : splitChild? row30328Orientation.signs box30328_21_gram82_run0 0 0 0 5 (93538505663265) true = box30328_21_gram82_right := by decide +kernel

private def box30328_21_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram82_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram83_run0 : Option (Grid 12) := box30328_21_gram83_run0Rows.map Grid.ofRows
private theorem box30328_21_gram83_run0_eq : (box30328_21_gram82_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram83_run0 := by decide +kernel

private theorem box30328_21_gram83_run : box30328_21_gram82_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram83_run0 :=
  box30328_21_gram83_run0_eq

private def box30328_21_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram83_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram83_left : Option (Grid 12) := box30328_21_gram83_leftRows.map Grid.ofRows
private theorem box30328_21_gram83_left_eq : splitChild? row30328Orientation.signs box30328_21_gram83_run0 0 0 0 7 (139263774643868) false = box30328_21_gram83_left := by decide +kernel

private def box30328_21_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram83_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram83_right : Option (Grid 12) := box30328_21_gram83_rightRows.map Grid.ofRows
private theorem box30328_21_gram83_right_eq : splitChild? row30328Orientation.signs box30328_21_gram83_run0 0 0 0 7 (139263774643868) true = box30328_21_gram83_right := by decide +kernel

private theorem box30328_21_gram84_run : box30328_21_gram83_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram83_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram83_left

private def box30328_21_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram83_left 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram84_left : Option (Grid 12) := box30328_21_gram84_leftRows.map Grid.ofRows
private theorem box30328_21_gram84_left_eq : splitChild? row30328Orientation.signs box30328_21_gram83_left 0 0 5 7 (-186837611313986) false = box30328_21_gram84_left := by decide +kernel

private def box30328_21_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram83_left 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram84_right : Option (Grid 12) := box30328_21_gram84_rightRows.map Grid.ofRows
private theorem box30328_21_gram84_right_eq : splitChild? row30328Orientation.signs box30328_21_gram83_left 0 0 5 7 (-186837611313986) true = box30328_21_gram84_right := by decide +kernel

private def box30328_21_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram84_left.bind (run row30328Orientation.signs 32 0x706360727062726076306320607363b88653637265b0b3a05320321063b853b772b531a5b052a1b0b3a0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b0736572a372a0726072b0523270b3a772b5b2a5ba75a37232707250))).map Grid.toRows)
private def box30328_21_gram85_run0 : Option (Grid 12) := box30328_21_gram85_run0Rows.map Grid.ofRows
private theorem box30328_21_gram85_run0_eq : (box30328_21_gram84_left.bind (run row30328Orientation.signs 32 0x706360727062726076306320607363b88653637265b0b3a05320321063b853b772b531a5b052a1b0b3a0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b0736572a372a0726072b0523270b3a772b5b2a5ba75a37232707250)) = box30328_21_gram85_run0 := by decide +kernel

private def box30328_21_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram85_run0.bind (run row30328Orientation.signs 16 0x706360727062726076306320607363b88653637265b0b3a05320321063b853b7))).map Grid.toRows)
private def box30328_21_gram85_run32 : Option (Grid 12) := box30328_21_gram85_run32Rows.map Grid.ofRows
private theorem box30328_21_gram85_run32_eq : (box30328_21_gram85_run0.bind (run row30328Orientation.signs 16 0x706360727062726076306320607363b88653637265b0b3a05320321063b853b7)) = box30328_21_gram85_run32 := by decide +kernel

private theorem box30328_21_gram85_run : box30328_21_gram84_left.bind (run row30328Orientation.signs 48 0x706360727062726076306320607363b88653637265b0b3a05320321063b853b772b531a5b052a1b0b3a0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b0736572a372a0726072b0523270b3a772b5b2a5ba75a37232707250) = box30328_21_gram85_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x706360727062726076306320607363b88653637265b0b3a05320321063b853b772b531a5b052a1b0b3a0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b0736572a372a0726072b0523270b3a772b5b2a5ba75a37232707250 box30328_21_gram85_run0_eq (box30328_21_gram85_run32_eq)

def box30328_21_gram85 : Tree 12 := .close 48 0x706360727062726076306320607363b88653637265b0b3a05320321063b853b772b531a5b052a1b0b3a0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b0736572a372a0726072b0523270b3a772b5b2a5ba75a37232707250
private theorem box30328_21_gram85_checked : box30328_21_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram85_run (by decide +kernel)

private def box30328_21_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram84_right.bind (run row30328Orientation.signs 4 0xa07272b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram86_run0 : Option (Grid 12) := box30328_21_gram86_run0Rows.map Grid.ofRows
private theorem box30328_21_gram86_run0_eq : (box30328_21_gram84_right.bind (run row30328Orientation.signs 4 0xa07272b5b2a5ba75)) = box30328_21_gram86_run0 := by decide +kernel

private theorem box30328_21_gram86_run : box30328_21_gram84_right.bind (run row30328Orientation.signs 4 0xa07272b5b2a5ba75) = box30328_21_gram86_run0 :=
  box30328_21_gram86_run0_eq

private def box30328_21_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram86_run0 0 0 0 5 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram86_left : Option (Grid 12) := box30328_21_gram86_leftRows.map Grid.ofRows
private theorem box30328_21_gram86_left_eq : splitChild? row30328Orientation.signs box30328_21_gram86_run0 0 0 0 5 (82107188418114) false = box30328_21_gram86_left := by decide +kernel

private def box30328_21_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram86_run0 0 0 0 5 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram86_right : Option (Grid 12) := box30328_21_gram86_rightRows.map Grid.ofRows
private theorem box30328_21_gram86_right_eq : splitChild? row30328Orientation.signs box30328_21_gram86_run0 0 0 0 5 (82107188418114) true = box30328_21_gram86_right := by decide +kernel

private theorem box30328_21_gram87_run : box30328_21_gram86_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram86_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram86_left

private def box30328_21_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram86_left 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram87_left : Option (Grid 12) := box30328_21_gram87_leftRows.map Grid.ofRows
private theorem box30328_21_gram87_left_eq : splitChild? row30328Orientation.signs box30328_21_gram86_left 0 0 0 7 (127832457398717) false = box30328_21_gram87_left := by decide +kernel

private def box30328_21_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram86_left 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram87_right : Option (Grid 12) := box30328_21_gram87_rightRows.map Grid.ofRows
private theorem box30328_21_gram87_right_eq : splitChild? row30328Orientation.signs box30328_21_gram86_left 0 0 0 7 (127832457398717) true = box30328_21_gram87_right := by decide +kernel

private def box30328_21_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram87_left.bind (run row30328Orientation.signs 8 0xb0a5b075b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_21_gram88_run0 : Option (Grid 12) := box30328_21_gram88_run0Rows.map Grid.ofRows
private theorem box30328_21_gram88_run0_eq : (box30328_21_gram87_left.bind (run row30328Orientation.signs 8 0xb0a5b075b073b3a2a372a07232707250)) = box30328_21_gram88_run0 := by decide +kernel

private theorem box30328_21_gram88_run : box30328_21_gram87_left.bind (run row30328Orientation.signs 8 0xb0a5b075b073b3a2a372a07232707250) = box30328_21_gram88_run0 :=
  box30328_21_gram88_run0_eq

def box30328_21_gram88 : Tree 12 := .close 8 0xb0a5b075b073b3a2a372a07232707250
private theorem box30328_21_gram88_checked : box30328_21_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram87_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram88_run (by decide +kernel)

private def box30328_21_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram87_right.bind (run row30328Orientation.signs 24 0x762060b880b660b5b075b0738653805365b0b3a08650532053b7b0a5b073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_21_gram89_run0 : Option (Grid 12) := box30328_21_gram89_run0Rows.map Grid.ofRows
private theorem box30328_21_gram89_run0_eq : (box30328_21_gram87_right.bind (run row30328Orientation.signs 24 0x762060b880b660b5b075b0738653805365b0b3a08650532053b7b0a5b073b3a26572a3726372a0726072327072507230)) = box30328_21_gram89_run0 := by decide +kernel

private theorem box30328_21_gram89_run : box30328_21_gram87_right.bind (run row30328Orientation.signs 24 0x762060b880b660b5b075b0738653805365b0b3a08650532053b7b0a5b073b3a26572a3726372a0726072327072507230) = box30328_21_gram89_run0 :=
  box30328_21_gram89_run0_eq

def box30328_21_gram89 : Tree 12 := .close 24 0x762060b880b660b5b075b0738653805365b0b3a08650532053b7b0a5b073b3a26572a3726372a0726072327072507230
private theorem box30328_21_gram89_checked : box30328_21_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram87_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram89_run (by decide +kernel)

def box30328_21_gram87 : Tree 12 := .split 0 0x0 0 7 (127832457398717) box30328_21_gram88 box30328_21_gram89
private theorem box30328_21_gram87_checked : box30328_21_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram86_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram87_run box30328_21_gram87_left_eq box30328_21_gram87_right_eq box30328_21_gram88_checked box30328_21_gram89_checked

private def box30328_21_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram86_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_21_gram90_run0 : Option (Grid 12) := box30328_21_gram90_run0Rows.map Grid.ofRows
private theorem box30328_21_gram90_run0_eq : (box30328_21_gram86_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_21_gram90_run0 := by decide +kernel

private theorem box30328_21_gram90_run : box30328_21_gram86_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_21_gram90_run0 :=
  box30328_21_gram90_run0_eq

private def box30328_21_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram90_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram90_left : Option (Grid 12) := box30328_21_gram90_leftRows.map Grid.ofRows
private theorem box30328_21_gram90_left_eq : splitChild? row30328Orientation.signs box30328_21_gram90_run0 0 0 0 7 (127832457398717) false = box30328_21_gram90_left := by decide +kernel

private def box30328_21_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram90_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram90_right : Option (Grid 12) := box30328_21_gram90_rightRows.map Grid.ofRows
private theorem box30328_21_gram90_right_eq : splitChild? row30328Orientation.signs box30328_21_gram90_run0 0 0 0 7 (127832457398717) true = box30328_21_gram90_right := by decide +kernel

private def box30328_21_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram90_left.bind (run row30328Orientation.signs 30 0x60b5b0756583b07386537053637265b05370b3505320b3107210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607272a032707250))).map Grid.toRows)
private def box30328_21_gram91_run0 : Option (Grid 12) := box30328_21_gram91_run0Rows.map Grid.ofRows
private theorem box30328_21_gram91_run0_eq : (box30328_21_gram90_left.bind (run row30328Orientation.signs 30 0x60b5b0756583b07386537053637265b05370b3505320b3107210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607272a032707250)) = box30328_21_gram91_run0 := by decide +kernel

private theorem box30328_21_gram91_run : box30328_21_gram90_left.bind (run row30328Orientation.signs 30 0x60b5b0756583b07386537053637265b05370b3505320b3107210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607272a032707250) = box30328_21_gram91_run0 :=
  box30328_21_gram91_run0_eq

def box30328_21_gram91 : Tree 12 := .close 30 0x60b5b0756583b07386537053637265b05370b3505320b3107210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607272a032707250
private theorem box30328_21_gram91_checked : box30328_21_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram91_run (by decide +kernel)

private def box30328_21_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram90_right.bind (run row30328Orientation.signs 32 0x65838563637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_21_gram92_run0 : Option (Grid 12) := box30328_21_gram92_run0Rows.map Grid.ofRows
private theorem box30328_21_gram92_run0_eq : (box30328_21_gram90_right.bind (run row30328Orientation.signs 32 0x65838563637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230)) = box30328_21_gram92_run0 := by decide +kernel

private def box30328_21_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram92_run0.bind (run row30328Orientation.signs 3 0x658385636372))).map Grid.toRows)
private def box30328_21_gram92_run32 : Option (Grid 12) := box30328_21_gram92_run32Rows.map Grid.ofRows
private theorem box30328_21_gram92_run32_eq : (box30328_21_gram92_run0.bind (run row30328Orientation.signs 3 0x658385636372)) = box30328_21_gram92_run32 := by decide +kernel

private theorem box30328_21_gram92_run : box30328_21_gram90_right.bind (run row30328Orientation.signs 35 0x65838563637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230) = box30328_21_gram92_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x65838563637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230 box30328_21_gram92_run0_eq (box30328_21_gram92_run32_eq)

def box30328_21_gram92 : Tree 12 := .close 35 0x65838563637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b3a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230
private theorem box30328_21_gram92_checked : box30328_21_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram92_run (by decide +kernel)

def box30328_21_gram90 : Tree 12 := .split 2 0xb0522150 0 7 (127832457398717) box30328_21_gram91 box30328_21_gram92
private theorem box30328_21_gram90_checked : box30328_21_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram86_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram90_run box30328_21_gram90_left_eq box30328_21_gram90_right_eq box30328_21_gram91_checked box30328_21_gram92_checked

def box30328_21_gram86 : Tree 12 := .split 4 0xa07272b5b2a5ba75 0 5 (82107188418114) box30328_21_gram87 box30328_21_gram90
private theorem box30328_21_gram86_checked : box30328_21_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram84_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram86_run box30328_21_gram86_left_eq box30328_21_gram86_right_eq box30328_21_gram87_checked box30328_21_gram90_checked

def box30328_21_gram84 : Tree 12 := .split 0 0x0 5 7 (-186837611313986) box30328_21_gram85 box30328_21_gram86
private theorem box30328_21_gram84_checked : box30328_21_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram84_run box30328_21_gram84_left_eq box30328_21_gram84_right_eq box30328_21_gram85_checked box30328_21_gram86_checked

private def box30328_21_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram83_right.bind (run row30328Orientation.signs 30 0x763063206073607263b8b3a08650652072b56073b052b21063b8b073b3a08650b073b3a2ba72b0526052b2a7a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_21_gram93_run0 : Option (Grid 12) := box30328_21_gram93_run0Rows.map Grid.ofRows
private theorem box30328_21_gram93_run0_eq : (box30328_21_gram83_right.bind (run row30328Orientation.signs 30 0x763063206073607263b8b3a08650652072b56073b052b21063b8b073b3a08650b073b3a2ba72b0526052b2a7a07380736572a3726372a07232707230)) = box30328_21_gram93_run0 := by decide +kernel

private theorem box30328_21_gram93_run : box30328_21_gram83_right.bind (run row30328Orientation.signs 30 0x763063206073607263b8b3a08650652072b56073b052b21063b8b073b3a08650b073b3a2ba72b0526052b2a7a07380736572a3726372a07232707230) = box30328_21_gram93_run0 :=
  box30328_21_gram93_run0_eq

def box30328_21_gram93 : Tree 12 := .close 30 0x763063206073607263b8b3a08650652072b56073b052b21063b8b073b3a08650b073b3a2ba72b0526052b2a7a07380736572a3726372a07232707230
private theorem box30328_21_gram93_checked : box30328_21_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram83_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram93_run (by decide +kernel)

def box30328_21_gram83 : Tree 12 := .split 1 0x2150 0 7 (139263774643868) box30328_21_gram84 box30328_21_gram93
private theorem box30328_21_gram83_checked : box30328_21_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram83_run box30328_21_gram83_left_eq box30328_21_gram83_right_eq box30328_21_gram84_checked box30328_21_gram93_checked

private def box30328_21_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram82_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_21_gram94_run0 : Option (Grid 12) := box30328_21_gram94_run0Rows.map Grid.ofRows
private theorem box30328_21_gram94_run0_eq : (box30328_21_gram82_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_21_gram94_run0 := by decide +kernel

private theorem box30328_21_gram94_run : box30328_21_gram82_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_21_gram94_run0 :=
  box30328_21_gram94_run0_eq

private def box30328_21_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram94_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram94_left : Option (Grid 12) := box30328_21_gram94_leftRows.map Grid.ofRows
private theorem box30328_21_gram94_left_eq : splitChild? row30328Orientation.signs box30328_21_gram94_run0 0 0 0 7 (139263774643868) false = box30328_21_gram94_left := by decide +kernel

private def box30328_21_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram94_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram94_right : Option (Grid 12) := box30328_21_gram94_rightRows.map Grid.ofRows
private theorem box30328_21_gram94_right_eq : splitChild? row30328Orientation.signs box30328_21_gram94_run0 0 0 0 7 (139263774643868) true = box30328_21_gram94_right := by decide +kernel

private theorem box30328_21_gram95_run : box30328_21_gram94_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram94_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram94_left

private def box30328_21_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram94_left 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram95_left : Option (Grid 12) := box30328_21_gram95_leftRows.map Grid.ofRows
private theorem box30328_21_gram95_left_eq : splitChild? row30328Orientation.signs box30328_21_gram94_left 0 0 5 7 (-186837611313986) false = box30328_21_gram95_left := by decide +kernel

private def box30328_21_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram94_left 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram95_right : Option (Grid 12) := box30328_21_gram95_rightRows.map Grid.ofRows
private theorem box30328_21_gram95_right_eq : splitChild? row30328Orientation.signs box30328_21_gram94_left 0 0 5 7 (-186837611313986) true = box30328_21_gram95_right := by decide +kernel

private def box30328_21_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram95_left.bind (run row30328Orientation.signs 32 0x63b831a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372a1b0321072b531a5a3725372a072a1b032708650b21053b772b5b073b052b3a0b210b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250))).map Grid.toRows)
private def box30328_21_gram96_run0 : Option (Grid 12) := box30328_21_gram96_run0Rows.map Grid.ofRows
private theorem box30328_21_gram96_run0_eq : (box30328_21_gram95_left.bind (run row30328Orientation.signs 32 0x63b831a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372a1b0321072b531a5a3725372a072a1b032708650b21053b772b5b073b052b3a0b210b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250)) = box30328_21_gram96_run0 := by decide +kernel

private def box30328_21_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram96_run0.bind (run row30328Orientation.signs 24 0x63b831a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372a1b0321072b531a5))).map Grid.toRows)
private def box30328_21_gram96_run32 : Option (Grid 12) := box30328_21_gram96_run32Rows.map Grid.ofRows
private theorem box30328_21_gram96_run32_eq : (box30328_21_gram96_run0.bind (run row30328Orientation.signs 24 0x63b831a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372a1b0321072b531a5)) = box30328_21_gram96_run32 := by decide +kernel

private theorem box30328_21_gram96_run : box30328_21_gram95_left.bind (run row30328Orientation.signs 56 0x63b831a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372a1b0321072b531a5a3725372a072a1b032708650b21053b772b5b073b052b3a0b210b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250) = box30328_21_gram96_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x63b831a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372a1b0321072b531a5a3725372a072a1b032708650b21053b772b5b073b052b3a0b210b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250 box30328_21_gram96_run0_eq (box30328_21_gram96_run32_eq)

private def box30328_21_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram96_run32 0 0 0 5 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram96_left : Option (Grid 12) := box30328_21_gram96_leftRows.map Grid.ofRows
private theorem box30328_21_gram96_left_eq : splitChild? row30328Orientation.signs box30328_21_gram96_run32 0 0 0 5 (104969822908416) false = box30328_21_gram96_left := by decide +kernel

private def box30328_21_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram96_run32 0 0 0 5 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram96_right : Option (Grid 12) := box30328_21_gram96_rightRows.map Grid.ofRows
private theorem box30328_21_gram96_right_eq : splitChild? row30328Orientation.signs box30328_21_gram96_run32 0 0 0 5 (104969822908416) true = box30328_21_gram96_right := by decide +kernel

private def box30328_21_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram96_left.bind (run row30328Orientation.signs 25 0x3286827632766385658385638653825363728732763265325320321063b882b672b58653637265b0b2503150215053203210))).map Grid.toRows)
private def box30328_21_gram97_run0 : Option (Grid 12) := box30328_21_gram97_run0Rows.map Grid.ofRows
private theorem box30328_21_gram97_run0_eq : (box30328_21_gram96_left.bind (run row30328Orientation.signs 25 0x3286827632766385658385638653825363728732763265325320321063b882b672b58653637265b0b2503150215053203210)) = box30328_21_gram97_run0 := by decide +kernel

private theorem box30328_21_gram97_run : box30328_21_gram96_left.bind (run row30328Orientation.signs 25 0x3286827632766385658385638653825363728732763265325320321063b882b672b58653637265b0b2503150215053203210) = box30328_21_gram97_run0 :=
  box30328_21_gram97_run0_eq

def box30328_21_gram97 : Tree 12 := .close 25 0x3286827632766385658385638653825363728732763265325320321063b882b672b58653637265b0b2503150215053203210
private theorem box30328_21_gram97_checked : box30328_21_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram96_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram97_run (by decide +kernel)

private def box30328_21_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram96_right.bind (run row30328Orientation.signs 11 0x763063b8607386536372763063b886536372605265b0))).map Grid.toRows)
private def box30328_21_gram98_run0 : Option (Grid 12) := box30328_21_gram98_run0Rows.map Grid.ofRows
private theorem box30328_21_gram98_run0_eq : (box30328_21_gram96_right.bind (run row30328Orientation.signs 11 0x763063b8607386536372763063b886536372605265b0)) = box30328_21_gram98_run0 := by decide +kernel

private theorem box30328_21_gram98_run : box30328_21_gram96_right.bind (run row30328Orientation.signs 11 0x763063b8607386536372763063b886536372605265b0) = box30328_21_gram98_run0 :=
  box30328_21_gram98_run0_eq

def box30328_21_gram98 : Tree 12 := .close 11 0x763063b8607386536372763063b886536372605265b0
private theorem box30328_21_gram98_checked : box30328_21_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram96_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram98_run (by decide +kernel)

def box30328_21_gram96 : Tree 12 := .split 56 0x63b831a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372321031a5a3725372a1b0321072b531a5a3725372a072a1b032708650b21053b772b5b073b052b3a0b210b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250 0 5 (104969822908416) box30328_21_gram97 box30328_21_gram98
private theorem box30328_21_gram96_checked : box30328_21_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram95_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram96_run box30328_21_gram96_left_eq box30328_21_gram96_right_eq box30328_21_gram97_checked box30328_21_gram98_checked

private def box30328_21_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram95_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram99_run0 : Option (Grid 12) := box30328_21_gram99_run0Rows.map Grid.ofRows
private theorem box30328_21_gram99_run0_eq : (box30328_21_gram95_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75)) = box30328_21_gram99_run0 := by decide +kernel

private theorem box30328_21_gram99_run : box30328_21_gram95_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75) = box30328_21_gram99_run0 :=
  box30328_21_gram99_run0_eq

private def box30328_21_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram99_run0 0 0 0 5 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram99_left : Option (Grid 12) := box30328_21_gram99_leftRows.map Grid.ofRows
private theorem box30328_21_gram99_left_eq : splitChild? row30328Orientation.signs box30328_21_gram99_run0 0 0 0 5 (104969822908416) false = box30328_21_gram99_left := by decide +kernel

private def box30328_21_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram99_run0 0 0 0 5 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram99_right : Option (Grid 12) := box30328_21_gram99_rightRows.map Grid.ofRows
private theorem box30328_21_gram99_right_eq : splitChild? row30328Orientation.signs box30328_21_gram99_run0 0 0 0 5 (104969822908416) true = box30328_21_gram99_right := by decide +kernel

private def box30328_21_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram99_left.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b2505320321053b731b772b571a5b07380536572a372b3a0b2505320a1207120b210321053b731b771a5b073a172a0726072b3a072b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150))).map Grid.toRows)
private def box30328_21_gram100_run0 : Option (Grid 12) := box30328_21_gram100_run0Rows.map Grid.ofRows
private theorem box30328_21_gram100_run0_eq : (box30328_21_gram99_left.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b2505320321053b731b772b571a5b07380536572a372b3a0b2505320a1207120b210321053b731b771a5b073a172a0726072b3a072b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150)) = box30328_21_gram100_run0 := by decide +kernel

private def box30328_21_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram100_run0.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b2505320321053b731b772b571a5b07380536572a372b3a0b2505320a1207120b210321053b731b771a5b073a172a0726072b3a072b571a5))).map Grid.toRows)
private def box30328_21_gram100_run32 : Option (Grid 12) := box30328_21_gram100_run32Rows.map Grid.ofRows
private theorem box30328_21_gram100_run32_eq : (box30328_21_gram100_run0.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b2505320321053b731b772b571a5b07380536572a372b3a0b2505320a1207120b210321053b731b771a5b073a172a0726072b3a072b571a5)) = box30328_21_gram100_run32 := by decide +kernel

private def box30328_21_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram100_run32.bind (run row30328Orientation.signs 16 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372))).map Grid.toRows)
private def box30328_21_gram100_run64 : Option (Grid 12) := box30328_21_gram100_run64Rows.map Grid.ofRows
private theorem box30328_21_gram100_run64_eq : (box30328_21_gram100_run32.bind (run row30328Orientation.signs 16 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a372)) = box30328_21_gram100_run64 := by decide +kernel

private theorem box30328_21_gram100_run : box30328_21_gram99_left.bind (run row30328Orientation.signs 80 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b2505320321053b731b772b571a5b07380536572a372b3a0b2505320a1207120b210321053b731b771a5b073a172a0726072b3a072b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150) = box30328_21_gram100_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b2505320321053b731b772b571a5b07380536572a372b3a0b2505320a1207120b210321053b731b771a5b073a172a0726072b3a072b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150 box30328_21_gram100_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b2505320321053b731b772b571a5b07380536572a372b3a0b2505320a1207120b210321053b731b771a5b073a172a0726072b3a072b571a5 box30328_21_gram100_run32_eq (box30328_21_gram100_run64_eq))

def box30328_21_gram100 : Tree 12 := .close 80 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b2505320321053b731b772b571a5b07380536572a372b3a0b2505320a1207120b210321053b731b771a5b073a172a0726072b3a072b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150
private theorem box30328_21_gram100_checked : box30328_21_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram99_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram100_run (by decide +kernel)

private def box30328_21_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram99_right.bind (run row30328Orientation.signs 32 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150))).map Grid.toRows)
private def box30328_21_gram101_run0 : Option (Grid 12) := box30328_21_gram101_run0Rows.map Grid.ofRows
private theorem box30328_21_gram101_run0_eq : (box30328_21_gram99_right.bind (run row30328Orientation.signs 32 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150)) = box30328_21_gram101_run0 := by decide +kernel

private def box30328_21_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram101_run0.bind (run row30328Orientation.signs 32 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052))).map Grid.toRows)
private def box30328_21_gram101_run32 : Option (Grid 12) := box30328_21_gram101_run32Rows.map Grid.ofRows
private theorem box30328_21_gram101_run32_eq : (box30328_21_gram101_run0.bind (run row30328Orientation.signs 32 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052)) = box30328_21_gram101_run32 := by decide +kernel

private def box30328_21_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram101_run32.bind (run row30328Orientation.signs 32 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372))).map Grid.toRows)
private def box30328_21_gram101_run64 : Option (Grid 12) := box30328_21_gram101_run64Rows.map Grid.ofRows
private theorem box30328_21_gram101_run64_eq : (box30328_21_gram101_run32.bind (run row30328Orientation.signs 32 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372)) = box30328_21_gram101_run64 := by decide +kernel

private def box30328_21_gram101_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram101_run64.bind (run row30328Orientation.signs 7 0x63b872b5a2538053a3728650b250))).map Grid.toRows)
private def box30328_21_gram101_run96 : Option (Grid 12) := box30328_21_gram101_run96Rows.map Grid.ofRows
private theorem box30328_21_gram101_run96_eq : (box30328_21_gram101_run64.bind (run row30328Orientation.signs 7 0x63b872b5a2538053a3728650b250)) = box30328_21_gram101_run96 := by decide +kernel

private theorem box30328_21_gram101_run : box30328_21_gram99_right.bind (run row30328Orientation.signs 103 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150) = box30328_21_gram101_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150 box30328_21_gram101_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052 box30328_21_gram101_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372 box30328_21_gram101_run64_eq (box30328_21_gram101_run96_eq)))

private def box30328_21_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram101_run96 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram101_left : Option (Grid 12) := box30328_21_gram101_leftRows.map Grid.ofRows
private theorem box30328_21_gram101_left_eq : splitChild? row30328Orientation.signs box30328_21_gram101_run96 0 0 0 7 (127832457398717) false = box30328_21_gram101_left := by decide +kernel

private def box30328_21_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram101_run96 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram101_right : Option (Grid 12) := box30328_21_gram101_rightRows.map Grid.ofRows
private theorem box30328_21_gram101_right_eq : splitChild? row30328Orientation.signs box30328_21_gram101_run96 0 0 0 7 (127832457398717) true = box30328_21_gram101_right := by decide +kernel

private def box30328_21_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram101_left.bind (run row30328Orientation.signs 8 0x653263b8658386536372865053203210))).map Grid.toRows)
private def box30328_21_gram102_run0 : Option (Grid 12) := box30328_21_gram102_run0Rows.map Grid.ofRows
private theorem box30328_21_gram102_run0_eq : (box30328_21_gram101_left.bind (run row30328Orientation.signs 8 0x653263b8658386536372865053203210)) = box30328_21_gram102_run0 := by decide +kernel

private theorem box30328_21_gram102_run : box30328_21_gram101_left.bind (run row30328Orientation.signs 8 0x653263b8658386536372865053203210) = box30328_21_gram102_run0 :=
  box30328_21_gram102_run0_eq

def box30328_21_gram102 : Tree 12 := .close 8 0x653263b8658386536372865053203210
private theorem box30328_21_gram102_checked : box30328_21_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram102_run (by decide +kernel)

private def box30328_21_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram101_right.bind (run row30328Orientation.signs 14 0x652060b565a36583b073865365a2a372637260728650723053203210))).map Grid.toRows)
private def box30328_21_gram103_run0 : Option (Grid 12) := box30328_21_gram103_run0Rows.map Grid.ofRows
private theorem box30328_21_gram103_run0_eq : (box30328_21_gram101_right.bind (run row30328Orientation.signs 14 0x652060b565a36583b073865365a2a372637260728650723053203210)) = box30328_21_gram103_run0 := by decide +kernel

private theorem box30328_21_gram103_run : box30328_21_gram101_right.bind (run row30328Orientation.signs 14 0x652060b565a36583b073865365a2a372637260728650723053203210) = box30328_21_gram103_run0 :=
  box30328_21_gram103_run0_eq

def box30328_21_gram103 : Tree 12 := .close 14 0x652060b565a36583b073865365a2a372637260728650723053203210
private theorem box30328_21_gram103_checked : box30328_21_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram103_run (by decide +kernel)

def box30328_21_gram101 : Tree 12 := .split 103 0x63b872b5a2538053a3728650b25031505320321053b772b531a5b0736572a3726072a132b3a0b2505320321053b731b772b571a5b073a372a172a072a051b3a0b250321031b772b571a5b073a372a172a072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372a072b052b3a03270b21072b5b073a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150 0 7 (127832457398717) box30328_21_gram102 box30328_21_gram103
private theorem box30328_21_gram101_checked : box30328_21_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram99_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram101_run box30328_21_gram101_left_eq box30328_21_gram101_right_eq box30328_21_gram102_checked box30328_21_gram103_checked

def box30328_21_gram99 : Tree 12 := .split 12 0xb073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75 0 5 (104969822908416) box30328_21_gram100 box30328_21_gram101
private theorem box30328_21_gram99_checked : box30328_21_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram99_run box30328_21_gram99_left_eq box30328_21_gram99_right_eq box30328_21_gram100_checked box30328_21_gram101_checked

def box30328_21_gram95 : Tree 12 := .split 0 0x0 5 7 (-186837611313986) box30328_21_gram96 box30328_21_gram99
private theorem box30328_21_gram95_checked : box30328_21_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram94_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram95_run box30328_21_gram95_left_eq box30328_21_gram95_right_eq box30328_21_gram96_checked box30328_21_gram99_checked

private def box30328_21_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram94_right.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276317672b57685638586758765b2657163537275627160825061508730652080b672b56073b0528650b21063b853b780b6b073b3a08650b0736152b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072307120))).map Grid.toRows)
private def box30328_21_gram104_run0 : Option (Grid 12) := box30328_21_gram104_run0Rows.map Grid.ofRows
private theorem box30328_21_gram104_run0_eq : (box30328_21_gram94_right.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276317672b57685638586758765b2657163537275627160825061508730652080b672b56073b0528650b21063b853b780b6b073b3a08650b0736152b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072307120)) = box30328_21_gram104_run0 := by decide +kernel

private def box30328_21_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram104_run0.bind (run row30328Orientation.signs 18 0x5320321053b7b38732878276317672b57685638586758765b26571635372756271608250))).map Grid.toRows)
private def box30328_21_gram104_run32 : Option (Grid 12) := box30328_21_gram104_run32Rows.map Grid.ofRows
private theorem box30328_21_gram104_run32_eq : (box30328_21_gram104_run0.bind (run row30328Orientation.signs 18 0x5320321053b7b38732878276317672b57685638586758765b26571635372756271608250)) = box30328_21_gram104_run32 := by decide +kernel

private theorem box30328_21_gram104_run : box30328_21_gram94_right.bind (run row30328Orientation.signs 50 0x5320321053b7b38732878276317672b57685638586758765b2657163537275627160825061508730652080b672b56073b0528650b21063b853b780b6b073b3a08650b0736152b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072307120) = box30328_21_gram104_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x5320321053b7b38732878276317672b57685638586758765b2657163537275627160825061508730652080b672b56073b0528650b21063b853b780b6b073b3a08650b0736152b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072307120 box30328_21_gram104_run0_eq (box30328_21_gram104_run32_eq)

def box30328_21_gram104 : Tree 12 := .close 50 0x5320321053b7b38732878276317672b57685638586758765b2657163537275627160825061508730652080b672b56073b0528650b21063b853b780b6b073b3a08650b0736152b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072307120
private theorem box30328_21_gram104_checked : box30328_21_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram94_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram104_run (by decide +kernel)

def box30328_21_gram94 : Tree 12 := .split 2 0x31202150 0 7 (139263774643868) box30328_21_gram95 box30328_21_gram104
private theorem box30328_21_gram94_checked : box30328_21_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram94_run box30328_21_gram94_left_eq box30328_21_gram94_right_eq box30328_21_gram95_checked box30328_21_gram104_checked

def box30328_21_gram82 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (93538505663265) box30328_21_gram83 box30328_21_gram94
theorem box30328_21_gram82_checked : box30328_21_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram82_run box30328_21_gram82_left_eq box30328_21_gram82_right_eq box30328_21_gram83_checked box30328_21_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
