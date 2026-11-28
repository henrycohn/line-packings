module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

/-! # Gram checks for row 27702 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_7_gram36_run : box27702_7_gram35_left.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram35_left :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram35_left

private def box27702_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram35_left 0 0 3 11 (-86196972300309) false).map Grid.toRows)
private def box27702_7_gram36_left : Option (Grid 12) := box27702_7_gram36_leftRows.map Grid.ofRows
private theorem box27702_7_gram36_left_eq : splitChild? row27702Orientation.signs box27702_7_gram35_left 0 0 3 11 (-86196972300309) false = box27702_7_gram36_left := by decide +kernel

private def box27702_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram35_left 0 0 3 11 (-86196972300309) true).map Grid.toRows)
private def box27702_7_gram36_right : Option (Grid 12) := box27702_7_gram36_rightRows.map Grid.ofRows
private theorem box27702_7_gram36_right_eq : splitChild? row27702Orientation.signs box27702_7_gram35_left 0 0 3 11 (-86196972300309) true = box27702_7_gram36_right := by decide +kernel

private def box27702_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram36_left.bind (run row27702Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27702_7_gram37_run0 : Option (Grid 12) := box27702_7_gram37_run0Rows.map Grid.ofRows
private theorem box27702_7_gram37_run0_eq : (box27702_7_gram36_left.bind (run row27702Orientation.signs 1 0x63b9)) = box27702_7_gram37_run0 := by decide +kernel

private theorem box27702_7_gram37_run : box27702_7_gram36_left.bind (run row27702Orientation.signs 1 0x63b9) = box27702_7_gram37_run0 :=
  box27702_7_gram37_run0_eq

private def box27702_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram37_run0 0 0 1 11 (42351822793260) false).map Grid.toRows)
private def box27702_7_gram37_left : Option (Grid 12) := box27702_7_gram37_leftRows.map Grid.ofRows
private theorem box27702_7_gram37_left_eq : splitChild? row27702Orientation.signs box27702_7_gram37_run0 0 0 1 11 (42351822793260) false = box27702_7_gram37_left := by decide +kernel

private def box27702_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram37_run0 0 0 1 11 (42351822793260) true).map Grid.toRows)
private def box27702_7_gram37_right : Option (Grid 12) := box27702_7_gram37_rightRows.map Grid.ofRows
private theorem box27702_7_gram37_right_eq : splitChild? row27702Orientation.signs box27702_7_gram37_run0 0 0 1 11 (42351822793260) true = box27702_7_gram37_right := by decide +kernel

private def box27702_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram37_left.bind (run row27702Orientation.signs 6 0x321021b0b0319143b04343b1))).map Grid.toRows)
private def box27702_7_gram38_run0 : Option (Grid 12) := box27702_7_gram38_run0Rows.map Grid.ofRows
private theorem box27702_7_gram38_run0_eq : (box27702_7_gram37_left.bind (run row27702Orientation.signs 6 0x321021b0b0319143b04343b1)) = box27702_7_gram38_run0 := by decide +kernel

private theorem box27702_7_gram38_run : box27702_7_gram37_left.bind (run row27702Orientation.signs 6 0x321021b0b0319143b04343b1) = box27702_7_gram38_run0 :=
  box27702_7_gram38_run0_eq

private def box27702_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram38_run0 0 0 3 11 (-106288038649254) false).map Grid.toRows)
private def box27702_7_gram38_left : Option (Grid 12) := box27702_7_gram38_leftRows.map Grid.ofRows
private theorem box27702_7_gram38_left_eq : splitChild? row27702Orientation.signs box27702_7_gram38_run0 0 0 3 11 (-106288038649254) false = box27702_7_gram38_left := by decide +kernel

private def box27702_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram38_run0 0 0 3 11 (-106288038649254) true).map Grid.toRows)
private def box27702_7_gram38_right : Option (Grid 12) := box27702_7_gram38_rightRows.map Grid.ofRows
private theorem box27702_7_gram38_right_eq : splitChild? row27702Orientation.signs box27702_7_gram38_run0 0 0 3 11 (-106288038649254) true = box27702_7_gram38_right := by decide +kernel

private def box27702_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram38_left.bind (run row27702Orientation.signs 32 0x913232b1b261924192312130321042a791b6a2832163613282b142b132b1b26121303210816321636132326121b03210a4b361b3b26332b1b26121b086b963b9a3b882b6619498b364b391b361b3ba53b031))).map Grid.toRows)
private def box27702_7_gram39_run0 : Option (Grid 12) := box27702_7_gram39_run0Rows.map Grid.ofRows
private theorem box27702_7_gram39_run0_eq : (box27702_7_gram38_left.bind (run row27702Orientation.signs 32 0x913232b1b261924192312130321042a791b6a2832163613282b142b132b1b26121303210816321636132326121b03210a4b361b3b26332b1b26121b086b963b9a3b882b6619498b364b391b361b3ba53b031)) = box27702_7_gram39_run0 := by decide +kernel

private def box27702_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram39_run0.bind (run row27702Orientation.signs 9 0x913232b1b261924192312130321042a791b6))).map Grid.toRows)
private def box27702_7_gram39_run32 : Option (Grid 12) := box27702_7_gram39_run32Rows.map Grid.ofRows
private theorem box27702_7_gram39_run32_eq : (box27702_7_gram39_run0.bind (run row27702Orientation.signs 9 0x913232b1b261924192312130321042a791b6)) = box27702_7_gram39_run32 := by decide +kernel

private theorem box27702_7_gram39_run : box27702_7_gram38_left.bind (run row27702Orientation.signs 41 0x913232b1b261924192312130321042a791b6a2832163613282b142b132b1b26121303210816321636132326121b03210a4b361b3b26332b1b26121b086b963b9a3b882b6619498b364b391b361b3ba53b031) = box27702_7_gram39_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0x913232b1b261924192312130321042a791b6a2832163613282b142b132b1b26121303210816321636132326121b03210a4b361b3b26332b1b26121b086b963b9a3b882b6619498b364b391b361b3ba53b031 box27702_7_gram39_run0_eq (box27702_7_gram39_run32_eq)

def box27702_7_gram39 : Tree 12 := .close 41 0x913232b1b261924192312130321042a791b6a2832163613282b142b132b1b26121303210816321636132326121b03210a4b361b3b26332b1b26121b086b963b9a3b882b6619498b364b391b361b3ba53b031
private theorem box27702_7_gram39_checked : box27702_7_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram39_run (by decide +kernel)

private def box27702_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram38_right.bind (run row27702Orientation.signs 8 0x321032b992b621b3b263b21063b9b031))).map Grid.toRows)
private def box27702_7_gram40_run0 : Option (Grid 12) := box27702_7_gram40_run0Rows.map Grid.ofRows
private theorem box27702_7_gram40_run0_eq : (box27702_7_gram38_right.bind (run row27702Orientation.signs 8 0x321032b992b621b3b263b21063b9b031)) = box27702_7_gram40_run0 := by decide +kernel

private theorem box27702_7_gram40_run : box27702_7_gram38_right.bind (run row27702Orientation.signs 8 0x321032b992b621b3b263b21063b9b031) = box27702_7_gram40_run0 :=
  box27702_7_gram40_run0_eq

def box27702_7_gram40 : Tree 12 := .close 8 0x321032b992b621b3b263b21063b9b031
private theorem box27702_7_gram40_checked : box27702_7_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram40_run (by decide +kernel)

def box27702_7_gram38 : Tree 12 := .split 6 0x321021b0b0319143b04343b1 3 11 (-106288038649254) box27702_7_gram39 box27702_7_gram40
private theorem box27702_7_gram38_checked : box27702_7_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram38_run box27702_7_gram38_left_eq box27702_7_gram38_right_eq box27702_7_gram39_checked box27702_7_gram40_checked

private def box27702_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram37_right.bind (run row27702Orientation.signs 3 0xb04343b1b041))).map Grid.toRows)
private def box27702_7_gram41_run0 : Option (Grid 12) := box27702_7_gram41_run0Rows.map Grid.ofRows
private theorem box27702_7_gram41_run0_eq : (box27702_7_gram37_right.bind (run row27702Orientation.signs 3 0xb04343b1b041)) = box27702_7_gram41_run0 := by decide +kernel

private theorem box27702_7_gram41_run : box27702_7_gram37_right.bind (run row27702Orientation.signs 3 0xb04343b1b041) = box27702_7_gram41_run0 :=
  box27702_7_gram41_run0_eq

private def box27702_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram41_run0 0 0 3 11 (-106288038649254) false).map Grid.toRows)
private def box27702_7_gram41_left : Option (Grid 12) := box27702_7_gram41_leftRows.map Grid.ofRows
private theorem box27702_7_gram41_left_eq : splitChild? row27702Orientation.signs box27702_7_gram41_run0 0 0 3 11 (-106288038649254) false = box27702_7_gram41_left := by decide +kernel

private def box27702_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram41_run0 0 0 3 11 (-106288038649254) true).map Grid.toRows)
private def box27702_7_gram41_right : Option (Grid 12) := box27702_7_gram41_rightRows.map Grid.ofRows
private theorem box27702_7_gram41_right_eq : splitChild? row27702Orientation.signs box27702_7_gram41_run0 0 0 3 11 (-106288038649254) true = box27702_7_gram41_right := by decide +kernel

private def box27702_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram41_left.bind (run row27702Orientation.signs 10 0x321021b063b9a3b891b898b381b361b3ba53b031))).map Grid.toRows)
private def box27702_7_gram42_run0 : Option (Grid 12) := box27702_7_gram42_run0Rows.map Grid.ofRows
private theorem box27702_7_gram42_run0_eq : (box27702_7_gram41_left.bind (run row27702Orientation.signs 10 0x321021b063b9a3b891b898b381b361b3ba53b031)) = box27702_7_gram42_run0 := by decide +kernel

private theorem box27702_7_gram42_run : box27702_7_gram41_left.bind (run row27702Orientation.signs 10 0x321021b063b9a3b891b898b381b361b3ba53b031) = box27702_7_gram42_run0 :=
  box27702_7_gram42_run0_eq

private def box27702_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram42_run0 0 0 1 11 (52954433453500) false).map Grid.toRows)
private def box27702_7_gram42_left : Option (Grid 12) := box27702_7_gram42_leftRows.map Grid.ofRows
private theorem box27702_7_gram42_left_eq : splitChild? row27702Orientation.signs box27702_7_gram42_run0 0 0 1 11 (52954433453500) false = box27702_7_gram42_left := by decide +kernel

private def box27702_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram42_run0 0 0 1 11 (52954433453500) true).map Grid.toRows)
private def box27702_7_gram42_right : Option (Grid 12) := box27702_7_gram42_rightRows.map Grid.ofRows
private theorem box27702_7_gram42_right_eq : splitChild? row27702Orientation.signs box27702_7_gram42_run0 0 0 1 11 (52954433453500) true = box27702_7_gram42_right := by decide +kernel

private def box27702_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram42_left.bind (run row27702Orientation.signs 27 0x943143212130321042a7a25352b1b261326152b021b0321061b36193b263b26121b032106184a4b364b391b3849343b150b1b03121b0))).map Grid.toRows)
private def box27702_7_gram43_run0 : Option (Grid 12) := box27702_7_gram43_run0Rows.map Grid.ofRows
private theorem box27702_7_gram43_run0_eq : (box27702_7_gram42_left.bind (run row27702Orientation.signs 27 0x943143212130321042a7a25352b1b261326152b021b0321061b36193b263b26121b032106184a4b364b391b3849343b150b1b03121b0)) = box27702_7_gram43_run0 := by decide +kernel

private theorem box27702_7_gram43_run : box27702_7_gram42_left.bind (run row27702Orientation.signs 27 0x943143212130321042a7a25352b1b261326152b021b0321061b36193b263b26121b032106184a4b364b391b3849343b150b1b03121b0) = box27702_7_gram43_run0 :=
  box27702_7_gram43_run0_eq

def box27702_7_gram43 : Tree 12 := .close 27 0x943143212130321042a7a25352b1b261326152b021b0321061b36193b263b26121b032106184a4b364b391b3849343b150b1b03121b0
private theorem box27702_7_gram43_checked : box27702_7_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram43_run (by decide +kernel)

private def box27702_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram42_right.bind (run row27702Orientation.signs 32 0x32a5a274a47242b121b03210a4b842a7ba85a25385b1a2b152b1b26152b021b0321061b3819361938563b26365b1b26121b061b9a4b8a1b591b361b3849384b143b150b1b031))).map Grid.toRows)
private def box27702_7_gram44_run0 : Option (Grid 12) := box27702_7_gram44_run0Rows.map Grid.ofRows
private theorem box27702_7_gram44_run0_eq : (box27702_7_gram42_right.bind (run row27702Orientation.signs 32 0x32a5a274a47242b121b03210a4b842a7ba85a25385b1a2b152b1b26152b021b0321061b3819361938563b26365b1b26121b061b9a4b8a1b591b361b3849384b143b150b1b031)) = box27702_7_gram44_run0 := by decide +kernel

private def box27702_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram44_run0.bind (run row27702Orientation.signs 3 0x32a5a274a472))).map Grid.toRows)
private def box27702_7_gram44_run32 : Option (Grid 12) := box27702_7_gram44_run32Rows.map Grid.ofRows
private theorem box27702_7_gram44_run32_eq : (box27702_7_gram44_run0.bind (run row27702Orientation.signs 3 0x32a5a274a472)) = box27702_7_gram44_run32 := by decide +kernel

private theorem box27702_7_gram44_run : box27702_7_gram42_right.bind (run row27702Orientation.signs 35 0x32a5a274a47242b121b03210a4b842a7ba85a25385b1a2b152b1b26152b021b0321061b3819361938563b26365b1b26121b061b9a4b8a1b591b361b3849384b143b150b1b031) = box27702_7_gram44_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0x32a5a274a47242b121b03210a4b842a7ba85a25385b1a2b152b1b26152b021b0321061b3819361938563b26365b1b26121b061b9a4b8a1b591b361b3849384b143b150b1b031 box27702_7_gram44_run0_eq (box27702_7_gram44_run32_eq)

def box27702_7_gram44 : Tree 12 := .close 35 0x32a5a274a47242b121b03210a4b842a7ba85a25385b1a2b152b1b26152b021b0321061b3819361938563b26365b1b26121b061b9a4b8a1b591b361b3849384b143b150b1b031
private theorem box27702_7_gram44_checked : box27702_7_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram44_run (by decide +kernel)

def box27702_7_gram42 : Tree 12 := .split 10 0x321021b063b9a3b891b898b381b361b3ba53b031 1 11 (52954433453500) box27702_7_gram43 box27702_7_gram44
private theorem box27702_7_gram42_checked : box27702_7_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram42_run box27702_7_gram42_left_eq box27702_7_gram42_right_eq box27702_7_gram43_checked box27702_7_gram44_checked

private def box27702_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram41_right.bind (run row27702Orientation.signs 22 0xb062603232b1b261b061b23160213210b16321636132321021633261321061b321b0b21063b961b565b3b031))).map Grid.toRows)
private def box27702_7_gram45_run0 : Option (Grid 12) := box27702_7_gram45_run0Rows.map Grid.ofRows
private theorem box27702_7_gram45_run0_eq : (box27702_7_gram41_right.bind (run row27702Orientation.signs 22 0xb062603232b1b261b061b23160213210b16321636132321021633261321061b321b0b21063b961b565b3b031)) = box27702_7_gram45_run0 := by decide +kernel

private theorem box27702_7_gram45_run : box27702_7_gram41_right.bind (run row27702Orientation.signs 22 0xb062603232b1b261b061b23160213210b16321636132321021633261321061b321b0b21063b961b565b3b031) = box27702_7_gram45_run0 :=
  box27702_7_gram45_run0_eq

def box27702_7_gram45 : Tree 12 := .close 22 0xb062603232b1b261b061b23160213210b16321636132321021633261321061b321b0b21063b961b565b3b031
private theorem box27702_7_gram45_checked : box27702_7_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram45_run (by decide +kernel)

def box27702_7_gram41 : Tree 12 := .split 3 0xb04343b1b041 3 11 (-106288038649254) box27702_7_gram42 box27702_7_gram45
private theorem box27702_7_gram41_checked : box27702_7_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram41_run box27702_7_gram41_left_eq box27702_7_gram41_right_eq box27702_7_gram42_checked box27702_7_gram45_checked

def box27702_7_gram37 : Tree 12 := .split 1 0x63b9 1 11 (42351822793260) box27702_7_gram38 box27702_7_gram41
private theorem box27702_7_gram37_checked : box27702_7_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram37_run box27702_7_gram37_left_eq box27702_7_gram37_right_eq box27702_7_gram38_checked box27702_7_gram41_checked

private def box27702_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram36_right.bind (run row27702Orientation.signs 24 0xb1626132b2312130321032b1b2612130321032b621b0b21063b9b3866194b09464b39143b031403143b963b8b04343b1))).map Grid.toRows)
private def box27702_7_gram46_run0 : Option (Grid 12) := box27702_7_gram46_run0Rows.map Grid.ofRows
private theorem box27702_7_gram46_run0_eq : (box27702_7_gram36_right.bind (run row27702Orientation.signs 24 0xb1626132b2312130321032b1b2612130321032b621b0b21063b9b3866194b09464b39143b031403143b963b8b04343b1)) = box27702_7_gram46_run0 := by decide +kernel

private theorem box27702_7_gram46_run : box27702_7_gram36_right.bind (run row27702Orientation.signs 24 0xb1626132b2312130321032b1b2612130321032b621b0b21063b9b3866194b09464b39143b031403143b963b8b04343b1) = box27702_7_gram46_run0 :=
  box27702_7_gram46_run0_eq

def box27702_7_gram46 : Tree 12 := .close 24 0xb1626132b2312130321032b1b2612130321032b621b0b21063b9b3866194b09464b39143b031403143b963b8b04343b1
private theorem box27702_7_gram46_checked : box27702_7_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram46_run (by decide +kernel)

def box27702_7_gram36 : Tree 12 := .split 0 0x0 3 11 (-86196972300309) box27702_7_gram37 box27702_7_gram46
theorem box27702_7_gram36_checked : box27702_7_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram36_run box27702_7_gram36_left_eq box27702_7_gram36_right_eq box27702_7_gram37_checked box27702_7_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
