module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

/-! # Gram checks for row 27702 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_8_gram36_run : box27702_8_gram35_left.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram35_left :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram35_left

private def box27702_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram35_left 0 0 3 11 (-86859456768118) false).map Grid.toRows)
private def box27702_8_gram36_left : Option (Grid 12) := box27702_8_gram36_leftRows.map Grid.ofRows
private theorem box27702_8_gram36_left_eq : splitChild? row27702Orientation.signs box27702_8_gram35_left 0 0 3 11 (-86859456768118) false = box27702_8_gram36_left := by decide +kernel

private def box27702_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram35_left 0 0 3 11 (-86859456768118) true).map Grid.toRows)
private def box27702_8_gram36_right : Option (Grid 12) := box27702_8_gram36_rightRows.map Grid.ofRows
private theorem box27702_8_gram36_right_eq : splitChild? row27702Orientation.signs box27702_8_gram35_left 0 0 3 11 (-86859456768118) true = box27702_8_gram36_right := by decide +kernel

private def box27702_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram36_left.bind (run row27702Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27702_8_gram37_run0 : Option (Grid 12) := box27702_8_gram37_run0Rows.map Grid.ofRows
private theorem box27702_8_gram37_run0_eq : (box27702_8_gram36_left.bind (run row27702Orientation.signs 1 0x63b9)) = box27702_8_gram37_run0 := by decide +kernel

private theorem box27702_8_gram37_run : box27702_8_gram36_left.bind (run row27702Orientation.signs 1 0x63b9) = box27702_8_gram37_run0 :=
  box27702_8_gram37_run0_eq

private def box27702_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram37_run0 0 0 1 11 (43207166452687) false).map Grid.toRows)
private def box27702_8_gram37_left : Option (Grid 12) := box27702_8_gram37_leftRows.map Grid.ofRows
private theorem box27702_8_gram37_left_eq : splitChild? row27702Orientation.signs box27702_8_gram37_run0 0 0 1 11 (43207166452687) false = box27702_8_gram37_left := by decide +kernel

private def box27702_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram37_run0 0 0 1 11 (43207166452687) true).map Grid.toRows)
private def box27702_8_gram37_right : Option (Grid 12) := box27702_8_gram37_rightRows.map Grid.ofRows
private theorem box27702_8_gram37_right_eq : splitChild? row27702Orientation.signs box27702_8_gram37_run0 0 0 1 11 (43207166452687) true = box27702_8_gram37_right := by decide +kernel

private def box27702_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram37_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1))).map Grid.toRows)
private def box27702_8_gram38_run0 : Option (Grid 12) := box27702_8_gram38_run0Rows.map Grid.ofRows
private theorem box27702_8_gram38_run0_eq : (box27702_8_gram37_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1)) = box27702_8_gram38_run0 := by decide +kernel

private theorem box27702_8_gram38_run : box27702_8_gram37_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1) = box27702_8_gram38_run0 :=
  box27702_8_gram38_run0_eq

private def box27702_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram38_run0 0 0 3 11 (-106901681690250) false).map Grid.toRows)
private def box27702_8_gram38_left : Option (Grid 12) := box27702_8_gram38_leftRows.map Grid.ofRows
private theorem box27702_8_gram38_left_eq : splitChild? row27702Orientation.signs box27702_8_gram38_run0 0 0 3 11 (-106901681690250) false = box27702_8_gram38_left := by decide +kernel

private def box27702_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram38_run0 0 0 3 11 (-106901681690250) true).map Grid.toRows)
private def box27702_8_gram38_right : Option (Grid 12) := box27702_8_gram38_rightRows.map Grid.ofRows
private theorem box27702_8_gram38_right_eq : splitChild? row27702Orientation.signs box27702_8_gram38_run0 0 0 3 11 (-106901681690250) true = box27702_8_gram38_right := by decide +kernel

private def box27702_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram38_left.bind (run row27702Orientation.signs 32 0x42a7a4b3a28343b282b142b132b1b261b3212130321042a7a2838163613282b1b2613261213032106132326121b03210a4b361b382a38193b26332b1b26121b086b963b9a3b8619498b364b391b361b3ba539143b031))).map Grid.toRows)
private def box27702_8_gram39_run0 : Option (Grid 12) := box27702_8_gram39_run0Rows.map Grid.ofRows
private theorem box27702_8_gram39_run0_eq : (box27702_8_gram38_left.bind (run row27702Orientation.signs 32 0x42a7a4b3a28343b282b142b132b1b261b3212130321042a7a2838163613282b1b2613261213032106132326121b03210a4b361b382a38193b26332b1b26121b086b963b9a3b8619498b364b391b361b3ba539143b031)) = box27702_8_gram39_run0 := by decide +kernel

private def box27702_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram39_run0.bind (run row27702Orientation.signs 11 0x42a7a4b3a28343b282b142b132b1b261b32121303210))).map Grid.toRows)
private def box27702_8_gram39_run32 : Option (Grid 12) := box27702_8_gram39_run32Rows.map Grid.ofRows
private theorem box27702_8_gram39_run32_eq : (box27702_8_gram39_run0.bind (run row27702Orientation.signs 11 0x42a7a4b3a28343b282b142b132b1b261b32121303210)) = box27702_8_gram39_run32 := by decide +kernel

private theorem box27702_8_gram39_run : box27702_8_gram38_left.bind (run row27702Orientation.signs 43 0x42a7a4b3a28343b282b142b132b1b261b3212130321042a7a2838163613282b1b2613261213032106132326121b03210a4b361b382a38193b26332b1b26121b086b963b9a3b8619498b364b391b361b3ba539143b031) = box27702_8_gram39_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0x42a7a4b3a28343b282b142b132b1b261b3212130321042a7a2838163613282b1b2613261213032106132326121b03210a4b361b382a38193b26332b1b26121b086b963b9a3b8619498b364b391b361b3ba539143b031 box27702_8_gram39_run0_eq (box27702_8_gram39_run32_eq)

def box27702_8_gram39 : Tree 12 := .close 43 0x42a7a4b3a28343b282b142b132b1b261b3212130321042a7a2838163613282b1b2613261213032106132326121b03210a4b361b382a38193b26332b1b26121b086b963b9a3b8619498b364b391b361b3ba539143b031
private theorem box27702_8_gram39_checked : box27702_8_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram39_run (by decide +kernel)

private def box27702_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram38_right.bind (run row27702Orientation.signs 10 0x321032b992b621b3b26332b121b0b21063b9b031))).map Grid.toRows)
private def box27702_8_gram40_run0 : Option (Grid 12) := box27702_8_gram40_run0Rows.map Grid.ofRows
private theorem box27702_8_gram40_run0_eq : (box27702_8_gram38_right.bind (run row27702Orientation.signs 10 0x321032b992b621b3b26332b121b0b21063b9b031)) = box27702_8_gram40_run0 := by decide +kernel

private theorem box27702_8_gram40_run : box27702_8_gram38_right.bind (run row27702Orientation.signs 10 0x321032b992b621b3b26332b121b0b21063b9b031) = box27702_8_gram40_run0 :=
  box27702_8_gram40_run0_eq

def box27702_8_gram40 : Tree 12 := .close 10 0x321032b992b621b3b26332b121b0b21063b9b031
private theorem box27702_8_gram40_checked : box27702_8_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram40_run (by decide +kernel)

def box27702_8_gram38 : Tree 12 := .split 5 0x321021b0b031b04343b1 3 11 (-106901681690250) box27702_8_gram39 box27702_8_gram40
private theorem box27702_8_gram38_checked : box27702_8_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram38_run box27702_8_gram38_left_eq box27702_8_gram38_right_eq box27702_8_gram39_checked box27702_8_gram40_checked

private def box27702_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram37_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_8_gram41_run0 : Option (Grid 12) := box27702_8_gram41_run0Rows.map Grid.ofRows
private theorem box27702_8_gram41_run0_eq : (box27702_8_gram37_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_8_gram41_run0 := by decide +kernel

private theorem box27702_8_gram41_run : box27702_8_gram37_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_8_gram41_run0 :=
  box27702_8_gram41_run0_eq

private def box27702_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram41_run0 0 0 3 11 (-106901681690250) false).map Grid.toRows)
private def box27702_8_gram41_left : Option (Grid 12) := box27702_8_gram41_leftRows.map Grid.ofRows
private theorem box27702_8_gram41_left_eq : splitChild? row27702Orientation.signs box27702_8_gram41_run0 0 0 3 11 (-106901681690250) false = box27702_8_gram41_left := by decide +kernel

private def box27702_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram41_run0 0 0 3 11 (-106901681690250) true).map Grid.toRows)
private def box27702_8_gram41_right : Option (Grid 12) := box27702_8_gram41_rightRows.map Grid.ofRows
private theorem box27702_8_gram41_right_eq : splitChild? row27702Orientation.signs box27702_8_gram41_run0 0 0 3 11 (-106901681690250) true = box27702_8_gram41_right := by decide +kernel

private def box27702_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram41_left.bind (run row27702Orientation.signs 9 0x61b3b041403163b9a9b8a3b898b3ba5343b1))).map Grid.toRows)
private def box27702_8_gram42_run0 : Option (Grid 12) := box27702_8_gram42_run0Rows.map Grid.ofRows
private theorem box27702_8_gram42_run0_eq : (box27702_8_gram41_left.bind (run row27702Orientation.signs 9 0x61b3b041403163b9a9b8a3b898b3ba5343b1)) = box27702_8_gram42_run0 := by decide +kernel

private theorem box27702_8_gram42_run : box27702_8_gram41_left.bind (run row27702Orientation.signs 9 0x61b3b041403163b9a9b8a3b898b3ba5343b1) = box27702_8_gram42_run0 :=
  box27702_8_gram42_run0_eq

private def box27702_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram42_run0 0 0 1 11 (53695232479984) false).map Grid.toRows)
private def box27702_8_gram42_left : Option (Grid 12) := box27702_8_gram42_leftRows.map Grid.ofRows
private theorem box27702_8_gram42_left_eq : splitChild? row27702Orientation.signs box27702_8_gram42_run0 0 0 1 11 (53695232479984) false = box27702_8_gram42_left := by decide +kernel

private def box27702_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram42_run0 0 0 1 11 (53695232479984) true).map Grid.toRows)
private def box27702_8_gram42_right : Option (Grid 12) := box27702_8_gram42_rightRows.map Grid.ofRows
private theorem box27702_8_gram42_right_eq : splitChild? row27702Orientation.signs box27702_8_gram42_run0 0 0 1 11 (53695232479984) true = box27702_8_gram42_right := by decide +kernel

private def box27702_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram42_left.bind (run row27702Orientation.signs 32 0xa972974242b1924192312130321042a792b6a25352b142b1b261326152b021b0321061b3b263613232b1b26121b0321061b991b3b26121b091b86184a4b364b3849384b143b150b1b031))).map Grid.toRows)
private def box27702_8_gram43_run0 : Option (Grid 12) := box27702_8_gram43_run0Rows.map Grid.ofRows
private theorem box27702_8_gram43_run0_eq : (box27702_8_gram42_left.bind (run row27702Orientation.signs 32 0xa972974242b1924192312130321042a792b6a25352b142b1b261326152b021b0321061b3b263613232b1b26121b0321061b991b3b26121b091b86184a4b364b3849384b143b150b1b031)) = box27702_8_gram43_run0 := by decide +kernel

private def box27702_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram43_run0.bind (run row27702Orientation.signs 5 0xa972974242b192419231))).map Grid.toRows)
private def box27702_8_gram43_run32 : Option (Grid 12) := box27702_8_gram43_run32Rows.map Grid.ofRows
private theorem box27702_8_gram43_run32_eq : (box27702_8_gram43_run0.bind (run row27702Orientation.signs 5 0xa972974242b192419231)) = box27702_8_gram43_run32 := by decide +kernel

private theorem box27702_8_gram43_run : box27702_8_gram42_left.bind (run row27702Orientation.signs 37 0xa972974242b1924192312130321042a792b6a25352b142b1b261326152b021b0321061b3b263613232b1b26121b0321061b991b3b26121b091b86184a4b364b3849384b143b150b1b031) = box27702_8_gram43_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xa972974242b1924192312130321042a792b6a25352b142b1b261326152b021b0321061b3b263613232b1b26121b0321061b991b3b26121b091b86184a4b364b3849384b143b150b1b031 box27702_8_gram43_run0_eq (box27702_8_gram43_run32_eq)

def box27702_8_gram43 : Tree 12 := .close 37 0xa972974242b1924192312130321042a792b6a25352b142b1b261326152b021b0321061b3b263613232b1b26121b0321061b991b3b26121b091b86184a4b364b3849384b143b150b1b031
private theorem box27702_8_gram43_checked : box27702_8_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram43_run (by decide +kernel)

private def box27702_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram42_right.bind (run row27702Orientation.signs 32 0xa9729742a2b142b1b2419241b42142b021b0b24042a792b6a253a2b152b121b03210a9b8a4b8a1b5ba85b26385b152b021b0321081938563b26365b1b26121b0321061b991b3b261403121b091b8618464b381b361b3849384b143b150b1b031))).map Grid.toRows)
private def box27702_8_gram44_run0 : Option (Grid 12) := box27702_8_gram44_run0Rows.map Grid.ofRows
private theorem box27702_8_gram44_run0_eq : (box27702_8_gram42_right.bind (run row27702Orientation.signs 32 0xa9729742a2b142b1b2419241b42142b021b0b24042a792b6a253a2b152b121b03210a9b8a4b8a1b5ba85b26385b152b021b0321081938563b26365b1b26121b0321061b991b3b261403121b091b8618464b381b361b3849384b143b150b1b031)) = box27702_8_gram44_run0 := by decide +kernel

private def box27702_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram44_run0.bind (run row27702Orientation.signs 16 0xa9729742a2b142b1b2419241b42142b021b0b24042a792b6a253a2b152b121b0))).map Grid.toRows)
private def box27702_8_gram44_run32 : Option (Grid 12) := box27702_8_gram44_run32Rows.map Grid.ofRows
private theorem box27702_8_gram44_run32_eq : (box27702_8_gram44_run0.bind (run row27702Orientation.signs 16 0xa9729742a2b142b1b2419241b42142b021b0b24042a792b6a253a2b152b121b0)) = box27702_8_gram44_run32 := by decide +kernel

private theorem box27702_8_gram44_run : box27702_8_gram42_right.bind (run row27702Orientation.signs 48 0xa9729742a2b142b1b2419241b42142b021b0b24042a792b6a253a2b152b121b03210a9b8a4b8a1b5ba85b26385b152b021b0321081938563b26365b1b26121b0321061b991b3b261403121b091b8618464b381b361b3849384b143b150b1b031) = box27702_8_gram44_run32 :=
  run_from_eq row27702Orientation.signs 32 16 0xa9729742a2b142b1b2419241b42142b021b0b24042a792b6a253a2b152b121b03210a9b8a4b8a1b5ba85b26385b152b021b0321081938563b26365b1b26121b0321061b991b3b261403121b091b8618464b381b361b3849384b143b150b1b031 box27702_8_gram44_run0_eq (box27702_8_gram44_run32_eq)

def box27702_8_gram44 : Tree 12 := .close 48 0xa9729742a2b142b1b2419241b42142b021b0b24042a792b6a253a2b152b121b03210a9b8a4b8a1b5ba85b26385b152b021b0321081938563b26365b1b26121b0321061b991b3b261403121b091b8618464b381b361b3849384b143b150b1b031
private theorem box27702_8_gram44_checked : box27702_8_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram44_run (by decide +kernel)

def box27702_8_gram42 : Tree 12 := .split 9 0x61b3b041403163b9a9b8a3b898b3ba5343b1 1 11 (53695232479984) box27702_8_gram43 box27702_8_gram44
private theorem box27702_8_gram42_checked : box27702_8_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram42_run box27702_8_gram42_left_eq box27702_8_gram42_right_eq box27702_8_gram43_checked box27702_8_gram44_checked

private def box27702_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram41_right.bind (run row27702Orientation.signs 22 0xb261b231213032102163b132613232b1b261321021636132321021633261321061b321b063b961b565b3b031))).map Grid.toRows)
private def box27702_8_gram45_run0 : Option (Grid 12) := box27702_8_gram45_run0Rows.map Grid.ofRows
private theorem box27702_8_gram45_run0_eq : (box27702_8_gram41_right.bind (run row27702Orientation.signs 22 0xb261b231213032102163b132613232b1b261321021636132321021633261321061b321b063b961b565b3b031)) = box27702_8_gram45_run0 := by decide +kernel

private theorem box27702_8_gram45_run : box27702_8_gram41_right.bind (run row27702Orientation.signs 22 0xb261b231213032102163b132613232b1b261321021636132321021633261321061b321b063b961b565b3b031) = box27702_8_gram45_run0 :=
  box27702_8_gram45_run0_eq

def box27702_8_gram45 : Tree 12 := .close 22 0xb261b231213032102163b132613232b1b261321021636132321021633261321061b321b063b961b565b3b031
private theorem box27702_8_gram45_checked : box27702_8_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram45_run (by decide +kernel)

def box27702_8_gram41 : Tree 12 := .split 1 0xb041 3 11 (-106901681690250) box27702_8_gram42 box27702_8_gram45
private theorem box27702_8_gram41_checked : box27702_8_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram41_run box27702_8_gram41_left_eq box27702_8_gram41_right_eq box27702_8_gram42_checked box27702_8_gram45_checked

def box27702_8_gram37 : Tree 12 := .split 1 0x63b9 1 11 (43207166452687) box27702_8_gram38 box27702_8_gram41
private theorem box27702_8_gram37_checked : box27702_8_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram37_run box27702_8_gram37_left_eq box27702_8_gram37_right_eq box27702_8_gram38_checked box27702_8_gram41_checked

private def box27702_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram36_right.bind (run row27702Orientation.signs 32 0xb261b2312130321032b6b1632163613232b1b261b2312130321063b9b38661b332b1b2612130321086b932b6619498b364b321b0b21063b9b386b0949143b031403143b963b8b04343b1))).map Grid.toRows)
private def box27702_8_gram46_run0 : Option (Grid 12) := box27702_8_gram46_run0Rows.map Grid.ofRows
private theorem box27702_8_gram46_run0_eq : (box27702_8_gram36_right.bind (run row27702Orientation.signs 32 0xb261b2312130321032b6b1632163613232b1b261b2312130321063b9b38661b332b1b2612130321086b932b6619498b364b321b0b21063b9b386b0949143b031403143b963b8b04343b1)) = box27702_8_gram46_run0 := by decide +kernel

private def box27702_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram46_run0.bind (run row27702Orientation.signs 5 0xb261b2312130321032b6))).map Grid.toRows)
private def box27702_8_gram46_run32 : Option (Grid 12) := box27702_8_gram46_run32Rows.map Grid.ofRows
private theorem box27702_8_gram46_run32_eq : (box27702_8_gram46_run0.bind (run row27702Orientation.signs 5 0xb261b2312130321032b6)) = box27702_8_gram46_run32 := by decide +kernel

private theorem box27702_8_gram46_run : box27702_8_gram36_right.bind (run row27702Orientation.signs 37 0xb261b2312130321032b6b1632163613232b1b261b2312130321063b9b38661b332b1b2612130321086b932b6619498b364b321b0b21063b9b386b0949143b031403143b963b8b04343b1) = box27702_8_gram46_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xb261b2312130321032b6b1632163613232b1b261b2312130321063b9b38661b332b1b2612130321086b932b6619498b364b321b0b21063b9b386b0949143b031403143b963b8b04343b1 box27702_8_gram46_run0_eq (box27702_8_gram46_run32_eq)

def box27702_8_gram46 : Tree 12 := .close 37 0xb261b2312130321032b6b1632163613232b1b261b2312130321063b9b38661b332b1b2612130321086b932b6619498b364b321b0b21063b9b386b0949143b031403143b963b8b04343b1
private theorem box27702_8_gram46_checked : box27702_8_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram46_run (by decide +kernel)

def box27702_8_gram36 : Tree 12 := .split 0 0x0 3 11 (-86859456768118) box27702_8_gram37 box27702_8_gram46
theorem box27702_8_gram36_checked : box27702_8_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram36_run box27702_8_gram36_left_eq box27702_8_gram36_right_eq box27702_8_gram37_checked box27702_8_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
