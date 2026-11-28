module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

/-! # Gram checks for row 30664 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30664_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram4_right.bind (run row30664Orientation.signs 9 0x63a9a6b5b4927092b3a998b697b692b6b596))).map Grid.toRows)
private def box30664_12_gram42_run0 : Option (Grid 12) := box30664_12_gram42_run0Rows.map Grid.ofRows
private theorem box30664_12_gram42_run0_eq : (box30664_12_gram4_right.bind (run row30664Orientation.signs 9 0x63a9a6b5b4927092b3a998b697b692b6b596)) = box30664_12_gram42_run0 := by decide +kernel

private theorem box30664_12_gram42_run : box30664_12_gram4_right.bind (run row30664Orientation.signs 9 0x63a9a6b5b4927092b3a998b697b692b6b596) = box30664_12_gram42_run0 :=
  box30664_12_gram42_run0_eq

private def box30664_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram42_run0 0 0 6 7 (97309804089540) false).map Grid.toRows)
private def box30664_12_gram42_left : Option (Grid 12) := box30664_12_gram42_leftRows.map Grid.ofRows
private theorem box30664_12_gram42_left_eq : splitChild? row30664Orientation.signs box30664_12_gram42_run0 0 0 6 7 (97309804089540) false = box30664_12_gram42_left := by decide +kernel

private def box30664_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram42_run0 0 0 6 7 (97309804089540) true).map Grid.toRows)
private def box30664_12_gram42_right : Option (Grid 12) := box30664_12_gram42_rightRows.map Grid.ofRows
private theorem box30664_12_gram42_right_eq : splitChild? row30664Orientation.signs box30664_12_gram42_run0 0 0 6 7 (97309804089540) true = box30664_12_gram42_right := by decide +kernel

private def box30664_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram42_left.bind (run row30664Orientation.signs 1 0x73b6))).map Grid.toRows)
private def box30664_12_gram43_run0 : Option (Grid 12) := box30664_12_gram43_run0Rows.map Grid.ofRows
private theorem box30664_12_gram43_run0_eq : (box30664_12_gram42_left.bind (run row30664Orientation.signs 1 0x73b6)) = box30664_12_gram43_run0 := by decide +kernel

private theorem box30664_12_gram43_run : box30664_12_gram42_left.bind (run row30664Orientation.signs 1 0x73b6) = box30664_12_gram43_run0 :=
  box30664_12_gram43_run0_eq

private def box30664_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram43_run0 0 0 9 11 (-150625931041290) false).map Grid.toRows)
private def box30664_12_gram43_left : Option (Grid 12) := box30664_12_gram43_leftRows.map Grid.ofRows
private theorem box30664_12_gram43_left_eq : splitChild? row30664Orientation.signs box30664_12_gram43_run0 0 0 9 11 (-150625931041290) false = box30664_12_gram43_left := by decide +kernel

private def box30664_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram43_run0 0 0 9 11 (-150625931041290) true).map Grid.toRows)
private def box30664_12_gram43_right : Option (Grid 12) := box30664_12_gram43_rightRows.map Grid.ofRows
private theorem box30664_12_gram43_right_eq : splitChild? row30664Orientation.signs box30664_12_gram43_run0 0 0 9 11 (-150625931041290) true = box30664_12_gram43_right := by decide +kernel

private def box30664_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram43_left.bind (run row30664Orientation.signs 11 0x869563a998b5a6b5b8a594baa6b9a5b9b3a9b596b192))).map Grid.toRows)
private def box30664_12_gram44_run0 : Option (Grid 12) := box30664_12_gram44_run0Rows.map Grid.ofRows
private theorem box30664_12_gram44_run0_eq : (box30664_12_gram43_left.bind (run row30664Orientation.signs 11 0x869563a998b5a6b5b8a594baa6b9a5b9b3a9b596b192)) = box30664_12_gram44_run0 := by decide +kernel

private theorem box30664_12_gram44_run : box30664_12_gram43_left.bind (run row30664Orientation.signs 11 0x869563a998b5a6b5b8a594baa6b9a5b9b3a9b596b192) = box30664_12_gram44_run0 :=
  box30664_12_gram44_run0_eq

private def box30664_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram44_run0 0 0 6 7 (86070898733550) false).map Grid.toRows)
private def box30664_12_gram44_left : Option (Grid 12) := box30664_12_gram44_leftRows.map Grid.ofRows
private theorem box30664_12_gram44_left_eq : splitChild? row30664Orientation.signs box30664_12_gram44_run0 0 0 6 7 (86070898733550) false = box30664_12_gram44_left := by decide +kernel

private def box30664_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram44_run0 0 0 6 7 (86070898733550) true).map Grid.toRows)
private def box30664_12_gram44_right : Option (Grid 12) := box30664_12_gram44_rightRows.map Grid.ofRows
private theorem box30664_12_gram44_right_eq : splitChild? row30664Orientation.signs box30664_12_gram44_run0 0 0 6 7 (86070898733550) true = box30664_12_gram44_right := by decide +kernel

private def box30664_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram44_left.bind (run row30664Orientation.signs 32 0x7321213031203210328731b571942194b1739173b15291522190312053b852a882b77386b8768276869571942194a89397839873b1739073709297b673b6a2b692b682b652b632b67386b276))).map Grid.toRows)
private def box30664_12_gram45_run0 : Option (Grid 12) := box30664_12_gram45_run0Rows.map Grid.ofRows
private theorem box30664_12_gram45_run0_eq : (box30664_12_gram44_left.bind (run row30664Orientation.signs 32 0x7321213031203210328731b571942194b1739173b15291522190312053b852a882b77386b8768276869571942194a89397839873b1739073709297b673b6a2b692b682b652b632b67386b276)) = box30664_12_gram45_run0 := by decide +kernel

private def box30664_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram45_run0.bind (run row30664Orientation.signs 6 0x7321213031203210328731b5))).map Grid.toRows)
private def box30664_12_gram45_run32 : Option (Grid 12) := box30664_12_gram45_run32Rows.map Grid.ofRows
private theorem box30664_12_gram45_run32_eq : (box30664_12_gram45_run0.bind (run row30664Orientation.signs 6 0x7321213031203210328731b5)) = box30664_12_gram45_run32 := by decide +kernel

private theorem box30664_12_gram45_run : box30664_12_gram44_left.bind (run row30664Orientation.signs 38 0x7321213031203210328731b571942194b1739173b15291522190312053b852a882b77386b8768276869571942194a89397839873b1739073709297b673b6a2b692b682b652b632b67386b276) = box30664_12_gram45_run32 :=
  run_from_eq row30664Orientation.signs 32 6 0x7321213031203210328731b571942194b1739173b15291522190312053b852a882b77386b8768276869571942194a89397839873b1739073709297b673b6a2b692b682b652b632b67386b276 box30664_12_gram45_run0_eq (box30664_12_gram45_run32_eq)

def box30664_12_gram45 : Tree 12 := .close 38 0x7321213031203210328731b571942194b1739173b15291522190312053b852a882b77386b8768276869571942194a89397839873b1739073709297b673b6a2b692b682b652b632b67386b276
private theorem box30664_12_gram45_checked : box30664_12_gram45.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram45_run (by decide +kernel)

private def box30664_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram44_right.bind (run row30664Orientation.signs 31 0xb18781b5b17481b371b3b153b14343915341312054baa5b853b832b6b496b876b3768695719421949783987364b742b76497439797b673b692b67386b276))).map Grid.toRows)
private def box30664_12_gram46_run0 : Option (Grid 12) := box30664_12_gram46_run0Rows.map Grid.ofRows
private theorem box30664_12_gram46_run0_eq : (box30664_12_gram44_right.bind (run row30664Orientation.signs 31 0xb18781b5b17481b371b3b153b14343915341312054baa5b853b832b6b496b876b3768695719421949783987364b742b76497439797b673b692b67386b276)) = box30664_12_gram46_run0 := by decide +kernel

private theorem box30664_12_gram46_run : box30664_12_gram44_right.bind (run row30664Orientation.signs 31 0xb18781b5b17481b371b3b153b14343915341312054baa5b853b832b6b496b876b3768695719421949783987364b742b76497439797b673b692b67386b276) = box30664_12_gram46_run0 :=
  box30664_12_gram46_run0_eq

def box30664_12_gram46 : Tree 12 := .close 31 0xb18781b5b17481b371b3b153b14343915341312054baa5b853b832b6b496b876b3768695719421949783987364b742b76497439797b673b692b67386b276
private theorem box30664_12_gram46_checked : box30664_12_gram46.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram46_run (by decide +kernel)

def box30664_12_gram44 : Tree 12 := .split 11 0x869563a998b5a6b5b8a594baa6b9a5b9b3a9b596b192 6 7 (86070898733550) box30664_12_gram45 box30664_12_gram46
private theorem box30664_12_gram44_checked : box30664_12_gram44.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram44_run box30664_12_gram44_left_eq box30664_12_gram44_right_eq box30664_12_gram45_checked box30664_12_gram46_checked

private def box30664_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram43_right.bind (run row30664Orientation.signs 18 0x93bab38773b67386b876869576b363a973b6738698b5b8a5869598b3a6b9a5b9b3a9b596))).map Grid.toRows)
private def box30664_12_gram47_run0 : Option (Grid 12) := box30664_12_gram47_run0Rows.map Grid.ofRows
private theorem box30664_12_gram47_run0_eq : (box30664_12_gram43_right.bind (run row30664Orientation.signs 18 0x93bab38773b67386b876869576b363a973b6738698b5b8a5869598b3a6b9a5b9b3a9b596)) = box30664_12_gram47_run0 := by decide +kernel

private theorem box30664_12_gram47_run : box30664_12_gram43_right.bind (run row30664Orientation.signs 18 0x93bab38773b67386b876869576b363a973b6738698b5b8a5869598b3a6b9a5b9b3a9b596) = box30664_12_gram47_run0 :=
  box30664_12_gram47_run0_eq

def box30664_12_gram47 : Tree 12 := .close 18 0x93bab38773b67386b876869576b363a973b6738698b5b8a5869598b3a6b9a5b9b3a9b596
private theorem box30664_12_gram47_checked : box30664_12_gram47.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram47_run (by decide +kernel)

def box30664_12_gram43 : Tree 12 := .split 1 0x73b6 9 11 (-150625931041290) box30664_12_gram44 box30664_12_gram47
private theorem box30664_12_gram43_checked : box30664_12_gram43.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram43_run box30664_12_gram43_left_eq box30664_12_gram43_right_eq box30664_12_gram44_checked box30664_12_gram47_checked

private def box30664_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram42_right.bind (run row30664Orientation.signs 15 0x521050415496409294ba64974376b072219064b742b797b673b692b6b276))).map Grid.toRows)
private def box30664_12_gram48_run0 : Option (Grid 12) := box30664_12_gram48_run0Rows.map Grid.ofRows
private theorem box30664_12_gram48_run0_eq : (box30664_12_gram42_right.bind (run row30664Orientation.signs 15 0x521050415496409294ba64974376b072219064b742b797b673b692b6b276)) = box30664_12_gram48_run0 := by decide +kernel

private theorem box30664_12_gram48_run : box30664_12_gram42_right.bind (run row30664Orientation.signs 15 0x521050415496409294ba64974376b072219064b742b797b673b692b6b276) = box30664_12_gram48_run0 :=
  box30664_12_gram48_run0_eq

private def box30664_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram48_run0 0 0 9 11 (-150625931041290) false).map Grid.toRows)
private def box30664_12_gram48_left : Option (Grid 12) := box30664_12_gram48_leftRows.map Grid.ofRows
private theorem box30664_12_gram48_left_eq : splitChild? row30664Orientation.signs box30664_12_gram48_run0 0 0 9 11 (-150625931041290) false = box30664_12_gram48_left := by decide +kernel

private def box30664_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram48_run0 0 0 9 11 (-150625931041290) true).map Grid.toRows)
private def box30664_12_gram48_right : Option (Grid 12) := box30664_12_gram48_rightRows.map Grid.ofRows
private theorem box30664_12_gram48_right_eq : splitChild? row30664Orientation.signs box30664_12_gram48_run0 0 0 9 11 (-150625931041290) true = box30664_12_gram48_right := by decide +kernel

private def box30664_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram48_left.bind (run row30664Orientation.signs 32 0x90858093985390439052439140515341504143905290312032b6219454925092409291529052439150415290312063a932a9a2b6529698b5a6b580b5b095a2942194b092509240924091504194ba54baa6b9a5b953b992b652b6b596))).map Grid.toRows)
private def box30664_12_gram49_run0 : Option (Grid 12) := box30664_12_gram49_run0Rows.map Grid.ofRows
private theorem box30664_12_gram49_run0_eq : (box30664_12_gram48_left.bind (run row30664Orientation.signs 32 0x90858093985390439052439140515341504143905290312032b6219454925092409291529052439150415290312063a932a9a2b6529698b5a6b580b5b095a2942194b092509240924091504194ba54baa6b9a5b953b992b652b6b596)) = box30664_12_gram49_run0 := by decide +kernel

private def box30664_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram49_run0.bind (run row30664Orientation.signs 14 0x90858093985390439052439140515341504143905290312032b62194))).map Grid.toRows)
private def box30664_12_gram49_run32 : Option (Grid 12) := box30664_12_gram49_run32Rows.map Grid.ofRows
private theorem box30664_12_gram49_run32_eq : (box30664_12_gram49_run0.bind (run row30664Orientation.signs 14 0x90858093985390439052439140515341504143905290312032b62194)) = box30664_12_gram49_run32 := by decide +kernel

private theorem box30664_12_gram49_run : box30664_12_gram48_left.bind (run row30664Orientation.signs 46 0x90858093985390439052439140515341504143905290312032b6219454925092409291529052439150415290312063a932a9a2b6529698b5a6b580b5b095a2942194b092509240924091504194ba54baa6b9a5b953b992b652b6b596) = box30664_12_gram49_run32 :=
  run_from_eq row30664Orientation.signs 32 14 0x90858093985390439052439140515341504143905290312032b6219454925092409291529052439150415290312063a932a9a2b6529698b5a6b580b5b095a2942194b092509240924091504194ba54baa6b9a5b953b992b652b6b596 box30664_12_gram49_run0_eq (box30664_12_gram49_run32_eq)

def box30664_12_gram49 : Tree 12 := .close 46 0x90858093985390439052439140515341504143905290312032b6219454925092409291529052439150415290312063a932a9a2b6529698b5a6b580b5b095a2942194b092509240924091504194ba54baa6b9a5b953b992b652b6b596
private theorem box30664_12_gram49_checked : box30664_12_gram49.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram49_run (by decide +kernel)

private def box30664_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram48_right.bind (run row30664Orientation.signs 13 0xb053b092504153b054baa5b953b950b9b3a992b6b596b095b092))).map Grid.toRows)
private def box30664_12_gram50_run0 : Option (Grid 12) := box30664_12_gram50_run0Rows.map Grid.ofRows
private theorem box30664_12_gram50_run0_eq : (box30664_12_gram48_right.bind (run row30664Orientation.signs 13 0xb053b092504153b054baa5b953b950b9b3a992b6b596b095b092)) = box30664_12_gram50_run0 := by decide +kernel

private theorem box30664_12_gram50_run : box30664_12_gram48_right.bind (run row30664Orientation.signs 13 0xb053b092504153b054baa5b953b950b9b3a992b6b596b095b092) = box30664_12_gram50_run0 :=
  box30664_12_gram50_run0_eq

def box30664_12_gram50 : Tree 12 := .close 13 0xb053b092504153b054baa5b953b950b9b3a992b6b596b095b092
private theorem box30664_12_gram50_checked : box30664_12_gram50.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram50_run (by decide +kernel)

def box30664_12_gram48 : Tree 12 := .split 15 0x521050415496409294ba64974376b072219064b742b797b673b692b6b276 9 11 (-150625931041290) box30664_12_gram49 box30664_12_gram50
private theorem box30664_12_gram48_checked : box30664_12_gram48.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram48_run box30664_12_gram48_left_eq box30664_12_gram48_right_eq box30664_12_gram49_checked box30664_12_gram50_checked

def box30664_12_gram42 : Tree 12 := .split 9 0x63a9a6b5b4927092b3a998b697b692b6b596 6 7 (97309804089540) box30664_12_gram43 box30664_12_gram48
theorem box30664_12_gram42_checked : box30664_12_gram42.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram42_run box30664_12_gram42_left_eq box30664_12_gram42_right_eq box30664_12_gram43_checked box30664_12_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
