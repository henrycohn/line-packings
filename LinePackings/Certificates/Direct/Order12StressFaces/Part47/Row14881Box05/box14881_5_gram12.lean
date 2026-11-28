module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box05.Bounds

/-! # Gram checks for row 14881 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_5_gram12_run : box14881_5_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram0_right

private def box14881_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram0_right 0 0 3 11 (-104532597495215) false).map Grid.toRows)
private def box14881_5_gram12_left : Option (Grid 12) := box14881_5_gram12_leftRows.map Grid.ofRows
private theorem box14881_5_gram12_left_eq : splitChild? row14881Orientation.signs box14881_5_gram0_right 0 0 3 11 (-104532597495215) false = box14881_5_gram12_left := by decide +kernel

private def box14881_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram0_right 0 0 3 11 (-104532597495215) true).map Grid.toRows)
private def box14881_5_gram12_right : Option (Grid 12) := box14881_5_gram12_rightRows.map Grid.ofRows
private theorem box14881_5_gram12_right_eq : splitChild? row14881Orientation.signs box14881_5_gram0_right 0 0 3 11 (-104532597495215) true = box14881_5_gram12_right := by decide +kernel

private def box14881_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram12_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_5_gram13_run0 : Option (Grid 12) := box14881_5_gram13_run0Rows.map Grid.ofRows
private theorem box14881_5_gram13_run0_eq : (box14881_5_gram12_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_5_gram13_run0 := by decide +kernel

private theorem box14881_5_gram13_run : box14881_5_gram12_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_5_gram13_run0 :=
  box14881_5_gram13_run0_eq

def box14881_5_gram13 : Tree 12 := .close 1 0xb031
private theorem box14881_5_gram13_checked : box14881_5_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram13_run (by decide +kernel)

private theorem box14881_5_gram14_run : box14881_5_gram12_right.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram12_right :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram12_right

private def box14881_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram12_right 0 0 1 11 (142701266610623) false).map Grid.toRows)
private def box14881_5_gram14_left : Option (Grid 12) := box14881_5_gram14_leftRows.map Grid.ofRows
private theorem box14881_5_gram14_left_eq : splitChild? row14881Orientation.signs box14881_5_gram12_right 0 0 1 11 (142701266610623) false = box14881_5_gram14_left := by decide +kernel

private def box14881_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram12_right 0 0 1 11 (142701266610623) true).map Grid.toRows)
private def box14881_5_gram14_right : Option (Grid 12) := box14881_5_gram14_rightRows.map Grid.ofRows
private theorem box14881_5_gram14_right_eq : splitChild? row14881Orientation.signs box14881_5_gram12_right 0 0 1 11 (142701266610623) true = box14881_5_gram14_right := by decide +kernel

private theorem box14881_5_gram15_run : box14881_5_gram14_left.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram14_left :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram14_left

private def box14881_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram14_left 0 0 3 11 (-77334322409575) false).map Grid.toRows)
private def box14881_5_gram15_left : Option (Grid 12) := box14881_5_gram15_leftRows.map Grid.ofRows
private theorem box14881_5_gram15_left_eq : splitChild? row14881Orientation.signs box14881_5_gram14_left 0 0 3 11 (-77334322409575) false = box14881_5_gram15_left := by decide +kernel

private def box14881_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram14_left 0 0 3 11 (-77334322409575) true).map Grid.toRows)
private def box14881_5_gram15_right : Option (Grid 12) := box14881_5_gram15_rightRows.map Grid.ofRows
private theorem box14881_5_gram15_right_eq : splitChild? row14881Orientation.signs box14881_5_gram14_left 0 0 3 11 (-77334322409575) true = box14881_5_gram15_right := by decide +kernel

private theorem box14881_5_gram16_run : box14881_5_gram15_left.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram15_left :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram15_left

private def box14881_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram15_left 0 0 1 11 (125136666360585) false).map Grid.toRows)
private def box14881_5_gram16_left : Option (Grid 12) := box14881_5_gram16_leftRows.map Grid.ofRows
private theorem box14881_5_gram16_left_eq : splitChild? row14881Orientation.signs box14881_5_gram15_left 0 0 1 11 (125136666360585) false = box14881_5_gram16_left := by decide +kernel

private def box14881_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram15_left 0 0 1 11 (125136666360585) true).map Grid.toRows)
private def box14881_5_gram16_right : Option (Grid 12) := box14881_5_gram16_rightRows.map Grid.ofRows
private theorem box14881_5_gram16_right_eq : splitChild? row14881Orientation.signs box14881_5_gram15_left 0 0 1 11 (125136666360585) true = box14881_5_gram16_right := by decide +kernel

private theorem box14881_5_gram17_run : box14881_5_gram16_left.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram16_left :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram16_left

private def box14881_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram16_left 0 0 3 11 (-90933459952395) false).map Grid.toRows)
private def box14881_5_gram17_left : Option (Grid 12) := box14881_5_gram17_leftRows.map Grid.ofRows
private theorem box14881_5_gram17_left_eq : splitChild? row14881Orientation.signs box14881_5_gram16_left 0 0 3 11 (-90933459952395) false = box14881_5_gram17_left := by decide +kernel

private def box14881_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram16_left 0 0 3 11 (-90933459952395) true).map Grid.toRows)
private def box14881_5_gram17_right : Option (Grid 12) := box14881_5_gram17_rightRows.map Grid.ofRows
private theorem box14881_5_gram17_right_eq : splitChild? row14881Orientation.signs box14881_5_gram16_left 0 0 3 11 (-90933459952395) true = box14881_5_gram17_right := by decide +kernel

private def box14881_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram17_left.bind (run row14881Orientation.signs 32 0x408194b084b04081a04184b042b094803210a19490b3b0527481408194b084b0948021508193519391735073b052408184b095b375b351b3709397838073507375b853b8a598928587b395b3b093b983b073))).map Grid.toRows)
private def box14881_5_gram18_run0 : Option (Grid 12) := box14881_5_gram18_run0Rows.map Grid.ofRows
private theorem box14881_5_gram18_run0_eq : (box14881_5_gram17_left.bind (run row14881Orientation.signs 32 0x408194b084b04081a04184b042b094803210a19490b3b0527481408194b084b0948021508193519391735073b052408184b095b375b351b3709397838073507375b853b8a598928587b395b3b093b983b073)) = box14881_5_gram18_run0 := by decide +kernel

private def box14881_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram18_run0.bind (run row14881Orientation.signs 9 0x408194b084b04081a04184b042b094803210))).map Grid.toRows)
private def box14881_5_gram18_run32 : Option (Grid 12) := box14881_5_gram18_run32Rows.map Grid.ofRows
private theorem box14881_5_gram18_run32_eq : (box14881_5_gram18_run0.bind (run row14881Orientation.signs 9 0x408194b084b04081a04184b042b094803210)) = box14881_5_gram18_run32 := by decide +kernel

private theorem box14881_5_gram18_run : box14881_5_gram17_left.bind (run row14881Orientation.signs 41 0x408194b084b04081a04184b042b094803210a19490b3b0527481408194b084b0948021508193519391735073b052408184b095b375b351b3709397838073507375b853b8a598928587b395b3b093b983b073) = box14881_5_gram18_run32 :=
  run_from_eq row14881Orientation.signs 32 9 0x408194b084b04081a04184b042b094803210a19490b3b0527481408194b084b0948021508193519391735073b052408184b095b375b351b3709397838073507375b853b8a598928587b395b3b093b983b073 box14881_5_gram18_run0_eq (box14881_5_gram18_run32_eq)

private def box14881_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram18_run32 0 0 1 11 (116354366235566) false).map Grid.toRows)
private def box14881_5_gram18_left : Option (Grid 12) := box14881_5_gram18_leftRows.map Grid.ofRows
private theorem box14881_5_gram18_left_eq : splitChild? row14881Orientation.signs box14881_5_gram18_run32 0 0 1 11 (116354366235566) false = box14881_5_gram18_left := by decide +kernel

private def box14881_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram18_run32 0 0 1 11 (116354366235566) true).map Grid.toRows)
private def box14881_5_gram18_right : Option (Grid 12) := box14881_5_gram18_rightRows.map Grid.ofRows
private theorem box14881_5_gram18_right_eq : splitChild? row14881Orientation.signs box14881_5_gram18_run32 0 0 1 11 (116354366235566) true = box14881_5_gram18_right := by decide +kernel

private def box14881_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram18_left.bind (run row14881Orientation.signs 3 0x54b151b874b1))).map Grid.toRows)
private def box14881_5_gram19_run0 : Option (Grid 12) := box14881_5_gram19_run0Rows.map Grid.ofRows
private theorem box14881_5_gram19_run0_eq : (box14881_5_gram18_left.bind (run row14881Orientation.signs 3 0x54b151b874b1)) = box14881_5_gram19_run0 := by decide +kernel

private theorem box14881_5_gram19_run : box14881_5_gram18_left.bind (run row14881Orientation.signs 3 0x54b151b874b1) = box14881_5_gram19_run0 :=
  box14881_5_gram19_run0_eq

private def box14881_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram19_run0 0 0 3 11 (-97733028723805) false).map Grid.toRows)
private def box14881_5_gram19_left : Option (Grid 12) := box14881_5_gram19_leftRows.map Grid.ofRows
private theorem box14881_5_gram19_left_eq : splitChild? row14881Orientation.signs box14881_5_gram19_run0 0 0 3 11 (-97733028723805) false = box14881_5_gram19_left := by decide +kernel

private def box14881_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram19_run0 0 0 3 11 (-97733028723805) true).map Grid.toRows)
private def box14881_5_gram19_right : Option (Grid 12) := box14881_5_gram19_rightRows.map Grid.ofRows
private theorem box14881_5_gram19_right_eq : splitChild? row14881Orientation.signs box14881_5_gram19_run0 0 0 3 11 (-97733028723805) true = box14881_5_gram19_right := by decide +kernel

private def box14881_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram19_left.bind (run row14881Orientation.signs 18 0xa276a795a295729595b375b39783a54392b0b25053b8a39487b354b392b350b243b1b031))).map Grid.toRows)
private def box14881_5_gram20_run0 : Option (Grid 12) := box14881_5_gram20_run0Rows.map Grid.ofRows
private theorem box14881_5_gram20_run0_eq : (box14881_5_gram19_left.bind (run row14881Orientation.signs 18 0xa276a795a295729595b375b39783a54392b0b25053b8a39487b354b392b350b243b1b031)) = box14881_5_gram20_run0 := by decide +kernel

private theorem box14881_5_gram20_run : box14881_5_gram19_left.bind (run row14881Orientation.signs 18 0xa276a795a295729595b375b39783a54392b0b25053b8a39487b354b392b350b243b1b031) = box14881_5_gram20_run0 :=
  box14881_5_gram20_run0_eq

def box14881_5_gram20 : Tree 12 := .close 18 0xa276a795a295729595b375b39783a54392b0b25053b8a39487b354b392b350b243b1b031
private theorem box14881_5_gram20_checked : box14881_5_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram20_run (by decide +kernel)

private def box14881_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram19_right.bind (run row14881Orientation.signs 32 0x42a994b7a276a795a29595b375b397837253a543a592a281a3b092b032b042802180a8b975b853b8a59882b5b295a09487b395b354b392b3a0b390b3b983b083b25343b1))).map Grid.toRows)
private def box14881_5_gram21_run0 : Option (Grid 12) := box14881_5_gram21_run0Rows.map Grid.ofRows
private theorem box14881_5_gram21_run0_eq : (box14881_5_gram19_right.bind (run row14881Orientation.signs 32 0x42a994b7a276a795a29595b375b397837253a543a592a281a3b092b032b042802180a8b975b853b8a59882b5b295a09487b395b354b392b3a0b390b3b983b083b25343b1)) = box14881_5_gram21_run0 := by decide +kernel

private def box14881_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram21_run0.bind (run row14881Orientation.signs 2 0x42a994b7))).map Grid.toRows)
private def box14881_5_gram21_run32 : Option (Grid 12) := box14881_5_gram21_run32Rows.map Grid.ofRows
private theorem box14881_5_gram21_run32_eq : (box14881_5_gram21_run0.bind (run row14881Orientation.signs 2 0x42a994b7)) = box14881_5_gram21_run32 := by decide +kernel

private theorem box14881_5_gram21_run : box14881_5_gram19_right.bind (run row14881Orientation.signs 34 0x42a994b7a276a795a29595b375b397837253a543a592a281a3b092b032b042802180a8b975b853b8a59882b5b295a09487b395b354b392b3a0b390b3b983b083b25343b1) = box14881_5_gram21_run32 :=
  run_from_eq row14881Orientation.signs 32 2 0x42a994b7a276a795a29595b375b397837253a543a592a281a3b092b032b042802180a8b975b853b8a59882b5b295a09487b395b354b392b3a0b390b3b983b083b25343b1 box14881_5_gram21_run0_eq (box14881_5_gram21_run32_eq)

def box14881_5_gram21 : Tree 12 := .close 34 0x42a994b7a276a795a29595b375b397837253a543a592a281a3b092b032b042802180a8b975b853b8a59882b5b295a09487b395b354b392b3a0b390b3b983b083b25343b1
private theorem box14881_5_gram21_checked : box14881_5_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram21_run (by decide +kernel)

def box14881_5_gram19 : Tree 12 := .split 3 0x54b151b874b1 3 11 (-97733028723805) box14881_5_gram20 box14881_5_gram21
private theorem box14881_5_gram19_checked : box14881_5_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram19_run box14881_5_gram19_left_eq box14881_5_gram19_right_eq box14881_5_gram20_checked box14881_5_gram21_checked

private def box14881_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram18_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_5_gram22_run0 : Option (Grid 12) := box14881_5_gram22_run0Rows.map Grid.ofRows
private theorem box14881_5_gram22_run0_eq : (box14881_5_gram18_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_5_gram22_run0 := by decide +kernel

private theorem box14881_5_gram22_run : box14881_5_gram18_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_5_gram22_run0 :=
  box14881_5_gram22_run0_eq

def box14881_5_gram22 : Tree 12 := .close 1 0xb031
private theorem box14881_5_gram22_checked : box14881_5_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram22_run (by decide +kernel)

def box14881_5_gram18 : Tree 12 := .split 41 0x408194b084b04081a04184b042b094803210a19490b3b0527481408194b084b0948021508193519391735073b052408184b095b375b351b3709397838073507375b853b8a598928587b395b3b093b983b073 1 11 (116354366235566) box14881_5_gram19 box14881_5_gram22
private theorem box14881_5_gram18_checked : box14881_5_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram18_run box14881_5_gram18_left_eq box14881_5_gram18_right_eq box14881_5_gram19_checked box14881_5_gram22_checked

private def box14881_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram17_right.bind (run row14881Orientation.signs 7 0x97838073748153b8928587b395b3))).map Grid.toRows)
private def box14881_5_gram23_run0 : Option (Grid 12) := box14881_5_gram23_run0Rows.map Grid.ofRows
private theorem box14881_5_gram23_run0_eq : (box14881_5_gram17_right.bind (run row14881Orientation.signs 7 0x97838073748153b8928587b395b3)) = box14881_5_gram23_run0 := by decide +kernel

private theorem box14881_5_gram23_run : box14881_5_gram17_right.bind (run row14881Orientation.signs 7 0x97838073748153b8928587b395b3) = box14881_5_gram23_run0 :=
  box14881_5_gram23_run0_eq

private def box14881_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram23_run0 0 0 1 11 (116354366235566) false).map Grid.toRows)
private def box14881_5_gram23_left : Option (Grid 12) := box14881_5_gram23_leftRows.map Grid.ofRows
private theorem box14881_5_gram23_left_eq : splitChild? row14881Orientation.signs box14881_5_gram23_run0 0 0 1 11 (116354366235566) false = box14881_5_gram23_left := by decide +kernel

private def box14881_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram23_run0 0 0 1 11 (116354366235566) true).map Grid.toRows)
private def box14881_5_gram23_right : Option (Grid 12) := box14881_5_gram23_rightRows.map Grid.ofRows
private theorem box14881_5_gram23_right_eq : splitChild? row14881Orientation.signs box14881_5_gram23_run0 0 0 1 11 (116354366235566) true = box14881_5_gram23_right := by decide +kernel

private def box14881_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram23_left.bind (run row14881Orientation.signs 2 0x74b1b081))).map Grid.toRows)
private def box14881_5_gram24_run0 : Option (Grid 12) := box14881_5_gram24_run0Rows.map Grid.ofRows
private theorem box14881_5_gram24_run0_eq : (box14881_5_gram23_left.bind (run row14881Orientation.signs 2 0x74b1b081)) = box14881_5_gram24_run0 := by decide +kernel

private theorem box14881_5_gram24_run : box14881_5_gram23_left.bind (run row14881Orientation.signs 2 0x74b1b081) = box14881_5_gram24_run0 :=
  box14881_5_gram24_run0_eq

private def box14881_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram24_run0 0 0 3 11 (-84133891180985) false).map Grid.toRows)
private def box14881_5_gram24_left : Option (Grid 12) := box14881_5_gram24_leftRows.map Grid.ofRows
private theorem box14881_5_gram24_left_eq : splitChild? row14881Orientation.signs box14881_5_gram24_run0 0 0 3 11 (-84133891180985) false = box14881_5_gram24_left := by decide +kernel

private def box14881_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram24_run0 0 0 3 11 (-84133891180985) true).map Grid.toRows)
private def box14881_5_gram24_right : Option (Grid 12) := box14881_5_gram24_rightRows.map Grid.ofRows
private theorem box14881_5_gram24_right_eq : splitChild? row14881Orientation.signs box14881_5_gram24_run0 0 0 3 11 (-84133891180985) true = box14881_5_gram24_right := by decide +kernel

private def box14881_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram24_left.bind (run row14881Orientation.signs 32 0x64b1b641b680648061808640613064a996b786b7b695b675967563756175819351939173659296526052408184b092b051b896b794b7b29595b375b397838073507392b075b853b8b295928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_5_gram25_run0 : Option (Grid 12) := box14881_5_gram25_run0Rows.map Grid.ofRows
private theorem box14881_5_gram25_run0_eq : (box14881_5_gram24_left.bind (run row14881Orientation.signs 32 0x64b1b641b680648061808640613064a996b786b7b695b675967563756175819351939173659296526052408184b092b051b896b794b7b29595b375b397838073507392b075b853b8b295928587b395b392b3b983b073)) = box14881_5_gram25_run0 := by decide +kernel

private def box14881_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram25_run0.bind (run row14881Orientation.signs 11 0x64b1b641b680648061808640613064a996b786b7b695))).map Grid.toRows)
private def box14881_5_gram25_run32 : Option (Grid 12) := box14881_5_gram25_run32Rows.map Grid.ofRows
private theorem box14881_5_gram25_run32_eq : (box14881_5_gram25_run0.bind (run row14881Orientation.signs 11 0x64b1b641b680648061808640613064a996b786b7b695)) = box14881_5_gram25_run32 := by decide +kernel

private theorem box14881_5_gram25_run : box14881_5_gram24_left.bind (run row14881Orientation.signs 43 0x64b1b641b680648061808640613064a996b786b7b695b675967563756175819351939173659296526052408184b092b051b896b794b7b29595b375b397838073507392b075b853b8b295928587b395b392b3b983b073) = box14881_5_gram25_run32 :=
  run_from_eq row14881Orientation.signs 32 11 0x64b1b641b680648061808640613064a996b786b7b695b675967563756175819351939173659296526052408184b092b051b896b794b7b29595b375b397838073507392b075b853b8b295928587b395b392b3b983b073 box14881_5_gram25_run0_eq (box14881_5_gram25_run32_eq)

def box14881_5_gram25 : Tree 12 := .close 43 0x64b1b641b680648061808640613064a996b786b7b695b675967563756175819351939173659296526052408184b092b051b896b794b7b29595b375b397838073507392b075b853b8b295928587b395b392b3b983b073
private theorem box14881_5_gram25_checked : box14881_5_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram25_run (by decide +kernel)

private def box14881_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram24_right.bind (run row14881Orientation.signs 32 0x94a69675647596a4645354b2653242b132b0213032b882b5637595b375b39783b253659292b042b032b053b896b794b743b7639797b387b395b392b3b983b073b253))).map Grid.toRows)
private def box14881_5_gram26_run0 : Option (Grid 12) := box14881_5_gram26_run0Rows.map Grid.ofRows
private theorem box14881_5_gram26_run0_eq : (box14881_5_gram24_right.bind (run row14881Orientation.signs 32 0x94a69675647596a4645354b2653242b132b0213032b882b5637595b375b39783b253659292b042b032b053b896b794b743b7639797b387b395b392b3b983b073b253)) = box14881_5_gram26_run0 := by decide +kernel

private def box14881_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram26_run0.bind (run row14881Orientation.signs 1 0x94a6))).map Grid.toRows)
private def box14881_5_gram26_run32 : Option (Grid 12) := box14881_5_gram26_run32Rows.map Grid.ofRows
private theorem box14881_5_gram26_run32_eq : (box14881_5_gram26_run0.bind (run row14881Orientation.signs 1 0x94a6)) = box14881_5_gram26_run32 := by decide +kernel

private theorem box14881_5_gram26_run : box14881_5_gram24_right.bind (run row14881Orientation.signs 33 0x94a69675647596a4645354b2653242b132b0213032b882b5637595b375b39783b253659292b042b032b053b896b794b743b7639797b387b395b392b3b983b073b253) = box14881_5_gram26_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0x94a69675647596a4645354b2653242b132b0213032b882b5637595b375b39783b253659292b042b032b053b896b794b743b7639797b387b395b392b3b983b073b253 box14881_5_gram26_run0_eq (box14881_5_gram26_run32_eq)

def box14881_5_gram26 : Tree 12 := .close 33 0x94a69675647596a4645354b2653242b132b0213032b882b5637595b375b39783b253659292b042b032b053b896b794b743b7639797b387b395b392b3b983b073b253
private theorem box14881_5_gram26_checked : box14881_5_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram26_run (by decide +kernel)

def box14881_5_gram24 : Tree 12 := .split 2 0x74b1b081 3 11 (-84133891180985) box14881_5_gram25 box14881_5_gram26
private theorem box14881_5_gram24_checked : box14881_5_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram24_run box14881_5_gram24_left_eq box14881_5_gram24_right_eq box14881_5_gram25_checked box14881_5_gram26_checked

private theorem box14881_5_gram27_run : box14881_5_gram23_right.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram23_right :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram23_right

private def box14881_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram23_right 0 0 3 11 (-84133891180985) false).map Grid.toRows)
private def box14881_5_gram27_left : Option (Grid 12) := box14881_5_gram27_leftRows.map Grid.ofRows
private theorem box14881_5_gram27_left_eq : splitChild? row14881Orientation.signs box14881_5_gram23_right 0 0 3 11 (-84133891180985) false = box14881_5_gram27_left := by decide +kernel

private def box14881_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram23_right 0 0 3 11 (-84133891180985) true).map Grid.toRows)
private def box14881_5_gram27_right : Option (Grid 12) := box14881_5_gram27_rightRows.map Grid.ofRows
private theorem box14881_5_gram27_right_eq : splitChild? row14881Orientation.signs box14881_5_gram23_right 0 0 3 11 (-84133891180985) true = box14881_5_gram27_right := by decide +kernel

private def box14881_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram27_left.bind (run row14881Orientation.signs 32 0x643242b142b032b0213064a932b882b596756375b25365929652b05292b032b0948096b794b7b29595b375b39783b0838073507374b1748192b075b853b8b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_5_gram28_run0 : Option (Grid 12) := box14881_5_gram28_run0Rows.map Grid.ofRows
private theorem box14881_5_gram28_run0_eq : (box14881_5_gram27_left.bind (run row14881Orientation.signs 32 0x643242b142b032b0213064a932b882b596756375b25365929652b05292b032b0948096b794b7b29595b375b39783b0838073507374b1748192b075b853b8b295928587b395b392b3b093b983b07343b1)) = box14881_5_gram28_run0 := by decide +kernel

private def box14881_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram28_run0.bind (run row14881Orientation.signs 8 0x643242b142b032b0213064a932b882b5))).map Grid.toRows)
private def box14881_5_gram28_run32 : Option (Grid 12) := box14881_5_gram28_run32Rows.map Grid.ofRows
private theorem box14881_5_gram28_run32_eq : (box14881_5_gram28_run0.bind (run row14881Orientation.signs 8 0x643242b142b032b0213064a932b882b5)) = box14881_5_gram28_run32 := by decide +kernel

private theorem box14881_5_gram28_run : box14881_5_gram27_left.bind (run row14881Orientation.signs 40 0x643242b142b032b0213064a932b882b596756375b25365929652b05292b032b0948096b794b7b29595b375b39783b0838073507374b1748192b075b853b8b295928587b395b392b3b093b983b07343b1) = box14881_5_gram28_run32 :=
  run_from_eq row14881Orientation.signs 32 8 0x643242b142b032b0213064a932b882b596756375b25365929652b05292b032b0948096b794b7b29595b375b39783b0838073507374b1748192b075b853b8b295928587b395b392b3b093b983b07343b1 box14881_5_gram28_run0_eq (box14881_5_gram28_run32_eq)

def box14881_5_gram28 : Tree 12 := .close 40 0x643242b142b032b0213064a932b882b596756375b25365929652b05292b032b0948096b794b7b29595b375b39783b0838073507374b1748192b075b853b8b295928587b395b392b3b093b983b07343b1
private theorem box14881_5_gram28_checked : box14881_5_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram28_run (by decide +kernel)

private def box14881_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram27_right.bind (run row14881Orientation.signs 32 0x217661b4b6537253653232b064806180218064a932b886b782b596756375b253b692659296526152605292b032b09480213095b375b35193978351835073b253659294b092b032b053b896b797b387b395b392b3b093b983b073b253))).map Grid.toRows)
private def box14881_5_gram29_run0 : Option (Grid 12) := box14881_5_gram29_run0Rows.map Grid.ofRows
private theorem box14881_5_gram29_run0_eq : (box14881_5_gram27_right.bind (run row14881Orientation.signs 32 0x217661b4b6537253653232b064806180218064a932b886b782b596756375b253b692659296526152605292b032b09480213095b375b35193978351835073b253659294b092b032b053b896b797b387b395b392b3b093b983b073b253)) = box14881_5_gram29_run0 := by decide +kernel

private def box14881_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram29_run0.bind (run row14881Orientation.signs 14 0x217661b4b6537253653232b064806180218064a932b886b782b59675))).map Grid.toRows)
private def box14881_5_gram29_run32 : Option (Grid 12) := box14881_5_gram29_run32Rows.map Grid.ofRows
private theorem box14881_5_gram29_run32_eq : (box14881_5_gram29_run0.bind (run row14881Orientation.signs 14 0x217661b4b6537253653232b064806180218064a932b886b782b59675)) = box14881_5_gram29_run32 := by decide +kernel

private theorem box14881_5_gram29_run : box14881_5_gram27_right.bind (run row14881Orientation.signs 46 0x217661b4b6537253653232b064806180218064a932b886b782b596756375b253b692659296526152605292b032b09480213095b375b35193978351835073b253659294b092b032b053b896b797b387b395b392b3b093b983b073b253) = box14881_5_gram29_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x217661b4b6537253653232b064806180218064a932b886b782b596756375b253b692659296526152605292b032b09480213095b375b35193978351835073b253659294b092b032b053b896b797b387b395b392b3b093b983b073b253 box14881_5_gram29_run0_eq (box14881_5_gram29_run32_eq)

def box14881_5_gram29 : Tree 12 := .close 46 0x217661b4b6537253653232b064806180218064a932b886b782b596756375b253b692659296526152605292b032b09480213095b375b35193978351835073b253659294b092b032b053b896b797b387b395b392b3b093b983b073b253
private theorem box14881_5_gram29_checked : box14881_5_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram29_run (by decide +kernel)

def box14881_5_gram27 : Tree 12 := .split 0 0x0 3 11 (-84133891180985) box14881_5_gram28 box14881_5_gram29
private theorem box14881_5_gram27_checked : box14881_5_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram27_run box14881_5_gram27_left_eq box14881_5_gram27_right_eq box14881_5_gram28_checked box14881_5_gram29_checked

def box14881_5_gram23 : Tree 12 := .split 7 0x97838073748153b8928587b395b3 1 11 (116354366235566) box14881_5_gram24 box14881_5_gram27
private theorem box14881_5_gram23_checked : box14881_5_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram23_run box14881_5_gram23_left_eq box14881_5_gram23_right_eq box14881_5_gram24_checked box14881_5_gram27_checked

def box14881_5_gram17 : Tree 12 := .split 0 0x0 3 11 (-90933459952395) box14881_5_gram18 box14881_5_gram23
private theorem box14881_5_gram17_checked : box14881_5_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram17_run box14881_5_gram17_left_eq box14881_5_gram17_right_eq box14881_5_gram18_checked box14881_5_gram23_checked

private theorem box14881_5_gram30_run : box14881_5_gram16_right.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram16_right :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram16_right

private def box14881_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram16_right 0 0 3 11 (-90933459952395) false).map Grid.toRows)
private def box14881_5_gram30_left : Option (Grid 12) := box14881_5_gram30_leftRows.map Grid.ofRows
private theorem box14881_5_gram30_left_eq : splitChild? row14881Orientation.signs box14881_5_gram16_right 0 0 3 11 (-90933459952395) false = box14881_5_gram30_left := by decide +kernel

private def box14881_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram16_right 0 0 3 11 (-90933459952395) true).map Grid.toRows)
private def box14881_5_gram30_right : Option (Grid 12) := box14881_5_gram30_rightRows.map Grid.ofRows
private theorem box14881_5_gram30_right_eq : splitChild? row14881Orientation.signs box14881_5_gram16_right 0 0 3 11 (-90933459952395) true = box14881_5_gram30_right := by decide +kernel

private def box14881_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram30_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_5_gram31_run0 : Option (Grid 12) := box14881_5_gram31_run0Rows.map Grid.ofRows
private theorem box14881_5_gram31_run0_eq : (box14881_5_gram30_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_5_gram31_run0 := by decide +kernel

private theorem box14881_5_gram31_run : box14881_5_gram30_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_5_gram31_run0 :=
  box14881_5_gram31_run0_eq

def box14881_5_gram31 : Tree 12 := .close 1 0xb031
private theorem box14881_5_gram31_checked : box14881_5_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram31_run (by decide +kernel)

private def box14881_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram30_right.bind (run row14881Orientation.signs 12 0x948096b7639795b375b3978353b8928587b395b392b3b983))).map Grid.toRows)
private def box14881_5_gram32_run0 : Option (Grid 12) := box14881_5_gram32_run0Rows.map Grid.ofRows
private theorem box14881_5_gram32_run0_eq : (box14881_5_gram30_right.bind (run row14881Orientation.signs 12 0x948096b7639795b375b3978353b8928587b395b392b3b983)) = box14881_5_gram32_run0 := by decide +kernel

private theorem box14881_5_gram32_run : box14881_5_gram30_right.bind (run row14881Orientation.signs 12 0x948096b7639795b375b3978353b8928587b395b392b3b983) = box14881_5_gram32_run0 :=
  box14881_5_gram32_run0_eq

private def box14881_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram32_run0 0 0 1 11 (133918966485604) false).map Grid.toRows)
private def box14881_5_gram32_left : Option (Grid 12) := box14881_5_gram32_leftRows.map Grid.ofRows
private theorem box14881_5_gram32_left_eq : splitChild? row14881Orientation.signs box14881_5_gram32_run0 0 0 1 11 (133918966485604) false = box14881_5_gram32_left := by decide +kernel

private def box14881_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram32_run0 0 0 1 11 (133918966485604) true).map Grid.toRows)
private def box14881_5_gram32_right : Option (Grid 12) := box14881_5_gram32_rightRows.map Grid.ofRows
private theorem box14881_5_gram32_right_eq : splitChild? row14881Orientation.signs box14881_5_gram32_run0 0 0 1 11 (133918966485604) true = box14881_5_gram32_right := by decide +kernel

private def box14881_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram32_left.bind (run row14881Orientation.signs 22 0x94a6967596a46453653232b032b882b56375b2536592965292b032b0b25332b0b29594b092b054b343b1b031))).map Grid.toRows)
private def box14881_5_gram33_run0 : Option (Grid 12) := box14881_5_gram33_run0Rows.map Grid.ofRows
private theorem box14881_5_gram33_run0_eq : (box14881_5_gram32_left.bind (run row14881Orientation.signs 22 0x94a6967596a46453653232b032b882b56375b2536592965292b032b0b25332b0b29594b092b054b343b1b031)) = box14881_5_gram33_run0 := by decide +kernel

private theorem box14881_5_gram33_run : box14881_5_gram32_left.bind (run row14881Orientation.signs 22 0x94a6967596a46453653232b032b882b56375b2536592965292b032b0b25332b0b29594b092b054b343b1b031) = box14881_5_gram33_run0 :=
  box14881_5_gram33_run0_eq

def box14881_5_gram33 : Tree 12 := .close 22 0x94a6967596a46453653232b032b882b56375b2536592965292b032b0b25332b0b29594b092b054b343b1b031
private theorem box14881_5_gram33_checked : box14881_5_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram33_run (by decide +kernel)

private def box14881_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram32_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_5_gram34_run0 : Option (Grid 12) := box14881_5_gram34_run0Rows.map Grid.ofRows
private theorem box14881_5_gram34_run0_eq : (box14881_5_gram32_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_5_gram34_run0 := by decide +kernel

private theorem box14881_5_gram34_run : box14881_5_gram32_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_5_gram34_run0 :=
  box14881_5_gram34_run0_eq

def box14881_5_gram34 : Tree 12 := .close 1 0xb031
private theorem box14881_5_gram34_checked : box14881_5_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram34_run (by decide +kernel)

def box14881_5_gram32 : Tree 12 := .split 12 0x948096b7639795b375b3978353b8928587b395b392b3b983 1 11 (133918966485604) box14881_5_gram33 box14881_5_gram34
private theorem box14881_5_gram32_checked : box14881_5_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram32_run box14881_5_gram32_left_eq box14881_5_gram32_right_eq box14881_5_gram33_checked box14881_5_gram34_checked

def box14881_5_gram30 : Tree 12 := .split 0 0x0 3 11 (-90933459952395) box14881_5_gram31 box14881_5_gram32
private theorem box14881_5_gram30_checked : box14881_5_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram30_run box14881_5_gram30_left_eq box14881_5_gram30_right_eq box14881_5_gram31_checked box14881_5_gram32_checked

def box14881_5_gram16 : Tree 12 := .split 0 0x0 1 11 (125136666360585) box14881_5_gram17 box14881_5_gram30
private theorem box14881_5_gram16_checked : box14881_5_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram16_run box14881_5_gram16_left_eq box14881_5_gram16_right_eq box14881_5_gram17_checked box14881_5_gram30_checked

private theorem box14881_5_gram35_run : box14881_5_gram15_right.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram15_right :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram15_right

private def box14881_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram15_right 0 0 1 11 (125136666360585) false).map Grid.toRows)
private def box14881_5_gram35_left : Option (Grid 12) := box14881_5_gram35_leftRows.map Grid.ofRows
private theorem box14881_5_gram35_left_eq : splitChild? row14881Orientation.signs box14881_5_gram15_right 0 0 1 11 (125136666360585) false = box14881_5_gram35_left := by decide +kernel

private def box14881_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram15_right 0 0 1 11 (125136666360585) true).map Grid.toRows)
private def box14881_5_gram35_right : Option (Grid 12) := box14881_5_gram35_rightRows.map Grid.ofRows
private theorem box14881_5_gram35_right_eq : splitChild? row14881Orientation.signs box14881_5_gram15_right 0 0 1 11 (125136666360585) true = box14881_5_gram35_right := by decide +kernel

private theorem box14881_5_gram36_run : box14881_5_gram35_left.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram35_left :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram35_left

private def box14881_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram35_left 0 0 3 11 (-66271184333128) false).map Grid.toRows)
private def box14881_5_gram36_left : Option (Grid 12) := box14881_5_gram36_leftRows.map Grid.ofRows
private theorem box14881_5_gram36_left_eq : splitChild? row14881Orientation.signs box14881_5_gram35_left 0 0 3 11 (-66271184333128) false = box14881_5_gram36_left := by decide +kernel

private def box14881_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram35_left 0 0 3 11 (-66271184333128) true).map Grid.toRows)
private def box14881_5_gram36_right : Option (Grid 12) := box14881_5_gram36_rightRows.map Grid.ofRows
private theorem box14881_5_gram36_right_eq : splitChild? row14881Orientation.signs box14881_5_gram35_left 0 0 3 11 (-66271184333128) true = box14881_5_gram36_right := by decide +kernel

private def box14881_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram36_left.bind (run row14881Orientation.signs 18 0xb25332b0b295605292b06397b09795b392b397835073b25353b8928587b395b3b093b983))).map Grid.toRows)
private def box14881_5_gram37_run0 : Option (Grid 12) := box14881_5_gram37_run0Rows.map Grid.ofRows
private theorem box14881_5_gram37_run0_eq : (box14881_5_gram36_left.bind (run row14881Orientation.signs 18 0xb25332b0b295605292b06397b09795b392b397835073b25353b8928587b395b3b093b983)) = box14881_5_gram37_run0 := by decide +kernel

private theorem box14881_5_gram37_run : box14881_5_gram36_left.bind (run row14881Orientation.signs 18 0xb25332b0b295605292b06397b09795b392b397835073b25353b8928587b395b3b093b983) = box14881_5_gram37_run0 :=
  box14881_5_gram37_run0_eq

private def box14881_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram37_run0 0 0 1 11 (116354366235566) false).map Grid.toRows)
private def box14881_5_gram37_left : Option (Grid 12) := box14881_5_gram37_leftRows.map Grid.ofRows
private theorem box14881_5_gram37_left_eq : splitChild? row14881Orientation.signs box14881_5_gram37_run0 0 0 1 11 (116354366235566) false = box14881_5_gram37_left := by decide +kernel

private def box14881_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram37_run0 0 0 1 11 (116354366235566) true).map Grid.toRows)
private def box14881_5_gram37_right : Option (Grid 12) := box14881_5_gram37_rightRows.map Grid.ofRows
private theorem box14881_5_gram37_right_eq : splitChild? row14881Orientation.signs box14881_5_gram37_run0 0 0 1 11 (116354366235566) true = box14881_5_gram37_right := by decide +kernel

private def box14881_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_5_gram38_run0 : Option (Grid 12) := box14881_5_gram38_run0Rows.map Grid.ofRows
private theorem box14881_5_gram38_run0_eq : (box14881_5_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_5_gram38_run0 := by decide +kernel

private theorem box14881_5_gram38_run : box14881_5_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_5_gram38_run0 :=
  box14881_5_gram38_run0_eq

def box14881_5_gram38 : Tree 12 := .close 2 0xb081b031
private theorem box14881_5_gram38_checked : box14881_5_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram38_run (by decide +kernel)

private theorem box14881_5_gram39_run : box14881_5_gram37_right.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram37_right :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram37_right

private def box14881_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram37_right 0 0 3 11 (-71802753371352) false).map Grid.toRows)
private def box14881_5_gram39_left : Option (Grid 12) := box14881_5_gram39_leftRows.map Grid.ofRows
private theorem box14881_5_gram39_left_eq : splitChild? row14881Orientation.signs box14881_5_gram37_right 0 0 3 11 (-71802753371352) false = box14881_5_gram39_left := by decide +kernel

private def box14881_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram37_right 0 0 3 11 (-71802753371352) true).map Grid.toRows)
private def box14881_5_gram39_right : Option (Grid 12) := box14881_5_gram39_rightRows.map Grid.ofRows
private theorem box14881_5_gram39_right_eq : splitChild? row14881Orientation.signs box14881_5_gram37_right 0 0 3 11 (-71802753371352) true = box14881_5_gram39_right := by decide +kernel

private def box14881_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram39_left.bind (run row14881Orientation.signs 30 0x864064a996b786b794a69675b653653294b032b0648096b786b7637597838073b253b6926592b08192b032b096b787b395b375b392b3b093b983b073))).map Grid.toRows)
private def box14881_5_gram40_run0 : Option (Grid 12) := box14881_5_gram40_run0Rows.map Grid.ofRows
private theorem box14881_5_gram40_run0_eq : (box14881_5_gram39_left.bind (run row14881Orientation.signs 30 0x864064a996b786b794a69675b653653294b032b0648096b786b7637597838073b253b6926592b08192b032b096b787b395b375b392b3b093b983b073)) = box14881_5_gram40_run0 := by decide +kernel

private theorem box14881_5_gram40_run : box14881_5_gram39_left.bind (run row14881Orientation.signs 30 0x864064a996b786b794a69675b653653294b032b0648096b786b7637597838073b253b6926592b08192b032b096b787b395b375b392b3b093b983b073) = box14881_5_gram40_run0 :=
  box14881_5_gram40_run0_eq

def box14881_5_gram40 : Tree 12 := .close 30 0x864064a996b786b794a69675b653653294b032b0648096b786b7637597838073b253b6926592b08192b032b096b787b395b375b392b3b093b983b073
private theorem box14881_5_gram40_checked : box14881_5_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram40_run (by decide +kernel)

private def box14881_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram39_right.bind (run row14881Orientation.signs 30 0x864064a996b786b794a69675b653653294b032b0648086b76375b6926592b08192b075b853b896b7639797b387b395b392b3b093b983b073b25332b0))).map Grid.toRows)
private def box14881_5_gram41_run0 : Option (Grid 12) := box14881_5_gram41_run0Rows.map Grid.ofRows
private theorem box14881_5_gram41_run0_eq : (box14881_5_gram39_right.bind (run row14881Orientation.signs 30 0x864064a996b786b794a69675b653653294b032b0648086b76375b6926592b08192b075b853b896b7639797b387b395b392b3b093b983b073b25332b0)) = box14881_5_gram41_run0 := by decide +kernel

private theorem box14881_5_gram41_run : box14881_5_gram39_right.bind (run row14881Orientation.signs 30 0x864064a996b786b794a69675b653653294b032b0648086b76375b6926592b08192b075b853b896b7639797b387b395b392b3b093b983b073b25332b0) = box14881_5_gram41_run0 :=
  box14881_5_gram41_run0_eq

def box14881_5_gram41 : Tree 12 := .close 30 0x864064a996b786b794a69675b653653294b032b0648086b76375b6926592b08192b075b853b896b7639797b387b395b392b3b093b983b073b25332b0
private theorem box14881_5_gram41_checked : box14881_5_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram41_run (by decide +kernel)

def box14881_5_gram39 : Tree 12 := .split 0 0x0 3 11 (-71802753371352) box14881_5_gram40 box14881_5_gram41
private theorem box14881_5_gram39_checked : box14881_5_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram39_run box14881_5_gram39_left_eq box14881_5_gram39_right_eq box14881_5_gram40_checked box14881_5_gram41_checked

def box14881_5_gram37 : Tree 12 := .split 18 0xb25332b0b295605292b06397b09795b392b397835073b25353b8928587b395b3b093b983 1 11 (116354366235566) box14881_5_gram38 box14881_5_gram39
private theorem box14881_5_gram37_checked : box14881_5_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram37_run box14881_5_gram37_left_eq box14881_5_gram37_right_eq box14881_5_gram38_checked box14881_5_gram39_checked

private def box14881_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram36_right.bind (run row14881Orientation.signs 6 0xb931b39797b391b3b193b973))).map Grid.toRows)
private def box14881_5_gram42_run0 : Option (Grid 12) := box14881_5_gram42_run0Rows.map Grid.ofRows
private theorem box14881_5_gram42_run0_eq : (box14881_5_gram36_right.bind (run row14881Orientation.signs 6 0xb931b39797b391b3b193b973)) = box14881_5_gram42_run0 := by decide +kernel

private theorem box14881_5_gram42_run : box14881_5_gram36_right.bind (run row14881Orientation.signs 6 0xb931b39797b391b3b193b973) = box14881_5_gram42_run0 :=
  box14881_5_gram42_run0_eq

def box14881_5_gram42 : Tree 12 := .close 6 0xb931b39797b391b3b193b973
private theorem box14881_5_gram42_checked : box14881_5_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram42_run (by decide +kernel)

def box14881_5_gram36 : Tree 12 := .split 0 0x0 3 11 (-66271184333128) box14881_5_gram37 box14881_5_gram42
private theorem box14881_5_gram36_checked : box14881_5_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram36_run box14881_5_gram36_left_eq box14881_5_gram36_right_eq box14881_5_gram37_checked box14881_5_gram42_checked

private def box14881_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram35_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_5_gram43_run0 : Option (Grid 12) := box14881_5_gram43_run0Rows.map Grid.ofRows
private theorem box14881_5_gram43_run0_eq : (box14881_5_gram35_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_5_gram43_run0 := by decide +kernel

private theorem box14881_5_gram43_run : box14881_5_gram35_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_5_gram43_run0 :=
  box14881_5_gram43_run0_eq

private def box14881_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram43_run0 0 0 3 11 (-66271184333128) false).map Grid.toRows)
private def box14881_5_gram43_left : Option (Grid 12) := box14881_5_gram43_leftRows.map Grid.ofRows
private theorem box14881_5_gram43_left_eq : splitChild? row14881Orientation.signs box14881_5_gram43_run0 0 0 3 11 (-66271184333128) false = box14881_5_gram43_left := by decide +kernel

private def box14881_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram43_run0 0 0 3 11 (-66271184333128) true).map Grid.toRows)
private def box14881_5_gram43_right : Option (Grid 12) := box14881_5_gram43_rightRows.map Grid.ofRows
private theorem box14881_5_gram43_right_eq : splitChild? row14881Orientation.signs box14881_5_gram43_run0 0 0 3 11 (-66271184333128) true = box14881_5_gram43_right := by decide +kernel

private def box14881_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram43_left.bind (run row14881Orientation.signs 25 0xb253615232b0218082b5b25332b0b295605292b096b7639795b375b392b351b397835073b25353b8928587b395b3b093b983))).map Grid.toRows)
private def box14881_5_gram44_run0 : Option (Grid 12) := box14881_5_gram44_run0Rows.map Grid.ofRows
private theorem box14881_5_gram44_run0_eq : (box14881_5_gram43_left.bind (run row14881Orientation.signs 25 0xb253615232b0218082b5b25332b0b295605292b096b7639795b375b392b351b397835073b25353b8928587b395b3b093b983)) = box14881_5_gram44_run0 := by decide +kernel

private theorem box14881_5_gram44_run : box14881_5_gram43_left.bind (run row14881Orientation.signs 25 0xb253615232b0218082b5b25332b0b295605292b096b7639795b375b392b351b397835073b25353b8928587b395b3b093b983) = box14881_5_gram44_run0 :=
  box14881_5_gram44_run0_eq

private def box14881_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram44_run0 0 0 1 11 (133918966485604) false).map Grid.toRows)
private def box14881_5_gram44_left : Option (Grid 12) := box14881_5_gram44_leftRows.map Grid.ofRows
private theorem box14881_5_gram44_left_eq : splitChild? row14881Orientation.signs box14881_5_gram44_run0 0 0 1 11 (133918966485604) false = box14881_5_gram44_left := by decide +kernel

private def box14881_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram44_run0 0 0 1 11 (133918966485604) true).map Grid.toRows)
private def box14881_5_gram44_right : Option (Grid 12) := box14881_5_gram44_rightRows.map Grid.ofRows
private theorem box14881_5_gram44_right_eq : splitChild? row14881Orientation.signs box14881_5_gram44_run0 0 0 1 11 (133918966485604) true = box14881_5_gram44_right := by decide +kernel

private theorem box14881_5_gram45_run : box14881_5_gram44_left.bind (run row14881Orientation.signs 0 0x0) = box14881_5_gram44_left :=
  run_from_zero row14881Orientation.signs 0 box14881_5_gram44_left

private def box14881_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram44_left 0 0 3 11 (-71802753371352) false).map Grid.toRows)
private def box14881_5_gram45_left : Option (Grid 12) := box14881_5_gram45_leftRows.map Grid.ofRows
private theorem box14881_5_gram45_left_eq : splitChild? row14881Orientation.signs box14881_5_gram44_left 0 0 3 11 (-71802753371352) false = box14881_5_gram45_left := by decide +kernel

private def box14881_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram44_left 0 0 3 11 (-71802753371352) true).map Grid.toRows)
private def box14881_5_gram45_right : Option (Grid 12) := box14881_5_gram45_rightRows.map Grid.ofRows
private theorem box14881_5_gram45_right_eq : splitChild? row14881Orientation.signs box14881_5_gram44_left 0 0 3 11 (-71802753371352) true = box14881_5_gram45_right := by decide +kernel

private def box14881_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram45_left.bind (run row14881Orientation.signs 22 0x64a996b794a69675b6536453653232b063759783b253659294b092b053b887b395b354b392b3b093b98343b1))).map Grid.toRows)
private def box14881_5_gram46_run0 : Option (Grid 12) := box14881_5_gram46_run0Rows.map Grid.ofRows
private theorem box14881_5_gram46_run0_eq : (box14881_5_gram45_left.bind (run row14881Orientation.signs 22 0x64a996b794a69675b6536453653232b063759783b253659294b092b053b887b395b354b392b3b093b98343b1)) = box14881_5_gram46_run0 := by decide +kernel

private theorem box14881_5_gram46_run : box14881_5_gram45_left.bind (run row14881Orientation.signs 22 0x64a996b794a69675b6536453653232b063759783b253659294b092b053b887b395b354b392b3b093b98343b1) = box14881_5_gram46_run0 :=
  box14881_5_gram46_run0_eq

def box14881_5_gram46 : Tree 12 := .close 22 0x64a996b794a69675b6536453653232b063759783b253659294b092b053b887b395b354b392b3b093b98343b1
private theorem box14881_5_gram46_checked : box14881_5_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram46_run (by decide +kernel)

private def box14881_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram45_right.bind (run row14881Orientation.signs 32 0x86416180864064a996b786b794a6b67596756084b6536052653232b0648096b786b7b6756375608495b397835073b253b692659294b092b032b075b853b896b786b7b697639797b387b395b392b3b093b983b25332b0))).map Grid.toRows)
private def box14881_5_gram47_run0 : Option (Grid 12) := box14881_5_gram47_run0Rows.map Grid.ofRows
private theorem box14881_5_gram47_run0_eq : (box14881_5_gram45_right.bind (run row14881Orientation.signs 32 0x86416180864064a996b786b794a6b67596756084b6536052653232b0648096b786b7b6756375608495b397835073b253b692659294b092b032b075b853b896b786b7b697639797b387b395b392b3b093b983b25332b0)) = box14881_5_gram47_run0 := by decide +kernel

private def box14881_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram47_run0.bind (run row14881Orientation.signs 11 0x86416180864064a996b786b794a6b67596756084b653))).map Grid.toRows)
private def box14881_5_gram47_run32 : Option (Grid 12) := box14881_5_gram47_run32Rows.map Grid.ofRows
private theorem box14881_5_gram47_run32_eq : (box14881_5_gram47_run0.bind (run row14881Orientation.signs 11 0x86416180864064a996b786b794a6b67596756084b653)) = box14881_5_gram47_run32 := by decide +kernel

private theorem box14881_5_gram47_run : box14881_5_gram45_right.bind (run row14881Orientation.signs 43 0x86416180864064a996b786b794a6b67596756084b6536052653232b0648096b786b7b6756375608495b397835073b253b692659294b092b032b075b853b896b786b7b697639797b387b395b392b3b093b983b25332b0) = box14881_5_gram47_run32 :=
  run_from_eq row14881Orientation.signs 32 11 0x86416180864064a996b786b794a6b67596756084b6536052653232b0648096b786b7b6756375608495b397835073b253b692659294b092b032b075b853b896b786b7b697639797b387b395b392b3b093b983b25332b0 box14881_5_gram47_run0_eq (box14881_5_gram47_run32_eq)

def box14881_5_gram47 : Tree 12 := .close 43 0x86416180864064a996b786b794a6b67596756084b6536052653232b0648096b786b7b6756375608495b397835073b253b692659294b092b032b075b853b896b786b7b697639797b387b395b392b3b093b983b25332b0
private theorem box14881_5_gram47_checked : box14881_5_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram47_run (by decide +kernel)

def box14881_5_gram45 : Tree 12 := .split 0 0x0 3 11 (-71802753371352) box14881_5_gram46 box14881_5_gram47
private theorem box14881_5_gram45_checked : box14881_5_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram45_run box14881_5_gram45_left_eq box14881_5_gram45_right_eq box14881_5_gram46_checked box14881_5_gram47_checked

private def box14881_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram44_right.bind (run row14881Orientation.signs 24 0x64a996b794a6967596a4b653645365326375659294b092b032b0948063979675b253659292b032b054b343b1b041b031))).map Grid.toRows)
private def box14881_5_gram48_run0 : Option (Grid 12) := box14881_5_gram48_run0Rows.map Grid.ofRows
private theorem box14881_5_gram48_run0_eq : (box14881_5_gram44_right.bind (run row14881Orientation.signs 24 0x64a996b794a6967596a4b653645365326375659294b092b032b0948063979675b253659292b032b054b343b1b041b031)) = box14881_5_gram48_run0 := by decide +kernel

private theorem box14881_5_gram48_run : box14881_5_gram44_right.bind (run row14881Orientation.signs 24 0x64a996b794a6967596a4b653645365326375659294b092b032b0948063979675b253659292b032b054b343b1b041b031) = box14881_5_gram48_run0 :=
  box14881_5_gram48_run0_eq

def box14881_5_gram48 : Tree 12 := .close 24 0x64a996b794a6967596a4b653645365326375659294b092b032b0948063979675b253659292b032b054b343b1b041b031
private theorem box14881_5_gram48_checked : box14881_5_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram48_run (by decide +kernel)

def box14881_5_gram44 : Tree 12 := .split 25 0xb253615232b0218082b5b25332b0b295605292b096b7639795b375b392b351b397835073b25353b8928587b395b3b093b983 1 11 (133918966485604) box14881_5_gram45 box14881_5_gram48
private theorem box14881_5_gram44_checked : box14881_5_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram44_run box14881_5_gram44_left_eq box14881_5_gram44_right_eq box14881_5_gram45_checked box14881_5_gram48_checked

private def box14881_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram43_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759675b653653294b032b0648063756084b2536592605292b032b075b896b786b7b6976397b09795b392b39783b25332b087b35073b25353b7b397b097928597b3b973))).map Grid.toRows)
private def box14881_5_gram49_run0 : Option (Grid 12) := box14881_5_gram49_run0Rows.map Grid.ofRows
private theorem box14881_5_gram49_run0_eq : (box14881_5_gram43_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759675b653653294b032b0648063756084b2536592605292b032b075b896b786b7b6976397b09795b392b39783b25332b087b35073b25353b7b397b097928597b3b973)) = box14881_5_gram49_run0 := by decide +kernel

private def box14881_5_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram49_run0.bind (run row14881Orientation.signs 5 0x64a996b794a6b6759675))).map Grid.toRows)
private def box14881_5_gram49_run32 : Option (Grid 12) := box14881_5_gram49_run32Rows.map Grid.ofRows
private theorem box14881_5_gram49_run32_eq : (box14881_5_gram49_run0.bind (run row14881Orientation.signs 5 0x64a996b794a6b6759675)) = box14881_5_gram49_run32 := by decide +kernel

private theorem box14881_5_gram49_run : box14881_5_gram43_right.bind (run row14881Orientation.signs 37 0x64a996b794a6b6759675b653653294b032b0648063756084b2536592605292b032b075b896b786b7b6976397b09795b392b39783b25332b087b35073b25353b7b397b097928597b3b973) = box14881_5_gram49_run32 :=
  run_from_eq row14881Orientation.signs 32 5 0x64a996b794a6b6759675b653653294b032b0648063756084b2536592605292b032b075b896b786b7b6976397b09795b392b39783b25332b087b35073b25353b7b397b097928597b3b973 box14881_5_gram49_run0_eq (box14881_5_gram49_run32_eq)

def box14881_5_gram49 : Tree 12 := .close 37 0x64a996b794a6b6759675b653653294b032b0648063756084b2536592605292b032b075b896b786b7b6976397b09795b392b39783b25332b087b35073b25353b7b397b097928597b3b973
private theorem box14881_5_gram49_checked : box14881_5_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram49_run (by decide +kernel)

def box14881_5_gram43 : Tree 12 := .split 1 0xb041 3 11 (-66271184333128) box14881_5_gram44 box14881_5_gram49
private theorem box14881_5_gram43_checked : box14881_5_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram43_run box14881_5_gram43_left_eq box14881_5_gram43_right_eq box14881_5_gram44_checked box14881_5_gram49_checked

def box14881_5_gram35 : Tree 12 := .split 0 0x0 1 11 (125136666360585) box14881_5_gram36 box14881_5_gram43
private theorem box14881_5_gram35_checked : box14881_5_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram35_run box14881_5_gram35_left_eq box14881_5_gram35_right_eq box14881_5_gram36_checked box14881_5_gram43_checked

def box14881_5_gram15 : Tree 12 := .split 0 0x0 3 11 (-77334322409575) box14881_5_gram16 box14881_5_gram35
private theorem box14881_5_gram15_checked : box14881_5_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_5_gram15_run box14881_5_gram15_left_eq box14881_5_gram15_right_eq box14881_5_gram16_checked box14881_5_gram35_checked

private def box14881_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram14_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_5_gram50_run0 : Option (Grid 12) := box14881_5_gram50_run0Rows.map Grid.ofRows
private theorem box14881_5_gram50_run0_eq : (box14881_5_gram14_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_5_gram50_run0 := by decide +kernel

private theorem box14881_5_gram50_run : box14881_5_gram14_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_5_gram50_run0 :=
  box14881_5_gram50_run0_eq

private def box14881_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram50_run0 0 0 3 11 (-79200742621782) false).map Grid.toRows)
private def box14881_5_gram50_left : Option (Grid 12) := box14881_5_gram50_leftRows.map Grid.ofRows
private theorem box14881_5_gram50_left_eq : splitChild? row14881Orientation.signs box14881_5_gram50_run0 0 0 3 11 (-79200742621782) false = box14881_5_gram50_left := by decide +kernel

private def box14881_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram50_run0 0 0 3 11 (-79200742621782) true).map Grid.toRows)
private def box14881_5_gram50_right : Option (Grid 12) := box14881_5_gram50_rightRows.map Grid.ofRows
private theorem box14881_5_gram50_right_eq : splitChild? row14881Orientation.signs box14881_5_gram50_run0 0 0 3 11 (-79200742621782) true = box14881_5_gram50_right := by decide +kernel

private def box14881_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram50_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_5_gram51_run0 : Option (Grid 12) := box14881_5_gram51_run0Rows.map Grid.ofRows
private theorem box14881_5_gram51_run0_eq : (box14881_5_gram50_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_5_gram51_run0 := by decide +kernel

private theorem box14881_5_gram51_run : box14881_5_gram50_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_5_gram51_run0 :=
  box14881_5_gram51_run0_eq

def box14881_5_gram51 : Tree 12 := .close 1 0xb031
private theorem box14881_5_gram51_checked : box14881_5_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram51_run (by decide +kernel)

private def box14881_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram50_right.bind (run row14881Orientation.signs 14 0x53b8b397978387b3b3979783a04192b09285a1b487b395b3b193b973))).map Grid.toRows)
private def box14881_5_gram52_run0 : Option (Grid 12) := box14881_5_gram52_run0Rows.map Grid.ofRows
private theorem box14881_5_gram52_run0_eq : (box14881_5_gram50_right.bind (run row14881Orientation.signs 14 0x53b8b397978387b3b3979783a04192b09285a1b487b395b3b193b973)) = box14881_5_gram52_run0 := by decide +kernel

private theorem box14881_5_gram52_run : box14881_5_gram50_right.bind (run row14881Orientation.signs 14 0x53b8b397978387b3b3979783a04192b09285a1b487b395b3b193b973) = box14881_5_gram52_run0 :=
  box14881_5_gram52_run0_eq

private def box14881_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram52_run0 0 0 3 11 (-66930222327461) false).map Grid.toRows)
private def box14881_5_gram52_left : Option (Grid 12) := box14881_5_gram52_leftRows.map Grid.ofRows
private theorem box14881_5_gram52_left_eq : splitChild? row14881Orientation.signs box14881_5_gram52_run0 0 0 3 11 (-66930222327461) false = box14881_5_gram52_left := by decide +kernel

private def box14881_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_5_gram52_run0 0 0 3 11 (-66930222327461) true).map Grid.toRows)
private def box14881_5_gram52_right : Option (Grid 12) := box14881_5_gram52_rightRows.map Grid.ofRows
private theorem box14881_5_gram52_right_eq : splitChild? row14881Orientation.signs box14881_5_gram52_run0 0 0 3 11 (-66930222327461) true = box14881_5_gram52_right := by decide +kernel

private def box14881_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram52_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_5_gram53_run0 : Option (Grid 12) := box14881_5_gram53_run0Rows.map Grid.ofRows
private theorem box14881_5_gram53_run0_eq : (box14881_5_gram52_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_5_gram53_run0 := by decide +kernel

private theorem box14881_5_gram53_run : box14881_5_gram52_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_5_gram53_run0 :=
  box14881_5_gram53_run0_eq

def box14881_5_gram53 : Tree 12 := .close 1 0xb031
private theorem box14881_5_gram53_checked : box14881_5_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box14881_5_gram53_run (by decide +kernel)

private def box14881_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram52_right.bind (run row14881Orientation.signs 32 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073a753b2537253a5926592a062605243b17481a2814081b03194b092b032b09480218075b8a598a39896b7b397639782b5b675608487b395b392b381b371b370b3b19397839183957380735073b2536592a0814081b03192b032b06480a8b995b875b896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973))).map Grid.toRows)
private def box14881_5_gram54_run0 : Option (Grid 12) := box14881_5_gram54_run0Rows.map Grid.ofRows
private theorem box14881_5_gram54_run0_eq : (box14881_5_gram52_right.bind (run row14881Orientation.signs 32 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073a753b2537253a5926592a062605243b17481a2814081b03194b092b032b09480218075b8a598a39896b7b397639782b5b675608487b395b392b381b371b370b3b19397839183957380735073b2536592a0814081b03192b032b06480a8b995b875b896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973)) = box14881_5_gram54_run0 := by decide +kernel

private def box14881_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram54_run0.bind (run row14881Orientation.signs 32 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073a753b2537253a5926592a062605243b17481a2814081b03194b092b032b09480218075b8a598a39896b7b397639782b5b675608487b395b392b381b371b370b3))).map Grid.toRows)
private def box14881_5_gram54_run32 : Option (Grid 12) := box14881_5_gram54_run32Rows.map Grid.ofRows
private theorem box14881_5_gram54_run32_eq : (box14881_5_gram54_run0.bind (run row14881Orientation.signs 32 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073a753b2537253a5926592a062605243b17481a2814081b03194b092b032b09480218075b8a598a39896b7b397639782b5b675608487b395b392b381b371b370b3)) = box14881_5_gram54_run32 := by decide +kernel

private def box14881_5_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram54_run32.bind (run row14881Orientation.signs 32 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073))).map Grid.toRows)
private def box14881_5_gram54_run64 : Option (Grid 12) := box14881_5_gram54_run64Rows.map Grid.ofRows
private theorem box14881_5_gram54_run64_eq : (box14881_5_gram54_run32.bind (run row14881Orientation.signs 32 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073)) = box14881_5_gram54_run64 := by decide +kernel

private def box14881_5_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_5_gram54_run64.bind (run row14881Orientation.signs 21 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a8902180))).map Grid.toRows)
private def box14881_5_gram54_run96 : Option (Grid 12) := box14881_5_gram54_run96Rows.map Grid.ofRows
private theorem box14881_5_gram54_run96_eq : (box14881_5_gram54_run64.bind (run row14881Orientation.signs 21 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a8902180)) = box14881_5_gram54_run96 := by decide +kernel

private theorem box14881_5_gram54_run : box14881_5_gram52_right.bind (run row14881Orientation.signs 117 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073a753b2537253a5926592a062605243b17481a2814081b03194b092b032b09480218075b8a598a39896b7b397639782b5b675608487b395b392b381b371b370b3b19397839183957380735073b2536592a0814081b03192b032b06480a8b995b875b896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973) = box14881_5_gram54_run96 :=
  run_from_eq row14881Orientation.signs 32 85 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073a753b2537253a5926592a062605243b17481a2814081b03194b092b032b09480218075b8a598a39896b7b397639782b5b675608487b395b392b381b371b370b3b19397839183957380735073b2536592a0814081b03192b032b06480a8b995b875b896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973 box14881_5_gram54_run0_eq (run_from_eq row14881Orientation.signs 32 53 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073a753b2537253a5926592a062605243b17481a2814081b03194b092b032b09480218075b8a598a39896b7b397639782b5b675608487b395b392b381b371b370b3 box14881_5_gram54_run32_eq (run_from_eq row14881Orientation.signs 32 21 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073 box14881_5_gram54_run64_eq (box14881_5_gram54_run96_eq)))

def box14881_5_gram54 : Tree 12 := .close 117 0xa176a7956175a1b461b4a56454b39573b6536453a543ba92a592a762653243b1a28192b032b0a890218072b964a975b851b896b794b7b397a27682b5a795b67596756375a394a094a184a57487b395b374b354b392b381b371b390b3b193819397839183957391738073a753b2537253a5926592a062605243b17481a2814081b03194b092b032b09480218075b8a598a39896b7b397639782b5b675608487b395b392b381b371b370b3b19397839183957380735073b2536592a0814081b03192b032b06480a8b995b875b896b786b753b7b697b397b097b29597b387b395b392b381b370b3b193b973
private theorem box14881_5_gram54_checked : box14881_5_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box14881_5_gram54_run (by decide +kernel)

def box14881_5_gram52 : Tree 12 := .split 14 0x53b8b397978387b3b3979783a04192b09285a1b487b395b3b193b973 3 11 (-66930222327461) box14881_5_gram53 box14881_5_gram54
private theorem box14881_5_gram52_checked : box14881_5_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram52_run box14881_5_gram52_left_eq box14881_5_gram52_right_eq box14881_5_gram53_checked box14881_5_gram54_checked

def box14881_5_gram50 : Tree 12 := .split 1 0xb041 3 11 (-79200742621782) box14881_5_gram51 box14881_5_gram52
private theorem box14881_5_gram50_checked : box14881_5_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram50_run box14881_5_gram50_left_eq box14881_5_gram50_right_eq box14881_5_gram51_checked box14881_5_gram52_checked

def box14881_5_gram14 : Tree 12 := .split 0 0x0 1 11 (142701266610623) box14881_5_gram15 box14881_5_gram50
private theorem box14881_5_gram14_checked : box14881_5_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram14_run box14881_5_gram14_left_eq box14881_5_gram14_right_eq box14881_5_gram15_checked box14881_5_gram50_checked

def box14881_5_gram12 : Tree 12 := .split 0 0x0 3 11 (-104532597495215) box14881_5_gram13 box14881_5_gram14
theorem box14881_5_gram12_checked : box14881_5_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_5_gram12_run box14881_5_gram12_left_eq box14881_5_gram12_right_eq box14881_5_gram13_checked box14881_5_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
