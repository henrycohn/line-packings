module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box08.Bounds

/-! # Gram checks for row 14881 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_8_gram10_run : box14881_8_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram0_right

private def box14881_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram0_right 0 0 3 11 (-108080510738158) false).map Grid.toRows)
private def box14881_8_gram10_left : Option (Grid 12) := box14881_8_gram10_leftRows.map Grid.ofRows
private theorem box14881_8_gram10_left_eq : splitChild? row14881Orientation.signs box14881_8_gram0_right 0 0 3 11 (-108080510738158) false = box14881_8_gram10_left := by decide +kernel

private def box14881_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram0_right 0 0 3 11 (-108080510738158) true).map Grid.toRows)
private def box14881_8_gram10_right : Option (Grid 12) := box14881_8_gram10_rightRows.map Grid.ofRows
private theorem box14881_8_gram10_right_eq : splitChild? row14881Orientation.signs box14881_8_gram0_right 0 0 3 11 (-108080510738158) true = box14881_8_gram10_right := by decide +kernel

private def box14881_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram10_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_8_gram11_run0 : Option (Grid 12) := box14881_8_gram11_run0Rows.map Grid.ofRows
private theorem box14881_8_gram11_run0_eq : (box14881_8_gram10_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_8_gram11_run0 := by decide +kernel

private theorem box14881_8_gram11_run : box14881_8_gram10_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_8_gram11_run0 :=
  box14881_8_gram11_run0_eq

def box14881_8_gram11 : Tree 12 := .close 1 0xb031
private theorem box14881_8_gram11_checked : box14881_8_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram11_run (by decide +kernel)

private theorem box14881_8_gram12_run : box14881_8_gram10_right.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram10_right :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram10_right

private def box14881_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram10_right 0 0 1 11 (138597696419915) false).map Grid.toRows)
private def box14881_8_gram12_left : Option (Grid 12) := box14881_8_gram12_leftRows.map Grid.ofRows
private theorem box14881_8_gram12_left_eq : splitChild? row14881Orientation.signs box14881_8_gram10_right 0 0 1 11 (138597696419915) false = box14881_8_gram12_left := by decide +kernel

private def box14881_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram10_right 0 0 1 11 (138597696419915) true).map Grid.toRows)
private def box14881_8_gram12_right : Option (Grid 12) := box14881_8_gram12_rightRows.map Grid.ofRows
private theorem box14881_8_gram12_right_eq : splitChild? row14881Orientation.signs box14881_8_gram10_right 0 0 1 11 (138597696419915) true = box14881_8_gram12_right := by decide +kernel

private theorem box14881_8_gram13_run : box14881_8_gram12_left.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram12_left :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram12_left

private def box14881_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram12_left 0 0 3 11 (-80412357962901) false).map Grid.toRows)
private def box14881_8_gram13_left : Option (Grid 12) := box14881_8_gram13_leftRows.map Grid.ofRows
private theorem box14881_8_gram13_left_eq : splitChild? row14881Orientation.signs box14881_8_gram12_left 0 0 3 11 (-80412357962901) false = box14881_8_gram13_left := by decide +kernel

private def box14881_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram12_left 0 0 3 11 (-80412357962901) true).map Grid.toRows)
private def box14881_8_gram13_right : Option (Grid 12) := box14881_8_gram13_rightRows.map Grid.ofRows
private theorem box14881_8_gram13_right_eq : splitChild? row14881Orientation.signs box14881_8_gram12_left 0 0 3 11 (-80412357962901) true = box14881_8_gram13_right := by decide +kernel

private theorem box14881_8_gram14_run : box14881_8_gram13_left.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram13_left :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram13_left

private def box14881_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram13_left 0 0 1 11 (120793662858802) false).map Grid.toRows)
private def box14881_8_gram14_left : Option (Grid 12) := box14881_8_gram14_leftRows.map Grid.ofRows
private theorem box14881_8_gram14_left_eq : splitChild? row14881Orientation.signs box14881_8_gram13_left 0 0 1 11 (120793662858802) false = box14881_8_gram14_left := by decide +kernel

private def box14881_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram13_left 0 0 1 11 (120793662858802) true).map Grid.toRows)
private def box14881_8_gram14_right : Option (Grid 12) := box14881_8_gram14_rightRows.map Grid.ofRows
private theorem box14881_8_gram14_right_eq : splitChild? row14881Orientation.signs box14881_8_gram13_left 0 0 1 11 (120793662858802) true = box14881_8_gram14_right := by decide +kernel

private theorem box14881_8_gram15_run : box14881_8_gram14_left.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram14_left :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram14_left

private def box14881_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram14_left 0 0 3 11 (-94246434350530) false).map Grid.toRows)
private def box14881_8_gram15_left : Option (Grid 12) := box14881_8_gram15_leftRows.map Grid.ofRows
private theorem box14881_8_gram15_left_eq : splitChild? row14881Orientation.signs box14881_8_gram14_left 0 0 3 11 (-94246434350530) false = box14881_8_gram15_left := by decide +kernel

private def box14881_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram14_left 0 0 3 11 (-94246434350530) true).map Grid.toRows)
private def box14881_8_gram15_right : Option (Grid 12) := box14881_8_gram15_rightRows.map Grid.ofRows
private theorem box14881_8_gram15_right_eq : splitChild? row14881Orientation.signs box14881_8_gram14_left 0 0 3 11 (-94246434350530) true = box14881_8_gram15_right := by decide +kernel

private def box14881_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram15_left.bind (run row14881Orientation.signs 10 0xb0528073507375b853b8a59887b395b3b093b983))).map Grid.toRows)
private def box14881_8_gram16_run0 : Option (Grid 12) := box14881_8_gram16_run0Rows.map Grid.ofRows
private theorem box14881_8_gram16_run0_eq : (box14881_8_gram15_left.bind (run row14881Orientation.signs 10 0xb0528073507375b853b8a59887b395b3b093b983)) = box14881_8_gram16_run0 := by decide +kernel

private theorem box14881_8_gram16_run : box14881_8_gram15_left.bind (run row14881Orientation.signs 10 0xb0528073507375b853b8a59887b395b3b093b983) = box14881_8_gram16_run0 :=
  box14881_8_gram16_run0_eq

private def box14881_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram16_run0 0 0 1 11 (111891646078245) false).map Grid.toRows)
private def box14881_8_gram16_left : Option (Grid 12) := box14881_8_gram16_leftRows.map Grid.ofRows
private theorem box14881_8_gram16_left_eq : splitChild? row14881Orientation.signs box14881_8_gram16_run0 0 0 1 11 (111891646078245) false = box14881_8_gram16_left := by decide +kernel

private def box14881_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram16_run0 0 0 1 11 (111891646078245) true).map Grid.toRows)
private def box14881_8_gram16_right : Option (Grid 12) := box14881_8_gram16_rightRows.map Grid.ofRows
private theorem box14881_8_gram16_right_eq : splitChild? row14881Orientation.signs box14881_8_gram16_run0 0 0 1 11 (111891646078245) true = box14881_8_gram16_right := by decide +kernel

private def box14881_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram16_left.bind (run row14881Orientation.signs 2 0xa7537481))).map Grid.toRows)
private def box14881_8_gram17_run0 : Option (Grid 12) := box14881_8_gram17_run0Rows.map Grid.ofRows
private theorem box14881_8_gram17_run0_eq : (box14881_8_gram16_left.bind (run row14881Orientation.signs 2 0xa7537481)) = box14881_8_gram17_run0 := by decide +kernel

private theorem box14881_8_gram17_run : box14881_8_gram16_left.bind (run row14881Orientation.signs 2 0xa7537481) = box14881_8_gram17_run0 :=
  box14881_8_gram17_run0_eq

private def box14881_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram17_run0 0 0 3 11 (-101163472544344) false).map Grid.toRows)
private def box14881_8_gram17_left : Option (Grid 12) := box14881_8_gram17_leftRows.map Grid.ofRows
private theorem box14881_8_gram17_left_eq : splitChild? row14881Orientation.signs box14881_8_gram17_run0 0 0 3 11 (-101163472544344) false = box14881_8_gram17_left := by decide +kernel

private def box14881_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram17_run0 0 0 3 11 (-101163472544344) true).map Grid.toRows)
private def box14881_8_gram17_right : Option (Grid 12) := box14881_8_gram17_rightRows.map Grid.ofRows
private theorem box14881_8_gram17_right_eq : splitChild? row14881Orientation.signs box14881_8_gram17_run0 0 0 3 11 (-101163472544344) true = box14881_8_gram17_right := by decide +kernel

private def box14881_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram17_left.bind (run row14881Orientation.signs 27 0xa276a795a29595b392537253a54392b0321053b821b5a3959285a394a57497b3a5b395b375b394b374b354b351b390b3b98343b1b031))).map Grid.toRows)
private def box14881_8_gram18_run0 : Option (Grid 12) := box14881_8_gram18_run0Rows.map Grid.ofRows
private theorem box14881_8_gram18_run0_eq : (box14881_8_gram17_left.bind (run row14881Orientation.signs 27 0xa276a795a29595b392537253a54392b0321053b821b5a3959285a394a57497b3a5b395b375b394b374b354b351b390b3b98343b1b031)) = box14881_8_gram18_run0 := by decide +kernel

private theorem box14881_8_gram18_run : box14881_8_gram17_left.bind (run row14881Orientation.signs 27 0xa276a795a29595b392537253a54392b0321053b821b5a3959285a394a57497b3a5b395b375b394b374b354b351b390b3b98343b1b031) = box14881_8_gram18_run0 :=
  box14881_8_gram18_run0_eq

def box14881_8_gram18 : Tree 12 := .close 27 0xa276a795a29595b392537253a54392b0321053b821b5a3959285a394a57497b3a5b395b375b394b374b354b351b390b3b98343b1b031
private theorem box14881_8_gram18_checked : box14881_8_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram18_run (by decide +kernel)

private def box14881_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram17_right.bind (run row14881Orientation.signs 32 0x64b0b680b640864064a996b786b794b764b7b695b675967565929652b0526052603274b1408184b092b032b096b7b29595b375b3978380735073408192b075b853b8b295928587b395b392b390b3b983b083))).map Grid.toRows)
private def box14881_8_gram19_run0 : Option (Grid 12) := box14881_8_gram19_run0Rows.map Grid.ofRows
private theorem box14881_8_gram19_run0_eq : (box14881_8_gram17_right.bind (run row14881Orientation.signs 32 0x64b0b680b640864064a996b786b794b764b7b695b675967565929652b0526052603274b1408184b092b032b096b7b29595b375b3978380735073408192b075b853b8b295928587b395b392b390b3b983b083)) = box14881_8_gram19_run0 := by decide +kernel

private def box14881_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram19_run0.bind (run row14881Orientation.signs 9 0x64b0b680b640864064a996b786b794b764b7))).map Grid.toRows)
private def box14881_8_gram19_run32 : Option (Grid 12) := box14881_8_gram19_run32Rows.map Grid.ofRows
private theorem box14881_8_gram19_run32_eq : (box14881_8_gram19_run0.bind (run row14881Orientation.signs 9 0x64b0b680b640864064a996b786b794b764b7)) = box14881_8_gram19_run32 := by decide +kernel

private theorem box14881_8_gram19_run : box14881_8_gram17_right.bind (run row14881Orientation.signs 41 0x64b0b680b640864064a996b786b794b764b7b695b675967565929652b0526052603274b1408184b092b032b096b7b29595b375b3978380735073408192b075b853b8b295928587b395b392b390b3b983b083) = box14881_8_gram19_run32 :=
  run_from_eq row14881Orientation.signs 32 9 0x64b0b680b640864064a996b786b794b764b7b695b675967565929652b0526052603274b1408184b092b032b096b7b29595b375b3978380735073408192b075b853b8b295928587b395b392b390b3b983b083 box14881_8_gram19_run0_eq (box14881_8_gram19_run32_eq)

def box14881_8_gram19 : Tree 12 := .close 41 0x64b0b680b640864064a996b786b794b764b7b695b675967565929652b0526052603274b1408184b092b032b096b7b29595b375b3978380735073408192b075b853b8b295928587b395b392b390b3b983b083
private theorem box14881_8_gram19_checked : box14881_8_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram19_run (by decide +kernel)

def box14881_8_gram17 : Tree 12 := .split 2 0xa7537481 3 11 (-101163472544344) box14881_8_gram18 box14881_8_gram19
private theorem box14881_8_gram17_checked : box14881_8_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram17_run box14881_8_gram17_left_eq box14881_8_gram17_right_eq box14881_8_gram18_checked box14881_8_gram19_checked

private def box14881_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram16_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_8_gram20_run0 : Option (Grid 12) := box14881_8_gram20_run0Rows.map Grid.ofRows
private theorem box14881_8_gram20_run0_eq : (box14881_8_gram16_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_8_gram20_run0 := by decide +kernel

private theorem box14881_8_gram20_run : box14881_8_gram16_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_8_gram20_run0 :=
  box14881_8_gram20_run0_eq

def box14881_8_gram20 : Tree 12 := .close 1 0xb031
private theorem box14881_8_gram20_checked : box14881_8_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram20_run (by decide +kernel)

def box14881_8_gram16 : Tree 12 := .split 10 0xb0528073507375b853b8a59887b395b3b093b983 1 11 (111891646078245) box14881_8_gram17 box14881_8_gram20
private theorem box14881_8_gram16_checked : box14881_8_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram16_run box14881_8_gram16_left_eq box14881_8_gram16_right_eq box14881_8_gram17_checked box14881_8_gram20_checked

private def box14881_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram15_right.bind (run row14881Orientation.signs 2 0x807387b3))).map Grid.toRows)
private def box14881_8_gram21_run0 : Option (Grid 12) := box14881_8_gram21_run0Rows.map Grid.ofRows
private theorem box14881_8_gram21_run0_eq : (box14881_8_gram15_right.bind (run row14881Orientation.signs 2 0x807387b3)) = box14881_8_gram21_run0 := by decide +kernel

private theorem box14881_8_gram21_run : box14881_8_gram15_right.bind (run row14881Orientation.signs 2 0x807387b3) = box14881_8_gram21_run0 :=
  box14881_8_gram21_run0_eq

private def box14881_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram21_run0 0 0 1 11 (111891646078245) false).map Grid.toRows)
private def box14881_8_gram21_left : Option (Grid 12) := box14881_8_gram21_leftRows.map Grid.ofRows
private theorem box14881_8_gram21_left_eq : splitChild? row14881Orientation.signs box14881_8_gram21_run0 0 0 1 11 (111891646078245) false = box14881_8_gram21_left := by decide +kernel

private def box14881_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram21_run0 0 0 1 11 (111891646078245) true).map Grid.toRows)
private def box14881_8_gram21_right : Option (Grid 12) := box14881_8_gram21_rightRows.map Grid.ofRows
private theorem box14881_8_gram21_right_eq : splitChild? row14881Orientation.signs box14881_8_gram21_run0 0 0 1 11 (111891646078245) true = box14881_8_gram21_right := by decide +kernel

private def box14881_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram21_left.bind (run row14881Orientation.signs 1 0xb081))).map Grid.toRows)
private def box14881_8_gram22_run0 : Option (Grid 12) := box14881_8_gram22_run0Rows.map Grid.ofRows
private theorem box14881_8_gram22_run0_eq : (box14881_8_gram21_left.bind (run row14881Orientation.signs 1 0xb081)) = box14881_8_gram22_run0 := by decide +kernel

private theorem box14881_8_gram22_run : box14881_8_gram21_left.bind (run row14881Orientation.signs 1 0xb081) = box14881_8_gram22_run0 :=
  box14881_8_gram22_run0_eq

private def box14881_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram22_run0 0 0 3 11 (-87329396156716) false).map Grid.toRows)
private def box14881_8_gram22_left : Option (Grid 12) := box14881_8_gram22_leftRows.map Grid.ofRows
private theorem box14881_8_gram22_left_eq : splitChild? row14881Orientation.signs box14881_8_gram22_run0 0 0 3 11 (-87329396156716) false = box14881_8_gram22_left := by decide +kernel

private def box14881_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram22_run0 0 0 3 11 (-87329396156716) true).map Grid.toRows)
private def box14881_8_gram22_right : Option (Grid 12) := box14881_8_gram22_rightRows.map Grid.ofRows
private theorem box14881_8_gram22_right_eq : splitChild? row14881Orientation.signs box14881_8_gram22_run0 0 0 3 11 (-87329396156716) true = box14881_8_gram22_right := by decide +kernel

private def box14881_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram22_left.bind (run row14881Orientation.signs 32 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965292b032b06480b295b052605292b086b794b7b697b29595b375b397838073507374b1748175b853b896b7928597b387b395b392b3b983b073))).map Grid.toRows)
private def box14881_8_gram23_run0 : Option (Grid 12) := box14881_8_gram23_run0Rows.map Grid.ofRows
private theorem box14881_8_gram23_run0_eq : (box14881_8_gram22_left.bind (run row14881Orientation.signs 32 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965292b032b06480b295b052605292b086b794b7b697b29595b375b397838073507374b1748175b853b896b7928597b387b395b392b3b983b073)) = box14881_8_gram23_run0 := by decide +kernel

private def box14881_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram23_run0.bind (run row14881Orientation.signs 14 0x864242b142b064808640213064a932b896b786b782b5b695b6759675))).map Grid.toRows)
private def box14881_8_gram23_run32 : Option (Grid 12) := box14881_8_gram23_run32Rows.map Grid.ofRows
private theorem box14881_8_gram23_run32_eq : (box14881_8_gram23_run0.bind (run row14881Orientation.signs 14 0x864242b142b064808640213064a932b896b786b782b5b695b6759675)) = box14881_8_gram23_run32 := by decide +kernel

private theorem box14881_8_gram23_run : box14881_8_gram22_left.bind (run row14881Orientation.signs 46 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965292b032b06480b295b052605292b086b794b7b697b29595b375b397838073507374b1748175b853b896b7928597b387b395b392b3b983b073) = box14881_8_gram23_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965292b032b06480b295b052605292b086b794b7b697b29595b375b397838073507374b1748175b853b896b7928597b387b395b392b3b983b073 box14881_8_gram23_run0_eq (box14881_8_gram23_run32_eq)

def box14881_8_gram23 : Tree 12 := .close 46 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965292b032b06480b295b052605292b086b794b7b697b29595b375b397838073507374b1748175b853b896b7928597b387b395b392b3b983b073
private theorem box14881_8_gram23_checked : box14881_8_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram23_run (by decide +kernel)

private def box14881_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram22_right.bind (run row14881Orientation.signs 32 0x864064a996b786b7b675b6536052653232b063755073b2536592408192b032b06397b29595b375b3978394b092b053b896b7928597b387b395b392b3b983b073))).map Grid.toRows)
private def box14881_8_gram24_run0 : Option (Grid 12) := box14881_8_gram24_run0Rows.map Grid.ofRows
private theorem box14881_8_gram24_run0_eq : (box14881_8_gram22_right.bind (run row14881Orientation.signs 32 0x864064a996b786b7b675b6536052653232b063755073b2536592408192b032b06397b29595b375b3978394b092b053b896b7928597b387b395b392b3b983b073)) = box14881_8_gram24_run0 := by decide +kernel

private theorem box14881_8_gram24_run : box14881_8_gram22_right.bind (run row14881Orientation.signs 32 0x864064a996b786b7b675b6536052653232b063755073b2536592408192b032b06397b29595b375b3978394b092b053b896b7928597b387b395b392b3b983b073) = box14881_8_gram24_run0 :=
  box14881_8_gram24_run0_eq

def box14881_8_gram24 : Tree 12 := .close 32 0x864064a996b786b7b675b6536052653232b063755073b2536592408192b032b06397b29595b375b3978394b092b053b896b7928597b387b395b392b3b983b073
private theorem box14881_8_gram24_checked : box14881_8_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram24_run (by decide +kernel)

def box14881_8_gram22 : Tree 12 := .split 1 0xb081 3 11 (-87329396156716) box14881_8_gram23 box14881_8_gram24
private theorem box14881_8_gram22_checked : box14881_8_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram22_run box14881_8_gram22_left_eq box14881_8_gram22_right_eq box14881_8_gram23_checked box14881_8_gram24_checked

private theorem box14881_8_gram25_run : box14881_8_gram21_right.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram21_right :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram21_right

private def box14881_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram21_right 0 0 3 11 (-87329396156716) false).map Grid.toRows)
private def box14881_8_gram25_left : Option (Grid 12) := box14881_8_gram25_leftRows.map Grid.ofRows
private theorem box14881_8_gram25_left_eq : splitChild? row14881Orientation.signs box14881_8_gram21_right 0 0 3 11 (-87329396156716) false = box14881_8_gram25_left := by decide +kernel

private def box14881_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram21_right 0 0 3 11 (-87329396156716) true).map Grid.toRows)
private def box14881_8_gram25_right : Option (Grid 12) := box14881_8_gram25_rightRows.map Grid.ofRows
private theorem box14881_8_gram25_right_eq : splitChild? row14881Orientation.signs box14881_8_gram21_right 0 0 3 11 (-87329396156716) true = box14881_8_gram25_right := by decide +kernel

private def box14881_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram25_left.bind (run row14881Orientation.signs 32 0x43626342643242b142b032b0213064a932b896b782b5b67596756375b2536592965294b092b032b09480b295b05292b0b29595b375b39783b0838073507375b853b896b7928597b387b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_8_gram26_run0 : Option (Grid 12) := box14881_8_gram26_run0Rows.map Grid.ofRows
private theorem box14881_8_gram26_run0_eq : (box14881_8_gram25_left.bind (run row14881Orientation.signs 32 0x43626342643242b142b032b0213064a932b896b782b5b67596756375b2536592965294b092b032b09480b295b05292b0b29595b375b39783b0838073507375b853b896b7928597b387b395b392b3b093b983b07343b1)) = box14881_8_gram26_run0 := by decide +kernel

private def box14881_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram26_run0.bind (run row14881Orientation.signs 11 0x43626342643242b142b032b0213064a932b896b782b5))).map Grid.toRows)
private def box14881_8_gram26_run32 : Option (Grid 12) := box14881_8_gram26_run32Rows.map Grid.ofRows
private theorem box14881_8_gram26_run32_eq : (box14881_8_gram26_run0.bind (run row14881Orientation.signs 11 0x43626342643242b142b032b0213064a932b896b782b5)) = box14881_8_gram26_run32 := by decide +kernel

private theorem box14881_8_gram26_run : box14881_8_gram25_left.bind (run row14881Orientation.signs 43 0x43626342643242b142b032b0213064a932b896b782b5b67596756375b2536592965294b092b032b09480b295b05292b0b29595b375b39783b0838073507375b853b896b7928597b387b395b392b3b093b983b07343b1) = box14881_8_gram26_run32 :=
  run_from_eq row14881Orientation.signs 32 11 0x43626342643242b142b032b0213064a932b896b782b5b67596756375b2536592965294b092b032b09480b295b05292b0b29595b375b39783b0838073507375b853b896b7928597b387b395b392b3b093b983b07343b1 box14881_8_gram26_run0_eq (box14881_8_gram26_run32_eq)

def box14881_8_gram26 : Tree 12 := .close 43 0x43626342643242b142b032b0213064a932b896b782b5b67596756375b2536592965294b092b032b09480b295b05292b0b29595b375b39783b0838073507375b853b896b7928597b387b395b392b3b093b983b07343b1
private theorem box14881_8_gram26_checked : box14881_8_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram26_run (by decide +kernel)

private def box14881_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram25_right.bind (run row14881Orientation.signs 32 0x846242b164802180864086a964a996b786b782b582b3b653653232b094806375b2536592b0526052408194b092b042b032b0b29592b06397b29595b397838073507375b853b896b7928597b387b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_8_gram27_run0 : Option (Grid 12) := box14881_8_gram27_run0Rows.map Grid.ofRows
private theorem box14881_8_gram27_run0_eq : (box14881_8_gram25_right.bind (run row14881Orientation.signs 32 0x846242b164802180864086a964a996b786b782b582b3b653653232b094806375b2536592b0526052408194b092b042b032b0b29592b06397b29595b397838073507375b853b896b7928597b387b395b392b3b093b983b073)) = box14881_8_gram27_run0 := by decide +kernel

private def box14881_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram27_run0.bind (run row14881Orientation.signs 12 0x846242b164802180864086a964a996b786b782b582b3b653))).map Grid.toRows)
private def box14881_8_gram27_run32 : Option (Grid 12) := box14881_8_gram27_run32Rows.map Grid.ofRows
private theorem box14881_8_gram27_run32_eq : (box14881_8_gram27_run0.bind (run row14881Orientation.signs 12 0x846242b164802180864086a964a996b786b782b582b3b653)) = box14881_8_gram27_run32 := by decide +kernel

private theorem box14881_8_gram27_run : box14881_8_gram25_right.bind (run row14881Orientation.signs 44 0x846242b164802180864086a964a996b786b782b582b3b653653232b094806375b2536592b0526052408194b092b042b032b0b29592b06397b29595b397838073507375b853b896b7928597b387b395b392b3b093b983b073) = box14881_8_gram27_run32 :=
  run_from_eq row14881Orientation.signs 32 12 0x846242b164802180864086a964a996b786b782b582b3b653653232b094806375b2536592b0526052408194b092b042b032b0b29592b06397b29595b397838073507375b853b896b7928597b387b395b392b3b093b983b073 box14881_8_gram27_run0_eq (box14881_8_gram27_run32_eq)

def box14881_8_gram27 : Tree 12 := .close 44 0x846242b164802180864086a964a996b786b782b582b3b653653232b094806375b2536592b0526052408194b092b042b032b0b29592b06397b29595b397838073507375b853b896b7928597b387b395b392b3b093b983b073
private theorem box14881_8_gram27_checked : box14881_8_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram27_run (by decide +kernel)

def box14881_8_gram25 : Tree 12 := .split 0 0x0 3 11 (-87329396156716) box14881_8_gram26 box14881_8_gram27
private theorem box14881_8_gram25_checked : box14881_8_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram25_run box14881_8_gram25_left_eq box14881_8_gram25_right_eq box14881_8_gram26_checked box14881_8_gram27_checked

def box14881_8_gram21 : Tree 12 := .split 2 0x807387b3 1 11 (111891646078245) box14881_8_gram22 box14881_8_gram25
private theorem box14881_8_gram21_checked : box14881_8_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram21_run box14881_8_gram21_left_eq box14881_8_gram21_right_eq box14881_8_gram22_checked box14881_8_gram25_checked

def box14881_8_gram15 : Tree 12 := .split 0 0x0 3 11 (-94246434350530) box14881_8_gram16 box14881_8_gram21
private theorem box14881_8_gram15_checked : box14881_8_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram15_run box14881_8_gram15_left_eq box14881_8_gram15_right_eq box14881_8_gram16_checked box14881_8_gram21_checked

private theorem box14881_8_gram28_run : box14881_8_gram14_right.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram14_right :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram14_right

private def box14881_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram14_right 0 0 3 11 (-94246434350530) false).map Grid.toRows)
private def box14881_8_gram28_left : Option (Grid 12) := box14881_8_gram28_leftRows.map Grid.ofRows
private theorem box14881_8_gram28_left_eq : splitChild? row14881Orientation.signs box14881_8_gram14_right 0 0 3 11 (-94246434350530) false = box14881_8_gram28_left := by decide +kernel

private def box14881_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram14_right 0 0 3 11 (-94246434350530) true).map Grid.toRows)
private def box14881_8_gram28_right : Option (Grid 12) := box14881_8_gram28_rightRows.map Grid.ofRows
private theorem box14881_8_gram28_right_eq : splitChild? row14881Orientation.signs box14881_8_gram14_right 0 0 3 11 (-94246434350530) true = box14881_8_gram28_right := by decide +kernel

private def box14881_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram28_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_8_gram29_run0 : Option (Grid 12) := box14881_8_gram29_run0Rows.map Grid.ofRows
private theorem box14881_8_gram29_run0_eq : (box14881_8_gram28_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_8_gram29_run0 := by decide +kernel

private theorem box14881_8_gram29_run : box14881_8_gram28_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_8_gram29_run0 :=
  box14881_8_gram29_run0_eq

def box14881_8_gram29 : Tree 12 := .close 1 0xb031
private theorem box14881_8_gram29_checked : box14881_8_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram29_run (by decide +kernel)

private def box14881_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram28_right.bind (run row14881Orientation.signs 2 0x807387b3))).map Grid.toRows)
private def box14881_8_gram30_run0 : Option (Grid 12) := box14881_8_gram30_run0Rows.map Grid.ofRows
private theorem box14881_8_gram30_run0_eq : (box14881_8_gram28_right.bind (run row14881Orientation.signs 2 0x807387b3)) = box14881_8_gram30_run0 := by decide +kernel

private theorem box14881_8_gram30_run : box14881_8_gram28_right.bind (run row14881Orientation.signs 2 0x807387b3) = box14881_8_gram30_run0 :=
  box14881_8_gram30_run0_eq

private def box14881_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram30_run0 0 0 1 11 (129695679639358) false).map Grid.toRows)
private def box14881_8_gram30_left : Option (Grid 12) := box14881_8_gram30_leftRows.map Grid.ofRows
private theorem box14881_8_gram30_left_eq : splitChild? row14881Orientation.signs box14881_8_gram30_run0 0 0 1 11 (129695679639358) false = box14881_8_gram30_left := by decide +kernel

private def box14881_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram30_run0 0 0 1 11 (129695679639358) true).map Grid.toRows)
private def box14881_8_gram30_right : Option (Grid 12) := box14881_8_gram30_rightRows.map Grid.ofRows
private theorem box14881_8_gram30_right_eq : splitChild? row14881Orientation.signs box14881_8_gram30_run0 0 0 1 11 (129695679639358) true = box14881_8_gram30_right := by decide +kernel

private theorem box14881_8_gram31_run : box14881_8_gram30_left.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram30_left :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram30_left

private def box14881_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram30_left 0 0 3 11 (-87329396156716) false).map Grid.toRows)
private def box14881_8_gram31_left : Option (Grid 12) := box14881_8_gram31_leftRows.map Grid.ofRows
private theorem box14881_8_gram31_left_eq : splitChild? row14881Orientation.signs box14881_8_gram30_left 0 0 3 11 (-87329396156716) false = box14881_8_gram31_left := by decide +kernel

private def box14881_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram30_left 0 0 3 11 (-87329396156716) true).map Grid.toRows)
private def box14881_8_gram31_right : Option (Grid 12) := box14881_8_gram31_rightRows.map Grid.ofRows
private theorem box14881_8_gram31_right_eq : splitChild? row14881Orientation.signs box14881_8_gram30_left 0 0 3 11 (-87329396156716) true = box14881_8_gram31_right := by decide +kernel

private def box14881_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram31_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_8_gram32_run0 : Option (Grid 12) := box14881_8_gram32_run0Rows.map Grid.ofRows
private theorem box14881_8_gram32_run0_eq : (box14881_8_gram31_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_8_gram32_run0 := by decide +kernel

private theorem box14881_8_gram32_run : box14881_8_gram31_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_8_gram32_run0 :=
  box14881_8_gram32_run0_eq

def box14881_8_gram32 : Tree 12 := .close 1 0xb031
private theorem box14881_8_gram32_checked : box14881_8_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram32_run (by decide +kernel)

private def box14881_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram31_right.bind (run row14881Orientation.signs 32 0xb1a4ba93a193a34242b1218042a9a27682b5a795b25372534253a543a59292b032b0b295a39495b375b354b381939783807394b092b042b0948053b8a598928587b395b392b391b390b3b98343b140b1b031))).map Grid.toRows)
private def box14881_8_gram33_run0 : Option (Grid 12) := box14881_8_gram33_run0Rows.map Grid.ofRows
private theorem box14881_8_gram33_run0_eq : (box14881_8_gram31_right.bind (run row14881Orientation.signs 32 0xb1a4ba93a193a34242b1218042a9a27682b5a795b25372534253a543a59292b032b0b295a39495b375b354b381939783807394b092b042b0948053b8a598928587b395b392b391b390b3b98343b140b1b031)) = box14881_8_gram33_run0 := by decide +kernel

private def box14881_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram33_run0.bind (run row14881Orientation.signs 9 0xb1a4ba93a193a34242b1218042a9a27682b5))).map Grid.toRows)
private def box14881_8_gram33_run32 : Option (Grid 12) := box14881_8_gram33_run32Rows.map Grid.ofRows
private theorem box14881_8_gram33_run32_eq : (box14881_8_gram33_run0.bind (run row14881Orientation.signs 9 0xb1a4ba93a193a34242b1218042a9a27682b5)) = box14881_8_gram33_run32 := by decide +kernel

private theorem box14881_8_gram33_run : box14881_8_gram31_right.bind (run row14881Orientation.signs 41 0xb1a4ba93a193a34242b1218042a9a27682b5a795b25372534253a543a59292b032b0b295a39495b375b354b381939783807394b092b042b0948053b8a598928587b395b392b391b390b3b98343b140b1b031) = box14881_8_gram33_run32 :=
  run_from_eq row14881Orientation.signs 32 9 0xb1a4ba93a193a34242b1218042a9a27682b5a795b25372534253a543a59292b032b0b295a39495b375b354b381939783807394b092b042b0948053b8a598928587b395b392b391b390b3b98343b140b1b031 box14881_8_gram33_run0_eq (box14881_8_gram33_run32_eq)

def box14881_8_gram33 : Tree 12 := .close 41 0xb1a4ba93a193a34242b1218042a9a27682b5a795b25372534253a543a59292b032b0b295a39495b375b354b381939783807394b092b042b0948053b8a598928587b395b392b391b390b3b98343b140b1b031
private theorem box14881_8_gram33_checked : box14881_8_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram33_run (by decide +kernel)

def box14881_8_gram31 : Tree 12 := .split 0 0x0 3 11 (-87329396156716) box14881_8_gram32 box14881_8_gram33
private theorem box14881_8_gram31_checked : box14881_8_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram31_run box14881_8_gram31_left_eq box14881_8_gram31_right_eq box14881_8_gram32_checked box14881_8_gram33_checked

private def box14881_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram30_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_8_gram34_run0 : Option (Grid 12) := box14881_8_gram34_run0Rows.map Grid.ofRows
private theorem box14881_8_gram34_run0_eq : (box14881_8_gram30_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_8_gram34_run0 := by decide +kernel

private theorem box14881_8_gram34_run : box14881_8_gram30_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_8_gram34_run0 :=
  box14881_8_gram34_run0_eq

def box14881_8_gram34 : Tree 12 := .close 1 0xb031
private theorem box14881_8_gram34_checked : box14881_8_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram34_run (by decide +kernel)

def box14881_8_gram30 : Tree 12 := .split 2 0x807387b3 1 11 (129695679639358) box14881_8_gram31 box14881_8_gram34
private theorem box14881_8_gram30_checked : box14881_8_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram30_run box14881_8_gram30_left_eq box14881_8_gram30_right_eq box14881_8_gram31_checked box14881_8_gram34_checked

def box14881_8_gram28 : Tree 12 := .split 0 0x0 3 11 (-94246434350530) box14881_8_gram29 box14881_8_gram30
private theorem box14881_8_gram28_checked : box14881_8_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram28_run box14881_8_gram28_left_eq box14881_8_gram28_right_eq box14881_8_gram29_checked box14881_8_gram30_checked

def box14881_8_gram14 : Tree 12 := .split 0 0x0 1 11 (120793662858802) box14881_8_gram15 box14881_8_gram28
private theorem box14881_8_gram14_checked : box14881_8_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram14_run box14881_8_gram14_left_eq box14881_8_gram14_right_eq box14881_8_gram15_checked box14881_8_gram28_checked

private def box14881_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram13_right.bind (run row14881Orientation.signs 1 0xb397))).map Grid.toRows)
private def box14881_8_gram35_run0 : Option (Grid 12) := box14881_8_gram35_run0Rows.map Grid.ofRows
private theorem box14881_8_gram35_run0_eq : (box14881_8_gram13_right.bind (run row14881Orientation.signs 1 0xb397)) = box14881_8_gram35_run0 := by decide +kernel

private theorem box14881_8_gram35_run : box14881_8_gram13_right.bind (run row14881Orientation.signs 1 0xb397) = box14881_8_gram35_run0 :=
  box14881_8_gram35_run0_eq

private def box14881_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram35_run0 0 0 1 11 (120793662858802) false).map Grid.toRows)
private def box14881_8_gram35_left : Option (Grid 12) := box14881_8_gram35_leftRows.map Grid.ofRows
private theorem box14881_8_gram35_left_eq : splitChild? row14881Orientation.signs box14881_8_gram35_run0 0 0 1 11 (120793662858802) false = box14881_8_gram35_left := by decide +kernel

private def box14881_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram35_run0 0 0 1 11 (120793662858802) true).map Grid.toRows)
private def box14881_8_gram35_right : Option (Grid 12) := box14881_8_gram35_rightRows.map Grid.ofRows
private theorem box14881_8_gram35_right_eq : splitChild? row14881Orientation.signs box14881_8_gram35_run0 0 0 1 11 (120793662858802) true = box14881_8_gram35_right := by decide +kernel

private theorem box14881_8_gram36_run : box14881_8_gram35_left.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram35_left :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram35_left

private def box14881_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram35_left 0 0 3 11 (-69234175058070) false).map Grid.toRows)
private def box14881_8_gram36_left : Option (Grid 12) := box14881_8_gram36_leftRows.map Grid.ofRows
private theorem box14881_8_gram36_left_eq : splitChild? row14881Orientation.signs box14881_8_gram35_left 0 0 3 11 (-69234175058070) false = box14881_8_gram36_left := by decide +kernel

private def box14881_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram35_left 0 0 3 11 (-69234175058070) true).map Grid.toRows)
private def box14881_8_gram36_right : Option (Grid 12) := box14881_8_gram36_rightRows.map Grid.ofRows
private theorem box14881_8_gram36_right_eq : splitChild? row14881Orientation.signs box14881_8_gram35_left 0 0 3 11 (-69234175058070) true = box14881_8_gram36_right := by decide +kernel

private def box14881_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram36_left.bind (run row14881Orientation.signs 5 0xb097978353b887b3b983))).map Grid.toRows)
private def box14881_8_gram37_run0 : Option (Grid 12) := box14881_8_gram37_run0Rows.map Grid.ofRows
private theorem box14881_8_gram37_run0_eq : (box14881_8_gram36_left.bind (run row14881Orientation.signs 5 0xb097978353b887b3b983)) = box14881_8_gram37_run0 := by decide +kernel

private theorem box14881_8_gram37_run : box14881_8_gram36_left.bind (run row14881Orientation.signs 5 0xb097978353b887b3b983) = box14881_8_gram37_run0 :=
  box14881_8_gram37_run0_eq

private def box14881_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram37_run0 0 0 1 11 (111891646078245) false).map Grid.toRows)
private def box14881_8_gram37_left : Option (Grid 12) := box14881_8_gram37_leftRows.map Grid.ofRows
private theorem box14881_8_gram37_left_eq : splitChild? row14881Orientation.signs box14881_8_gram37_run0 0 0 1 11 (111891646078245) false = box14881_8_gram37_left := by decide +kernel

private def box14881_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram37_run0 0 0 1 11 (111891646078245) true).map Grid.toRows)
private def box14881_8_gram37_right : Option (Grid 12) := box14881_8_gram37_rightRows.map Grid.ofRows
private theorem box14881_8_gram37_right_eq : splitChild? row14881Orientation.signs box14881_8_gram37_run0 0 0 1 11 (111891646078245) true = box14881_8_gram37_right := by decide +kernel

private def box14881_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_8_gram38_run0 : Option (Grid 12) := box14881_8_gram38_run0Rows.map Grid.ofRows
private theorem box14881_8_gram38_run0_eq : (box14881_8_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_8_gram38_run0 := by decide +kernel

private theorem box14881_8_gram38_run : box14881_8_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_8_gram38_run0 :=
  box14881_8_gram38_run0_eq

def box14881_8_gram38 : Tree 12 := .close 2 0xb081b031
private theorem box14881_8_gram38_checked : box14881_8_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram38_run (by decide +kernel)

private theorem box14881_8_gram39_run : box14881_8_gram37_right.bind (run row14881Orientation.signs 0 0x0) = box14881_8_gram37_right :=
  run_from_zero row14881Orientation.signs 0 box14881_8_gram37_right

private def box14881_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram37_right 0 0 3 11 (-74823266510486) false).map Grid.toRows)
private def box14881_8_gram39_left : Option (Grid 12) := box14881_8_gram39_leftRows.map Grid.ofRows
private theorem box14881_8_gram39_left_eq : splitChild? row14881Orientation.signs box14881_8_gram37_right 0 0 3 11 (-74823266510486) false = box14881_8_gram39_left := by decide +kernel

private def box14881_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram37_right 0 0 3 11 (-74823266510486) true).map Grid.toRows)
private def box14881_8_gram39_right : Option (Grid 12) := box14881_8_gram39_rightRows.map Grid.ofRows
private theorem box14881_8_gram39_right_eq : splitChild? row14881Orientation.signs box14881_8_gram37_right 0 0 3 11 (-74823266510486) true = box14881_8_gram39_right := by decide +kernel

private def box14881_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram39_left.bind (run row14881Orientation.signs 32 0x846242b164802180864086a964a996b786b782b5b653653232b06375b253659294b092b042b032b0b2536052b081408132b06397b29595b375b397838073507392b053b896b7b295928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_8_gram40_run0 : Option (Grid 12) := box14881_8_gram40_run0Rows.map Grid.ofRows
private theorem box14881_8_gram40_run0_eq : (box14881_8_gram39_left.bind (run row14881Orientation.signs 32 0x846242b164802180864086a964a996b786b782b5b653653232b06375b253659294b092b042b032b0b2536052b081408132b06397b29595b375b397838073507392b053b896b7b295928587b395b392b3b093b983b073)) = box14881_8_gram40_run0 := by decide +kernel

private def box14881_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram40_run0.bind (run row14881Orientation.signs 11 0x846242b164802180864086a964a996b786b782b5b653))).map Grid.toRows)
private def box14881_8_gram40_run32 : Option (Grid 12) := box14881_8_gram40_run32Rows.map Grid.ofRows
private theorem box14881_8_gram40_run32_eq : (box14881_8_gram40_run0.bind (run row14881Orientation.signs 11 0x846242b164802180864086a964a996b786b782b5b653)) = box14881_8_gram40_run32 := by decide +kernel

private theorem box14881_8_gram40_run : box14881_8_gram39_left.bind (run row14881Orientation.signs 43 0x846242b164802180864086a964a996b786b782b5b653653232b06375b253659294b092b042b032b0b2536052b081408132b06397b29595b375b397838073507392b053b896b7b295928587b395b392b3b093b983b073) = box14881_8_gram40_run32 :=
  run_from_eq row14881Orientation.signs 32 11 0x846242b164802180864086a964a996b786b782b5b653653232b06375b253659294b092b042b032b0b2536052b081408132b06397b29595b375b397838073507392b053b896b7b295928587b395b392b3b093b983b073 box14881_8_gram40_run0_eq (box14881_8_gram40_run32_eq)

def box14881_8_gram40 : Tree 12 := .close 43 0x846242b164802180864086a964a996b786b782b5b653653232b06375b253659294b092b042b032b0b2536052b081408132b06397b29595b375b397838073507392b053b896b7b295928587b395b392b3b093b983b073
private theorem box14881_8_gram40_checked : box14881_8_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram40_run (by decide +kernel)

private def box14881_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram39_right.bind (run row14881Orientation.signs 32 0x217661b4b6537253653264806180218064a996b786b763756084b653653232b086b782b56375b253b692659292b032b06120b253605294b032b096b795b375b392b397835073b253b08153b86397b295928587b395b3b093b983b073))).map Grid.toRows)
private def box14881_8_gram41_run0 : Option (Grid 12) := box14881_8_gram41_run0Rows.map Grid.ofRows
private theorem box14881_8_gram41_run0_eq : (box14881_8_gram39_right.bind (run row14881Orientation.signs 32 0x217661b4b6537253653264806180218064a996b786b763756084b653653232b086b782b56375b253b692659292b032b06120b253605294b032b096b795b375b392b397835073b253b08153b86397b295928587b395b3b093b983b073)) = box14881_8_gram41_run0 := by decide +kernel

private def box14881_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram41_run0.bind (run row14881Orientation.signs 14 0x217661b4b6537253653264806180218064a996b786b763756084b653))).map Grid.toRows)
private def box14881_8_gram41_run32 : Option (Grid 12) := box14881_8_gram41_run32Rows.map Grid.ofRows
private theorem box14881_8_gram41_run32_eq : (box14881_8_gram41_run0.bind (run row14881Orientation.signs 14 0x217661b4b6537253653264806180218064a996b786b763756084b653)) = box14881_8_gram41_run32 := by decide +kernel

private theorem box14881_8_gram41_run : box14881_8_gram39_right.bind (run row14881Orientation.signs 46 0x217661b4b6537253653264806180218064a996b786b763756084b653653232b086b782b56375b253b692659292b032b06120b253605294b032b096b795b375b392b397835073b253b08153b86397b295928587b395b3b093b983b073) = box14881_8_gram41_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x217661b4b6537253653264806180218064a996b786b763756084b653653232b086b782b56375b253b692659292b032b06120b253605294b032b096b795b375b392b397835073b253b08153b86397b295928587b395b3b093b983b073 box14881_8_gram41_run0_eq (box14881_8_gram41_run32_eq)

def box14881_8_gram41 : Tree 12 := .close 46 0x217661b4b6537253653264806180218064a996b786b763756084b653653232b086b782b56375b253b692659292b032b06120b253605294b032b096b795b375b392b397835073b253b08153b86397b295928587b395b3b093b983b073
private theorem box14881_8_gram41_checked : box14881_8_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram41_run (by decide +kernel)

def box14881_8_gram39 : Tree 12 := .split 0 0x0 3 11 (-74823266510486) box14881_8_gram40 box14881_8_gram41
private theorem box14881_8_gram39_checked : box14881_8_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram39_run box14881_8_gram39_left_eq box14881_8_gram39_right_eq box14881_8_gram40_checked box14881_8_gram41_checked

def box14881_8_gram37 : Tree 12 := .split 5 0xb097978353b887b3b983 1 11 (111891646078245) box14881_8_gram38 box14881_8_gram39
private theorem box14881_8_gram37_checked : box14881_8_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram37_run box14881_8_gram37_left_eq box14881_8_gram37_right_eq box14881_8_gram38_checked box14881_8_gram39_checked

private def box14881_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram36_right.bind (run row14881Orientation.signs 5 0xb931b39797b391b3b973))).map Grid.toRows)
private def box14881_8_gram42_run0 : Option (Grid 12) := box14881_8_gram42_run0Rows.map Grid.ofRows
private theorem box14881_8_gram42_run0_eq : (box14881_8_gram36_right.bind (run row14881Orientation.signs 5 0xb931b39797b391b3b973)) = box14881_8_gram42_run0 := by decide +kernel

private theorem box14881_8_gram42_run : box14881_8_gram36_right.bind (run row14881Orientation.signs 5 0xb931b39797b391b3b973) = box14881_8_gram42_run0 :=
  box14881_8_gram42_run0_eq

def box14881_8_gram42 : Tree 12 := .close 5 0xb931b39797b391b3b973
private theorem box14881_8_gram42_checked : box14881_8_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram42_run (by decide +kernel)

def box14881_8_gram36 : Tree 12 := .split 0 0x0 3 11 (-69234175058070) box14881_8_gram37 box14881_8_gram42
private theorem box14881_8_gram36_checked : box14881_8_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram36_run box14881_8_gram36_left_eq box14881_8_gram36_right_eq box14881_8_gram37_checked box14881_8_gram42_checked

private def box14881_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram35_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_8_gram43_run0 : Option (Grid 12) := box14881_8_gram43_run0Rows.map Grid.ofRows
private theorem box14881_8_gram43_run0_eq : (box14881_8_gram35_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_8_gram43_run0 := by decide +kernel

private theorem box14881_8_gram43_run : box14881_8_gram35_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_8_gram43_run0 :=
  box14881_8_gram43_run0_eq

private def box14881_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram43_run0 0 0 3 11 (-69234175058070) false).map Grid.toRows)
private def box14881_8_gram43_left : Option (Grid 12) := box14881_8_gram43_leftRows.map Grid.ofRows
private theorem box14881_8_gram43_left_eq : splitChild? row14881Orientation.signs box14881_8_gram43_run0 0 0 3 11 (-69234175058070) false = box14881_8_gram43_left := by decide +kernel

private def box14881_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram43_run0 0 0 3 11 (-69234175058070) true).map Grid.toRows)
private def box14881_8_gram43_right : Option (Grid 12) := box14881_8_gram43_rightRows.map Grid.ofRows
private theorem box14881_8_gram43_right_eq : splitChild? row14881Orientation.signs box14881_8_gram43_run0 0 0 3 11 (-69234175058070) true = box14881_8_gram43_right := by decide +kernel

private def box14881_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram43_left.bind (run row14881Orientation.signs 10 0x96b795b375b3978353b8928587b395b392b3b983))).map Grid.toRows)
private def box14881_8_gram44_run0 : Option (Grid 12) := box14881_8_gram44_run0Rows.map Grid.ofRows
private theorem box14881_8_gram44_run0_eq : (box14881_8_gram43_left.bind (run row14881Orientation.signs 10 0x96b795b375b3978353b8928587b395b392b3b983)) = box14881_8_gram44_run0 := by decide +kernel

private theorem box14881_8_gram44_run : box14881_8_gram43_left.bind (run row14881Orientation.signs 10 0x96b795b375b3978353b8928587b395b392b3b983) = box14881_8_gram44_run0 :=
  box14881_8_gram44_run0_eq

private def box14881_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram44_run0 0 0 1 11 (129695679639358) false).map Grid.toRows)
private def box14881_8_gram44_left : Option (Grid 12) := box14881_8_gram44_leftRows.map Grid.ofRows
private theorem box14881_8_gram44_left_eq : splitChild? row14881Orientation.signs box14881_8_gram44_run0 0 0 1 11 (129695679639358) false = box14881_8_gram44_left := by decide +kernel

private def box14881_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram44_run0 0 0 1 11 (129695679639358) true).map Grid.toRows)
private def box14881_8_gram44_right : Option (Grid 12) := box14881_8_gram44_rightRows.map Grid.ofRows
private theorem box14881_8_gram44_right_eq : splitChild? row14881Orientation.signs box14881_8_gram44_run0 0 0 1 11 (129695679639358) true = box14881_8_gram44_right := by decide +kernel

private def box14881_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram44_left.bind (run row14881Orientation.signs 2 0x54b151b8))).map Grid.toRows)
private def box14881_8_gram45_run0 : Option (Grid 12) := box14881_8_gram45_run0Rows.map Grid.ofRows
private theorem box14881_8_gram45_run0_eq : (box14881_8_gram44_left.bind (run row14881Orientation.signs 2 0x54b151b8)) = box14881_8_gram45_run0 := by decide +kernel

private theorem box14881_8_gram45_run : box14881_8_gram44_left.bind (run row14881Orientation.signs 2 0x54b151b8) = box14881_8_gram45_run0 :=
  box14881_8_gram45_run0_eq

private def box14881_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram45_run0 0 0 3 11 (-74823266510486) false).map Grid.toRows)
private def box14881_8_gram45_left : Option (Grid 12) := box14881_8_gram45_leftRows.map Grid.ofRows
private theorem box14881_8_gram45_left_eq : splitChild? row14881Orientation.signs box14881_8_gram45_run0 0 0 3 11 (-74823266510486) false = box14881_8_gram45_left := by decide +kernel

private def box14881_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram45_run0 0 0 3 11 (-74823266510486) true).map Grid.toRows)
private def box14881_8_gram45_right : Option (Grid 12) := box14881_8_gram45_rightRows.map Grid.ofRows
private theorem box14881_8_gram45_right_eq : splitChild? row14881Orientation.signs box14881_8_gram45_run0 0 0 3 11 (-74823266510486) true = box14881_8_gram45_right := by decide +kernel

private def box14881_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram45_left.bind (run row14881Orientation.signs 32 0x217661b4b6536453725365436180218064a996b786b794a682b5967563756084b6536453b253653232b096b786b7b6756375b253b6926592615294b092b032b02130b253408132b096b76397b29595b375b354b351b397836573807392b053b8b295928587b395b392b3b093b98343b1))).map Grid.toRows)
private def box14881_8_gram46_run0 : Option (Grid 12) := box14881_8_gram46_run0Rows.map Grid.ofRows
private theorem box14881_8_gram46_run0_eq : (box14881_8_gram45_left.bind (run row14881Orientation.signs 32 0x217661b4b6536453725365436180218064a996b786b794a682b5967563756084b6536453b253653232b096b786b7b6756375b253b6926592615294b092b032b02130b253408132b096b76397b29595b375b354b351b397836573807392b053b8b295928587b395b392b3b093b98343b1)) = box14881_8_gram46_run0 := by decide +kernel

private def box14881_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram46_run0.bind (run row14881Orientation.signs 24 0x217661b4b6536453725365436180218064a996b786b794a682b5967563756084b6536453b253653232b096b786b7b675))).map Grid.toRows)
private def box14881_8_gram46_run32 : Option (Grid 12) := box14881_8_gram46_run32Rows.map Grid.ofRows
private theorem box14881_8_gram46_run32_eq : (box14881_8_gram46_run0.bind (run row14881Orientation.signs 24 0x217661b4b6536453725365436180218064a996b786b794a682b5967563756084b6536453b253653232b096b786b7b675)) = box14881_8_gram46_run32 := by decide +kernel

private theorem box14881_8_gram46_run : box14881_8_gram45_left.bind (run row14881Orientation.signs 56 0x217661b4b6536453725365436180218064a996b786b794a682b5967563756084b6536453b253653232b096b786b7b6756375b253b6926592615294b092b032b02130b253408132b096b76397b29595b375b354b351b397836573807392b053b8b295928587b395b392b3b093b98343b1) = box14881_8_gram46_run32 :=
  run_from_eq row14881Orientation.signs 32 24 0x217661b4b6536453725365436180218064a996b786b794a682b5967563756084b6536453b253653232b096b786b7b6756375b253b6926592615294b092b032b02130b253408132b096b76397b29595b375b354b351b397836573807392b053b8b295928587b395b392b3b093b98343b1 box14881_8_gram46_run0_eq (box14881_8_gram46_run32_eq)

def box14881_8_gram46 : Tree 12 := .close 56 0x217661b4b6536453725365436180218064a996b786b794a682b5967563756084b6536453b253653232b096b786b7b6756375b253b6926592615294b092b032b02130b253408132b096b76397b29595b375b354b351b397836573807392b053b8b295928587b395b392b3b093b98343b1
private theorem box14881_8_gram46_checked : box14881_8_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram46_run (by decide +kernel)

private def box14881_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram45_right.bind (run row14881Orientation.signs 32 0x409894a696a4648064a996b786b794a696756084b653653232b0648064a996b786b7b675967563756084b653b25365326375659292b032b0648096b786b7b25332b0b295605292b095b375b392b397835073b25394b053b8b6976397b295928597b387b395b3b093b983))).map Grid.toRows)
private def box14881_8_gram47_run0 : Option (Grid 12) := box14881_8_gram47_run0Rows.map Grid.ofRows
private theorem box14881_8_gram47_run0_eq : (box14881_8_gram45_right.bind (run row14881Orientation.signs 32 0x409894a696a4648064a996b786b794a696756084b653653232b0648064a996b786b7b675967563756084b653b25365326375659292b032b0648096b786b7b25332b0b295605292b095b375b392b397835073b25394b053b8b6976397b295928597b387b395b3b093b983)) = box14881_8_gram47_run0 := by decide +kernel

private def box14881_8_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram47_run0.bind (run row14881Orientation.signs 21 0x409894a696a4648064a996b786b794a696756084b653653232b0648064a996b786b7b675967563756084))).map Grid.toRows)
private def box14881_8_gram47_run32 : Option (Grid 12) := box14881_8_gram47_run32Rows.map Grid.ofRows
private theorem box14881_8_gram47_run32_eq : (box14881_8_gram47_run0.bind (run row14881Orientation.signs 21 0x409894a696a4648064a996b786b794a696756084b653653232b0648064a996b786b7b675967563756084)) = box14881_8_gram47_run32 := by decide +kernel

private theorem box14881_8_gram47_run : box14881_8_gram45_right.bind (run row14881Orientation.signs 53 0x409894a696a4648064a996b786b794a696756084b653653232b0648064a996b786b7b675967563756084b653b25365326375659292b032b0648096b786b7b25332b0b295605292b095b375b392b397835073b25394b053b8b6976397b295928597b387b395b3b093b983) = box14881_8_gram47_run32 :=
  run_from_eq row14881Orientation.signs 32 21 0x409894a696a4648064a996b786b794a696756084b653653232b0648064a996b786b7b675967563756084b653b25365326375659292b032b0648096b786b7b25332b0b295605292b095b375b392b397835073b25394b053b8b6976397b295928597b387b395b3b093b983 box14881_8_gram47_run0_eq (box14881_8_gram47_run32_eq)

def box14881_8_gram47 : Tree 12 := .close 53 0x409894a696a4648064a996b786b794a696756084b653653232b0648064a996b786b7b675967563756084b653b25365326375659292b032b0648096b786b7b25332b0b295605292b095b375b392b397835073b25394b053b8b6976397b295928597b387b395b3b093b983
private theorem box14881_8_gram47_checked : box14881_8_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram47_run (by decide +kernel)

def box14881_8_gram45 : Tree 12 := .split 2 0x54b151b8 3 11 (-74823266510486) box14881_8_gram46 box14881_8_gram47
private theorem box14881_8_gram45_checked : box14881_8_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram45_run box14881_8_gram45_left_eq box14881_8_gram45_right_eq box14881_8_gram46_checked box14881_8_gram47_checked

private def box14881_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram44_right.bind (run row14881Orientation.signs 25 0x64a996b794a69675b6536453653263756532637563b7b692659292b0b25332b0b25394b032b0b29592b054b343b1b041b031))).map Grid.toRows)
private def box14881_8_gram48_run0 : Option (Grid 12) := box14881_8_gram48_run0Rows.map Grid.ofRows
private theorem box14881_8_gram48_run0_eq : (box14881_8_gram44_right.bind (run row14881Orientation.signs 25 0x64a996b794a69675b6536453653263756532637563b7b692659292b0b25332b0b25394b032b0b29592b054b343b1b041b031)) = box14881_8_gram48_run0 := by decide +kernel

private theorem box14881_8_gram48_run : box14881_8_gram44_right.bind (run row14881Orientation.signs 25 0x64a996b794a69675b6536453653263756532637563b7b692659292b0b25332b0b25394b032b0b29592b054b343b1b041b031) = box14881_8_gram48_run0 :=
  box14881_8_gram48_run0_eq

def box14881_8_gram48 : Tree 12 := .close 25 0x64a996b794a69675b6536453653263756532637563b7b692659292b0b25332b0b25394b032b0b29592b054b343b1b041b031
private theorem box14881_8_gram48_checked : box14881_8_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram48_run (by decide +kernel)

def box14881_8_gram44 : Tree 12 := .split 10 0x96b795b375b3978353b8928587b395b392b3b983 1 11 (129695679639358) box14881_8_gram45 box14881_8_gram48
private theorem box14881_8_gram44_checked : box14881_8_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram44_run box14881_8_gram44_left_eq box14881_8_gram44_right_eq box14881_8_gram45_checked box14881_8_gram48_checked

private def box14881_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram43_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759675b632653232b0648064a996b786b7b67596756375b2536052b632653294b032b063755073b253659292b032b096b76397b097b295b67592b397839573659292b075b896b7b097b38787b395b3b25353b7b397928597b395b392b3b083b973))).map Grid.toRows)
private def box14881_8_gram49_run0 : Option (Grid 12) := box14881_8_gram49_run0Rows.map Grid.ofRows
private theorem box14881_8_gram49_run0_eq : (box14881_8_gram43_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759675b632653232b0648064a996b786b7b67596756375b2536052b632653294b032b063755073b253659292b032b096b76397b097b295b67592b397839573659292b075b896b7b097b38787b395b3b25353b7b397928597b395b392b3b083b973)) = box14881_8_gram49_run0 := by decide +kernel

private def box14881_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram49_run0.bind (run row14881Orientation.signs 20 0x64a996b794a6b6759675b632653232b0648064a996b786b7b67596756375b2536052b632653294b0))).map Grid.toRows)
private def box14881_8_gram49_run32 : Option (Grid 12) := box14881_8_gram49_run32Rows.map Grid.ofRows
private theorem box14881_8_gram49_run32_eq : (box14881_8_gram49_run0.bind (run row14881Orientation.signs 20 0x64a996b794a6b6759675b632653232b0648064a996b786b7b67596756375b2536052b632653294b0)) = box14881_8_gram49_run32 := by decide +kernel

private theorem box14881_8_gram49_run : box14881_8_gram43_right.bind (run row14881Orientation.signs 52 0x64a996b794a6b6759675b632653232b0648064a996b786b7b67596756375b2536052b632653294b032b063755073b253659292b032b096b76397b097b295b67592b397839573659292b075b896b7b097b38787b395b3b25353b7b397928597b395b392b3b083b973) = box14881_8_gram49_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0x64a996b794a6b6759675b632653232b0648064a996b786b7b67596756375b2536052b632653294b032b063755073b253659292b032b096b76397b097b295b67592b397839573659292b075b896b7b097b38787b395b3b25353b7b397928597b395b392b3b083b973 box14881_8_gram49_run0_eq (box14881_8_gram49_run32_eq)

def box14881_8_gram49 : Tree 12 := .close 52 0x64a996b794a6b6759675b632653232b0648064a996b786b7b67596756375b2536052b632653294b032b063755073b253659292b032b096b76397b097b295b67592b397839573659292b075b896b7b097b38787b395b3b25353b7b397928597b395b392b3b083b973
private theorem box14881_8_gram49_checked : box14881_8_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram49_run (by decide +kernel)

def box14881_8_gram43 : Tree 12 := .split 1 0xb041 3 11 (-69234175058070) box14881_8_gram44 box14881_8_gram49
private theorem box14881_8_gram43_checked : box14881_8_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram43_run box14881_8_gram43_left_eq box14881_8_gram43_right_eq box14881_8_gram44_checked box14881_8_gram49_checked

def box14881_8_gram35 : Tree 12 := .split 1 0xb397 1 11 (120793662858802) box14881_8_gram36 box14881_8_gram43
private theorem box14881_8_gram35_checked : box14881_8_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram35_run box14881_8_gram35_left_eq box14881_8_gram35_right_eq box14881_8_gram36_checked box14881_8_gram43_checked

def box14881_8_gram13 : Tree 12 := .split 0 0x0 3 11 (-80412357962901) box14881_8_gram14 box14881_8_gram35
private theorem box14881_8_gram13_checked : box14881_8_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box14881_8_gram13_run box14881_8_gram13_left_eq box14881_8_gram13_right_eq box14881_8_gram14_checked box14881_8_gram35_checked

private def box14881_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram12_right.bind (run row14881Orientation.signs 2 0xb397b041))).map Grid.toRows)
private def box14881_8_gram50_run0 : Option (Grid 12) := box14881_8_gram50_run0Rows.map Grid.ofRows
private theorem box14881_8_gram50_run0_eq : (box14881_8_gram12_right.bind (run row14881Orientation.signs 2 0xb397b041)) = box14881_8_gram50_run0 := by decide +kernel

private theorem box14881_8_gram50_run : box14881_8_gram12_right.bind (run row14881Orientation.signs 2 0xb397b041) = box14881_8_gram50_run0 :=
  box14881_8_gram50_run0_eq

private def box14881_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram50_run0 0 0 3 11 (-82456128453599) false).map Grid.toRows)
private def box14881_8_gram50_left : Option (Grid 12) := box14881_8_gram50_leftRows.map Grid.ofRows
private theorem box14881_8_gram50_left_eq : splitChild? row14881Orientation.signs box14881_8_gram50_run0 0 0 3 11 (-82456128453599) false = box14881_8_gram50_left := by decide +kernel

private def box14881_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram50_run0 0 0 3 11 (-82456128453599) true).map Grid.toRows)
private def box14881_8_gram50_right : Option (Grid 12) := box14881_8_gram50_rightRows.map Grid.ofRows
private theorem box14881_8_gram50_right_eq : splitChild? row14881Orientation.signs box14881_8_gram50_run0 0 0 3 11 (-82456128453599) true = box14881_8_gram50_right := by decide +kernel

private def box14881_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram50_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_8_gram51_run0 : Option (Grid 12) := box14881_8_gram51_run0Rows.map Grid.ofRows
private theorem box14881_8_gram51_run0_eq : (box14881_8_gram50_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_8_gram51_run0 := by decide +kernel

private theorem box14881_8_gram51_run : box14881_8_gram50_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_8_gram51_run0 :=
  box14881_8_gram51_run0_eq

def box14881_8_gram51 : Tree 12 := .close 1 0xb031
private theorem box14881_8_gram51_checked : box14881_8_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram51_run (by decide +kernel)

private def box14881_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram50_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973))).map Grid.toRows)
private def box14881_8_gram52_run0 : Option (Grid 12) := box14881_8_gram52_run0Rows.map Grid.ofRows
private theorem box14881_8_gram52_run0_eq : (box14881_8_gram50_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973)) = box14881_8_gram52_run0 := by decide +kernel

private theorem box14881_8_gram52_run : box14881_8_gram50_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973) = box14881_8_gram52_run0 :=
  box14881_8_gram52_run0_eq

private def box14881_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram52_run0 0 0 3 11 (-69948792728513) false).map Grid.toRows)
private def box14881_8_gram52_left : Option (Grid 12) := box14881_8_gram52_leftRows.map Grid.ofRows
private theorem box14881_8_gram52_left_eq : splitChild? row14881Orientation.signs box14881_8_gram52_run0 0 0 3 11 (-69948792728513) false = box14881_8_gram52_left := by decide +kernel

private def box14881_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_8_gram52_run0 0 0 3 11 (-69948792728513) true).map Grid.toRows)
private def box14881_8_gram52_right : Option (Grid 12) := box14881_8_gram52_rightRows.map Grid.ofRows
private theorem box14881_8_gram52_right_eq : splitChild? row14881Orientation.signs box14881_8_gram52_run0 0 0 3 11 (-69948792728513) true = box14881_8_gram52_right := by decide +kernel

private def box14881_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram52_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_8_gram53_run0 : Option (Grid 12) := box14881_8_gram53_run0Rows.map Grid.ofRows
private theorem box14881_8_gram53_run0_eq : (box14881_8_gram52_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_8_gram53_run0 := by decide +kernel

private theorem box14881_8_gram53_run : box14881_8_gram52_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_8_gram53_run0 :=
  box14881_8_gram53_run0_eq

def box14881_8_gram53 : Tree 12 := .close 1 0xb031
private theorem box14881_8_gram53_checked : box14881_8_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box14881_8_gram53_run (by decide +kernel)

private def box14881_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram52_right.bind (run row14881Orientation.signs 32 0x64a996b794b794a6b6759675647595b374b354b3b653653243b132b0648096b786b7b397b6756375b19397839183b253b69265926052748192b032b075b896b7b67587b395b392b381b371b3b2536592b03192b032b095b875b8509896b753b7b3976397b097b29597b387b395b392b3b193b973))).map Grid.toRows)
private def box14881_8_gram54_run0 : Option (Grid 12) := box14881_8_gram54_run0Rows.map Grid.ofRows
private theorem box14881_8_gram54_run0_eq : (box14881_8_gram52_right.bind (run row14881Orientation.signs 32 0x64a996b794b794a6b6759675647595b374b354b3b653653243b132b0648096b786b7b397b6756375b19397839183b253b69265926052748192b032b075b896b7b67587b395b392b381b371b3b2536592b03192b032b095b875b8509896b753b7b3976397b097b29597b387b395b392b3b193b973)) = box14881_8_gram54_run0 := by decide +kernel

private def box14881_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_8_gram54_run0.bind (run row14881Orientation.signs 26 0x64a996b794b794a6b6759675647595b374b354b3b653653243b132b0648096b786b7b397b6756375b19397839183b253b6926592))).map Grid.toRows)
private def box14881_8_gram54_run32 : Option (Grid 12) := box14881_8_gram54_run32Rows.map Grid.ofRows
private theorem box14881_8_gram54_run32_eq : (box14881_8_gram54_run0.bind (run row14881Orientation.signs 26 0x64a996b794b794a6b6759675647595b374b354b3b653653243b132b0648096b786b7b397b6756375b19397839183b253b6926592)) = box14881_8_gram54_run32 := by decide +kernel

private theorem box14881_8_gram54_run : box14881_8_gram52_right.bind (run row14881Orientation.signs 58 0x64a996b794b794a6b6759675647595b374b354b3b653653243b132b0648096b786b7b397b6756375b19397839183b253b69265926052748192b032b075b896b7b67587b395b392b381b371b3b2536592b03192b032b095b875b8509896b753b7b3976397b097b29597b387b395b392b3b193b973) = box14881_8_gram54_run32 :=
  run_from_eq row14881Orientation.signs 32 26 0x64a996b794b794a6b6759675647595b374b354b3b653653243b132b0648096b786b7b397b6756375b19397839183b253b69265926052748192b032b075b896b7b67587b395b392b381b371b3b2536592b03192b032b095b875b8509896b753b7b3976397b097b29597b387b395b392b3b193b973 box14881_8_gram54_run0_eq (box14881_8_gram54_run32_eq)

def box14881_8_gram54 : Tree 12 := .close 58 0x64a996b794b794a6b6759675647595b374b354b3b653653243b132b0648096b786b7b397b6756375b19397839183b253b69265926052748192b032b075b896b7b67587b395b392b381b371b3b2536592b03192b032b095b875b8509896b753b7b3976397b097b29597b387b395b392b3b193b973
private theorem box14881_8_gram54_checked : box14881_8_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box14881_8_gram54_run (by decide +kernel)

def box14881_8_gram52 : Tree 12 := .split 9 0x92b053b8b397b0979783928587b395b3b973 3 11 (-69948792728513) box14881_8_gram53 box14881_8_gram54
private theorem box14881_8_gram52_checked : box14881_8_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram52_run box14881_8_gram52_left_eq box14881_8_gram52_right_eq box14881_8_gram53_checked box14881_8_gram54_checked

def box14881_8_gram50 : Tree 12 := .split 2 0xb397b041 3 11 (-82456128453599) box14881_8_gram51 box14881_8_gram52
private theorem box14881_8_gram50_checked : box14881_8_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram50_run box14881_8_gram50_left_eq box14881_8_gram50_right_eq box14881_8_gram51_checked box14881_8_gram52_checked

def box14881_8_gram12 : Tree 12 := .split 0 0x0 1 11 (138597696419915) box14881_8_gram13 box14881_8_gram50
private theorem box14881_8_gram12_checked : box14881_8_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram12_run box14881_8_gram12_left_eq box14881_8_gram12_right_eq box14881_8_gram13_checked box14881_8_gram50_checked

def box14881_8_gram10 : Tree 12 := .split 0 0x0 3 11 (-108080510738158) box14881_8_gram11 box14881_8_gram12
theorem box14881_8_gram10_checked : box14881_8_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_8_gram10_run box14881_8_gram10_left_eq box14881_8_gram10_right_eq box14881_8_gram11_checked box14881_8_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
