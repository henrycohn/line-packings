module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box07.Bounds

/-! # Gram checks for row 14881 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_7_gram10_run : box14881_7_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram0_right

private def box14881_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram0_right 0 0 3 11 (-106898750982892) false).map Grid.toRows)
private def box14881_7_gram10_left : Option (Grid 12) := box14881_7_gram10_leftRows.map Grid.ofRows
private theorem box14881_7_gram10_left_eq : splitChild? row14881Orientation.signs box14881_7_gram0_right 0 0 3 11 (-106898750982892) false = box14881_7_gram10_left := by decide +kernel

private def box14881_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram0_right 0 0 3 11 (-106898750982892) true).map Grid.toRows)
private def box14881_7_gram10_right : Option (Grid 12) := box14881_7_gram10_rightRows.map Grid.ofRows
private theorem box14881_7_gram10_right_eq : splitChild? row14881Orientation.signs box14881_7_gram0_right 0 0 3 11 (-106898750982892) true = box14881_7_gram10_right := by decide +kernel

private def box14881_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram10_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_7_gram11_run0 : Option (Grid 12) := box14881_7_gram11_run0Rows.map Grid.ofRows
private theorem box14881_7_gram11_run0_eq : (box14881_7_gram10_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_7_gram11_run0 := by decide +kernel

private theorem box14881_7_gram11_run : box14881_7_gram10_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_7_gram11_run0 :=
  box14881_7_gram11_run0_eq

def box14881_7_gram11 : Tree 12 := .close 1 0xb031
private theorem box14881_7_gram11_checked : box14881_7_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram11_run (by decide +kernel)

private theorem box14881_7_gram12_run : box14881_7_gram10_right.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram10_right :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram10_right

private def box14881_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram10_right 0 0 1 11 (139970068568831) false).map Grid.toRows)
private def box14881_7_gram12_left : Option (Grid 12) := box14881_7_gram12_leftRows.map Grid.ofRows
private theorem box14881_7_gram12_left_eq : splitChild? row14881Orientation.signs box14881_7_gram10_right 0 0 1 11 (139970068568831) false = box14881_7_gram12_left := by decide +kernel

private def box14881_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram10_right 0 0 1 11 (139970068568831) true).map Grid.toRows)
private def box14881_7_gram12_right : Option (Grid 12) := box14881_7_gram12_rightRows.map Grid.ofRows
private theorem box14881_7_gram12_right_eq : splitChild? row14881Orientation.signs box14881_7_gram10_right 0 0 1 11 (139970068568831) true = box14881_7_gram12_right := by decide +kernel

private theorem box14881_7_gram13_run : box14881_7_gram12_left.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram12_left :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram12_left

private def box14881_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram12_left 0 0 3 11 (-79386997260167) false).map Grid.toRows)
private def box14881_7_gram13_left : Option (Grid 12) := box14881_7_gram13_leftRows.map Grid.ofRows
private theorem box14881_7_gram13_left_eq : splitChild? row14881Orientation.signs box14881_7_gram12_left 0 0 3 11 (-79386997260167) false = box14881_7_gram13_left := by decide +kernel

private def box14881_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram12_left 0 0 3 11 (-79386997260167) true).map Grid.toRows)
private def box14881_7_gram13_right : Option (Grid 12) := box14881_7_gram13_rightRows.map Grid.ofRows
private theorem box14881_7_gram13_right_eq : splitChild? row14881Orientation.signs box14881_7_gram12_left 0 0 3 11 (-79386997260167) true = box14881_7_gram13_right := by decide +kernel

private theorem box14881_7_gram14_run : box14881_7_gram13_left.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram13_left :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram13_left

private def box14881_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram13_left 0 0 1 11 (122245724774993) false).map Grid.toRows)
private def box14881_7_gram14_left : Option (Grid 12) := box14881_7_gram14_leftRows.map Grid.ofRows
private theorem box14881_7_gram14_left_eq : splitChild? row14881Orientation.signs box14881_7_gram13_left 0 0 1 11 (122245724774993) false = box14881_7_gram14_left := by decide +kernel

private def box14881_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram13_left 0 0 1 11 (122245724774993) true).map Grid.toRows)
private def box14881_7_gram14_right : Option (Grid 12) := box14881_7_gram14_rightRows.map Grid.ofRows
private theorem box14881_7_gram14_right_eq : splitChild? row14881Orientation.signs box14881_7_gram13_left 0 0 1 11 (122245724774993) true = box14881_7_gram14_right := by decide +kernel

private theorem box14881_7_gram15_run : box14881_7_gram14_left.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram14_left :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram14_left

private def box14881_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram14_left 0 0 3 11 (-93142874121530) false).map Grid.toRows)
private def box14881_7_gram15_left : Option (Grid 12) := box14881_7_gram15_leftRows.map Grid.ofRows
private theorem box14881_7_gram15_left_eq : splitChild? row14881Orientation.signs box14881_7_gram14_left 0 0 3 11 (-93142874121530) false = box14881_7_gram15_left := by decide +kernel

private def box14881_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram14_left 0 0 3 11 (-93142874121530) true).map Grid.toRows)
private def box14881_7_gram15_right : Option (Grid 12) := box14881_7_gram15_rightRows.map Grid.ofRows
private theorem box14881_7_gram15_right_eq : splitChild? row14881Orientation.signs box14881_7_gram14_left 0 0 3 11 (-93142874121530) true = box14881_7_gram15_right := by decide +kernel

private def box14881_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram15_left.bind (run row14881Orientation.signs 14 0x408184b09173b05297838073507375b853b8a59887b395b3b093b983))).map Grid.toRows)
private def box14881_7_gram16_run0 : Option (Grid 12) := box14881_7_gram16_run0Rows.map Grid.ofRows
private theorem box14881_7_gram16_run0_eq : (box14881_7_gram15_left.bind (run row14881Orientation.signs 14 0x408184b09173b05297838073507375b853b8a59887b395b3b093b983)) = box14881_7_gram16_run0 := by decide +kernel

private theorem box14881_7_gram16_run : box14881_7_gram15_left.bind (run row14881Orientation.signs 14 0x408184b09173b05297838073507375b853b8a59887b395b3b093b983) = box14881_7_gram16_run0 :=
  box14881_7_gram16_run0_eq

private def box14881_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram16_run0 0 0 1 11 (113383552878074) false).map Grid.toRows)
private def box14881_7_gram16_left : Option (Grid 12) := box14881_7_gram16_leftRows.map Grid.ofRows
private theorem box14881_7_gram16_left_eq : splitChild? row14881Orientation.signs box14881_7_gram16_run0 0 0 1 11 (113383552878074) false = box14881_7_gram16_left := by decide +kernel

private def box14881_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram16_run0 0 0 1 11 (113383552878074) true).map Grid.toRows)
private def box14881_7_gram16_right : Option (Grid 12) := box14881_7_gram16_rightRows.map Grid.ofRows
private theorem box14881_7_gram16_right_eq : splitChild? row14881Orientation.signs box14881_7_gram16_run0 0 0 1 11 (113383552878074) true = box14881_7_gram16_right := by decide +kernel

private def box14881_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram16_left.bind (run row14881Orientation.signs 5 0x7481408194b084b09480))).map Grid.toRows)
private def box14881_7_gram17_run0 : Option (Grid 12) := box14881_7_gram17_run0Rows.map Grid.ofRows
private theorem box14881_7_gram17_run0_eq : (box14881_7_gram16_left.bind (run row14881Orientation.signs 5 0x7481408194b084b09480)) = box14881_7_gram17_run0 := by decide +kernel

private theorem box14881_7_gram17_run : box14881_7_gram16_left.bind (run row14881Orientation.signs 5 0x7481408194b084b09480) = box14881_7_gram17_run0 :=
  box14881_7_gram17_run0_eq

private def box14881_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram17_run0 0 0 3 11 (-100020812552211) false).map Grid.toRows)
private def box14881_7_gram17_left : Option (Grid 12) := box14881_7_gram17_leftRows.map Grid.ofRows
private theorem box14881_7_gram17_left_eq : splitChild? row14881Orientation.signs box14881_7_gram17_run0 0 0 3 11 (-100020812552211) false = box14881_7_gram17_left := by decide +kernel

private def box14881_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram17_run0 0 0 3 11 (-100020812552211) true).map Grid.toRows)
private def box14881_7_gram17_right : Option (Grid 12) := box14881_7_gram17_rightRows.map Grid.ofRows
private theorem box14881_7_gram17_right_eq : splitChild? row14881Orientation.signs box14881_7_gram17_run0 0 0 3 11 (-100020812552211) true = box14881_7_gram17_right := by decide +kernel

private def box14881_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram17_left.bind (run row14881Orientation.signs 20 0xa276a795a295729595b375b39783a54392b0b25053b89285a39487b354b392b3b98350b243b1b031))).map Grid.toRows)
private def box14881_7_gram18_run0 : Option (Grid 12) := box14881_7_gram18_run0Rows.map Grid.ofRows
private theorem box14881_7_gram18_run0_eq : (box14881_7_gram17_left.bind (run row14881Orientation.signs 20 0xa276a795a295729595b375b39783a54392b0b25053b89285a39487b354b392b3b98350b243b1b031)) = box14881_7_gram18_run0 := by decide +kernel

private theorem box14881_7_gram18_run : box14881_7_gram17_left.bind (run row14881Orientation.signs 20 0xa276a795a295729595b375b39783a54392b0b25053b89285a39487b354b392b3b98350b243b1b031) = box14881_7_gram18_run0 :=
  box14881_7_gram18_run0_eq

def box14881_7_gram18 : Tree 12 := .close 20 0xa276a795a295729595b375b39783a54392b0b25053b89285a39487b354b392b3b98350b243b1b031
private theorem box14881_7_gram18_checked : box14881_7_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram18_run (by decide +kernel)

private def box14881_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram17_right.bind (run row14881Orientation.signs 32 0x42a994b7a276a795a29592b37253a543a59274b154b142b192b042b032b0218032b882b5b295a39495b375b354b351939783807394b092b053b8a598b295928587b395b392b390b3b983b08343b1))).map Grid.toRows)
private def box14881_7_gram19_run0 : Option (Grid 12) := box14881_7_gram19_run0Rows.map Grid.ofRows
private theorem box14881_7_gram19_run0_eq : (box14881_7_gram17_right.bind (run row14881Orientation.signs 32 0x42a994b7a276a795a29592b37253a543a59274b154b142b192b042b032b0218032b882b5b295a39495b375b354b351939783807394b092b053b8a598b295928587b395b392b390b3b983b08343b1)) = box14881_7_gram19_run0 := by decide +kernel

private def box14881_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram19_run0.bind (run row14881Orientation.signs 7 0x42a994b7a276a795a29592b37253))).map Grid.toRows)
private def box14881_7_gram19_run32 : Option (Grid 12) := box14881_7_gram19_run32Rows.map Grid.ofRows
private theorem box14881_7_gram19_run32_eq : (box14881_7_gram19_run0.bind (run row14881Orientation.signs 7 0x42a994b7a276a795a29592b37253)) = box14881_7_gram19_run32 := by decide +kernel

private theorem box14881_7_gram19_run : box14881_7_gram17_right.bind (run row14881Orientation.signs 39 0x42a994b7a276a795a29592b37253a543a59274b154b142b192b042b032b0218032b882b5b295a39495b375b354b351939783807394b092b053b8a598b295928587b395b392b390b3b983b08343b1) = box14881_7_gram19_run32 :=
  run_from_eq row14881Orientation.signs 32 7 0x42a994b7a276a795a29592b37253a543a59274b154b142b192b042b032b0218032b882b5b295a39495b375b354b351939783807394b092b053b8a598b295928587b395b392b390b3b983b08343b1 box14881_7_gram19_run0_eq (box14881_7_gram19_run32_eq)

def box14881_7_gram19 : Tree 12 := .close 39 0x42a994b7a276a795a29592b37253a543a59274b154b142b192b042b032b0218032b882b5b295a39495b375b354b351939783807394b092b053b8a598b295928587b395b392b390b3b983b08343b1
private theorem box14881_7_gram19_checked : box14881_7_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram19_run (by decide +kernel)

def box14881_7_gram17 : Tree 12 := .split 5 0x7481408194b084b09480 3 11 (-100020812552211) box14881_7_gram18 box14881_7_gram19
private theorem box14881_7_gram17_checked : box14881_7_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram17_run box14881_7_gram17_left_eq box14881_7_gram17_right_eq box14881_7_gram18_checked box14881_7_gram19_checked

private def box14881_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram16_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_7_gram20_run0 : Option (Grid 12) := box14881_7_gram20_run0Rows.map Grid.ofRows
private theorem box14881_7_gram20_run0_eq : (box14881_7_gram16_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_7_gram20_run0 := by decide +kernel

private theorem box14881_7_gram20_run : box14881_7_gram16_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_7_gram20_run0 :=
  box14881_7_gram20_run0_eq

def box14881_7_gram20 : Tree 12 := .close 1 0xb031
private theorem box14881_7_gram20_checked : box14881_7_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram20_run (by decide +kernel)

def box14881_7_gram16 : Tree 12 := .split 14 0x408184b09173b05297838073507375b853b8a59887b395b3b093b983 1 11 (113383552878074) box14881_7_gram17 box14881_7_gram20
private theorem box14881_7_gram16_checked : box14881_7_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram16_run box14881_7_gram16_left_eq box14881_7_gram16_right_eq box14881_7_gram17_checked box14881_7_gram20_checked

private def box14881_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram15_right.bind (run row14881Orientation.signs 3 0x807353b887b3))).map Grid.toRows)
private def box14881_7_gram21_run0 : Option (Grid 12) := box14881_7_gram21_run0Rows.map Grid.ofRows
private theorem box14881_7_gram21_run0_eq : (box14881_7_gram15_right.bind (run row14881Orientation.signs 3 0x807353b887b3)) = box14881_7_gram21_run0 := by decide +kernel

private theorem box14881_7_gram21_run : box14881_7_gram15_right.bind (run row14881Orientation.signs 3 0x807353b887b3) = box14881_7_gram21_run0 :=
  box14881_7_gram21_run0_eq

private def box14881_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram21_run0 0 0 1 11 (113383552878074) false).map Grid.toRows)
private def box14881_7_gram21_left : Option (Grid 12) := box14881_7_gram21_leftRows.map Grid.ofRows
private theorem box14881_7_gram21_left_eq : splitChild? row14881Orientation.signs box14881_7_gram21_run0 0 0 1 11 (113383552878074) false = box14881_7_gram21_left := by decide +kernel

private def box14881_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram21_run0 0 0 1 11 (113383552878074) true).map Grid.toRows)
private def box14881_7_gram21_right : Option (Grid 12) := box14881_7_gram21_rightRows.map Grid.ofRows
private theorem box14881_7_gram21_right_eq : splitChild? row14881Orientation.signs box14881_7_gram21_run0 0 0 1 11 (113383552878074) true = box14881_7_gram21_right := by decide +kernel

private def box14881_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram21_left.bind (run row14881Orientation.signs 2 0x84b1b081))).map Grid.toRows)
private def box14881_7_gram22_run0 : Option (Grid 12) := box14881_7_gram22_run0Rows.map Grid.ofRows
private theorem box14881_7_gram22_run0_eq : (box14881_7_gram21_left.bind (run row14881Orientation.signs 2 0x84b1b081)) = box14881_7_gram22_run0 := by decide +kernel

private theorem box14881_7_gram22_run : box14881_7_gram21_left.bind (run row14881Orientation.signs 2 0x84b1b081) = box14881_7_gram22_run0 :=
  box14881_7_gram22_run0_eq

private def box14881_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram22_run0 0 0 3 11 (-86264935690849) false).map Grid.toRows)
private def box14881_7_gram22_left : Option (Grid 12) := box14881_7_gram22_leftRows.map Grid.ofRows
private theorem box14881_7_gram22_left_eq : splitChild? row14881Orientation.signs box14881_7_gram22_run0 0 0 3 11 (-86264935690849) false = box14881_7_gram22_left := by decide +kernel

private def box14881_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram22_run0 0 0 3 11 (-86264935690849) true).map Grid.toRows)
private def box14881_7_gram22_right : Option (Grid 12) := box14881_7_gram22_rightRows.map Grid.ofRows
private theorem box14881_7_gram22_right_eq : splitChild? row14881Orientation.signs box14881_7_gram22_run0 0 0 3 11 (-86264935690849) true = box14881_7_gram22_right := by decide +kernel

private def box14881_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram22_left.bind (run row14881Orientation.signs 32 0x864282b142b142b064808640213064a932b896b786b782b5b695b6759675b2536592965260526032408192b032b096b794b7b29595b375b397838073507374b1748192b075b853b8b295928587b395b392b390b3b983b073))).map Grid.toRows)
private def box14881_7_gram23_run0 : Option (Grid 12) := box14881_7_gram23_run0Rows.map Grid.ofRows
private theorem box14881_7_gram23_run0_eq : (box14881_7_gram22_left.bind (run row14881Orientation.signs 32 0x864282b142b142b064808640213064a932b896b786b782b5b695b6759675b2536592965260526032408192b032b096b794b7b29595b375b397838073507374b1748192b075b853b8b295928587b395b392b390b3b983b073)) = box14881_7_gram23_run0 := by decide +kernel

private def box14881_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram23_run0.bind (run row14881Orientation.signs 12 0x864282b142b142b064808640213064a932b896b786b782b5))).map Grid.toRows)
private def box14881_7_gram23_run32 : Option (Grid 12) := box14881_7_gram23_run32Rows.map Grid.ofRows
private theorem box14881_7_gram23_run32_eq : (box14881_7_gram23_run0.bind (run row14881Orientation.signs 12 0x864282b142b142b064808640213064a932b896b786b782b5)) = box14881_7_gram23_run32 := by decide +kernel

private theorem box14881_7_gram23_run : box14881_7_gram22_left.bind (run row14881Orientation.signs 44 0x864282b142b142b064808640213064a932b896b786b782b5b695b6759675b2536592965260526032408192b032b096b794b7b29595b375b397838073507374b1748192b075b853b8b295928587b395b392b390b3b983b073) = box14881_7_gram23_run32 :=
  run_from_eq row14881Orientation.signs 32 12 0x864282b142b142b064808640213064a932b896b786b782b5b695b6759675b2536592965260526032408192b032b096b794b7b29595b375b397838073507374b1748192b075b853b8b295928587b395b392b390b3b983b073 box14881_7_gram23_run0_eq (box14881_7_gram23_run32_eq)

def box14881_7_gram23 : Tree 12 := .close 44 0x864282b142b142b064808640213064a932b896b786b782b5b695b6759675b2536592965260526032408192b032b096b794b7b29595b375b397838073507374b1748192b075b853b8b295928587b395b392b390b3b983b073
private theorem box14881_7_gram23_checked : box14881_7_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram23_run (by decide +kernel)

private def box14881_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram22_right.bind (run row14881Orientation.signs 32 0x94a69675647596a4645354b2653242b142b032b0213064a932b882b596756375b253659292b032b094b743b76397b29595b375b3978374b1748192b053b896b7928597b387b395b392b3b983b073))).map Grid.toRows)
private def box14881_7_gram24_run0 : Option (Grid 12) := box14881_7_gram24_run0Rows.map Grid.ofRows
private theorem box14881_7_gram24_run0_eq : (box14881_7_gram22_right.bind (run row14881Orientation.signs 32 0x94a69675647596a4645354b2653242b142b032b0213064a932b882b596756375b253659292b032b094b743b76397b29595b375b3978374b1748192b053b896b7928597b387b395b392b3b983b073)) = box14881_7_gram24_run0 := by decide +kernel

private def box14881_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram24_run0.bind (run row14881Orientation.signs 7 0x94a69675647596a4645354b26532))).map Grid.toRows)
private def box14881_7_gram24_run32 : Option (Grid 12) := box14881_7_gram24_run32Rows.map Grid.ofRows
private theorem box14881_7_gram24_run32_eq : (box14881_7_gram24_run0.bind (run row14881Orientation.signs 7 0x94a69675647596a4645354b26532)) = box14881_7_gram24_run32 := by decide +kernel

private theorem box14881_7_gram24_run : box14881_7_gram22_right.bind (run row14881Orientation.signs 39 0x94a69675647596a4645354b2653242b142b032b0213064a932b882b596756375b253659292b032b094b743b76397b29595b375b3978374b1748192b053b896b7928597b387b395b392b3b983b073) = box14881_7_gram24_run32 :=
  run_from_eq row14881Orientation.signs 32 7 0x94a69675647596a4645354b2653242b142b032b0213064a932b882b596756375b253659292b032b094b743b76397b29595b375b3978374b1748192b053b896b7928597b387b395b392b3b983b073 box14881_7_gram24_run0_eq (box14881_7_gram24_run32_eq)

def box14881_7_gram24 : Tree 12 := .close 39 0x94a69675647596a4645354b2653242b142b032b0213064a932b882b596756375b253659292b032b094b743b76397b29595b375b3978374b1748192b053b896b7928597b387b395b392b3b983b073
private theorem box14881_7_gram24_checked : box14881_7_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram24_run (by decide +kernel)

def box14881_7_gram22 : Tree 12 := .split 2 0x84b1b081 3 11 (-86264935690849) box14881_7_gram23 box14881_7_gram24
private theorem box14881_7_gram22_checked : box14881_7_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram22_run box14881_7_gram22_left_eq box14881_7_gram22_right_eq box14881_7_gram23_checked box14881_7_gram24_checked

private def box14881_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram21_right.bind (run row14881Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box14881_7_gram25_run0 : Option (Grid 12) := box14881_7_gram25_run0Rows.map Grid.ofRows
private theorem box14881_7_gram25_run0_eq : (box14881_7_gram21_right.bind (run row14881Orientation.signs 1 0x43b1)) = box14881_7_gram25_run0 := by decide +kernel

private theorem box14881_7_gram25_run : box14881_7_gram21_right.bind (run row14881Orientation.signs 1 0x43b1) = box14881_7_gram25_run0 :=
  box14881_7_gram25_run0_eq

private def box14881_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram25_run0 0 0 3 11 (-86264935690849) false).map Grid.toRows)
private def box14881_7_gram25_left : Option (Grid 12) := box14881_7_gram25_leftRows.map Grid.ofRows
private theorem box14881_7_gram25_left_eq : splitChild? row14881Orientation.signs box14881_7_gram25_run0 0 0 3 11 (-86264935690849) false = box14881_7_gram25_left := by decide +kernel

private def box14881_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram25_run0 0 0 3 11 (-86264935690849) true).map Grid.toRows)
private def box14881_7_gram25_right : Option (Grid 12) := box14881_7_gram25_rightRows.map Grid.ofRows
private theorem box14881_7_gram25_right_eq : splitChild? row14881Orientation.signs box14881_7_gram25_run0 0 0 3 11 (-86264935690849) true = box14881_7_gram25_right := by decide +kernel

private def box14881_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram25_left.bind (run row14881Orientation.signs 32 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965260526032408194b084b092b032b0b29590b3b05292b0b29595b39783b0838073507375b853b896b7928597b387b395b375b392b3b093b983b073))).map Grid.toRows)
private def box14881_7_gram26_run0 : Option (Grid 12) := box14881_7_gram26_run0Rows.map Grid.ofRows
private theorem box14881_7_gram26_run0_eq : (box14881_7_gram25_left.bind (run row14881Orientation.signs 32 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965260526032408194b084b092b032b0b29590b3b05292b0b29595b39783b0838073507375b853b896b7928597b387b395b375b392b3b093b983b073)) = box14881_7_gram26_run0 := by decide +kernel

private def box14881_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram26_run0.bind (run row14881Orientation.signs 15 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b253))).map Grid.toRows)
private def box14881_7_gram26_run32 : Option (Grid 12) := box14881_7_gram26_run32Rows.map Grid.ofRows
private theorem box14881_7_gram26_run32_eq : (box14881_7_gram26_run0.bind (run row14881Orientation.signs 15 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b253)) = box14881_7_gram26_run32 := by decide +kernel

private theorem box14881_7_gram26_run : box14881_7_gram25_left.bind (run row14881Orientation.signs 47 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965260526032408194b084b092b032b0b29590b3b05292b0b29595b39783b0838073507375b853b896b7928597b387b395b375b392b3b093b983b073) = box14881_7_gram26_run32 :=
  run_from_eq row14881Orientation.signs 32 15 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965260526032408194b084b092b032b0b29590b3b05292b0b29595b39783b0838073507375b853b896b7928597b387b395b375b392b3b093b983b073 box14881_7_gram26_run0_eq (box14881_7_gram26_run32_eq)

def box14881_7_gram26 : Tree 12 := .close 47 0x864242b142b064808640213064a932b896b786b782b5b695b6759675b25382536592965260526032408194b084b092b032b0b29590b3b05292b0b29595b39783b0838073507375b853b896b7928597b387b395b375b392b3b093b983b073
private theorem box14881_7_gram26_checked : box14881_7_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram26_run (by decide +kernel)

private def box14881_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram25_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a69675b6536453653294b032b06375b2536592b052605254b192b032b0b295519391735073b05292b096b76397b29595b375b39783507375b853b8928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_7_gram27_run0 : Option (Grid 12) := box14881_7_gram27_run0Rows.map Grid.ofRows
private theorem box14881_7_gram27_run0_eq : (box14881_7_gram25_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a69675b6536453653294b032b06375b2536592b052605254b192b032b0b295519391735073b05292b096b76397b29595b375b39783507375b853b8928587b395b392b3b093b983b073)) = box14881_7_gram27_run0 := by decide +kernel

private def box14881_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram27_run0.bind (run row14881Orientation.signs 9 0x864064a996b786b794a69675b65364536532))).map Grid.toRows)
private def box14881_7_gram27_run32 : Option (Grid 12) := box14881_7_gram27_run32Rows.map Grid.ofRows
private theorem box14881_7_gram27_run32_eq : (box14881_7_gram27_run0.bind (run row14881Orientation.signs 9 0x864064a996b786b794a69675b65364536532)) = box14881_7_gram27_run32 := by decide +kernel

private theorem box14881_7_gram27_run : box14881_7_gram25_right.bind (run row14881Orientation.signs 41 0x864064a996b786b794a69675b6536453653294b032b06375b2536592b052605254b192b032b0b295519391735073b05292b096b76397b29595b375b39783507375b853b8928587b395b392b3b093b983b073) = box14881_7_gram27_run32 :=
  run_from_eq row14881Orientation.signs 32 9 0x864064a996b786b794a69675b6536453653294b032b06375b2536592b052605254b192b032b0b295519391735073b05292b096b76397b29595b375b39783507375b853b8928587b395b392b3b093b983b073 box14881_7_gram27_run0_eq (box14881_7_gram27_run32_eq)

def box14881_7_gram27 : Tree 12 := .close 41 0x864064a996b786b794a69675b6536453653294b032b06375b2536592b052605254b192b032b0b295519391735073b05292b096b76397b29595b375b39783507375b853b8928587b395b392b3b093b983b073
private theorem box14881_7_gram27_checked : box14881_7_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram27_run (by decide +kernel)

def box14881_7_gram25 : Tree 12 := .split 1 0x43b1 3 11 (-86264935690849) box14881_7_gram26 box14881_7_gram27
private theorem box14881_7_gram25_checked : box14881_7_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram25_run box14881_7_gram25_left_eq box14881_7_gram25_right_eq box14881_7_gram26_checked box14881_7_gram27_checked

def box14881_7_gram21 : Tree 12 := .split 3 0x807353b887b3 1 11 (113383552878074) box14881_7_gram22 box14881_7_gram25
private theorem box14881_7_gram21_checked : box14881_7_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram21_run box14881_7_gram21_left_eq box14881_7_gram21_right_eq box14881_7_gram22_checked box14881_7_gram25_checked

def box14881_7_gram15 : Tree 12 := .split 0 0x0 3 11 (-93142874121530) box14881_7_gram16 box14881_7_gram21
private theorem box14881_7_gram15_checked : box14881_7_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram15_run box14881_7_gram15_left_eq box14881_7_gram15_right_eq box14881_7_gram16_checked box14881_7_gram21_checked

private theorem box14881_7_gram28_run : box14881_7_gram14_right.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram14_right :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram14_right

private def box14881_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram14_right 0 0 3 11 (-93142874121530) false).map Grid.toRows)
private def box14881_7_gram28_left : Option (Grid 12) := box14881_7_gram28_leftRows.map Grid.ofRows
private theorem box14881_7_gram28_left_eq : splitChild? row14881Orientation.signs box14881_7_gram14_right 0 0 3 11 (-93142874121530) false = box14881_7_gram28_left := by decide +kernel

private def box14881_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram14_right 0 0 3 11 (-93142874121530) true).map Grid.toRows)
private def box14881_7_gram28_right : Option (Grid 12) := box14881_7_gram28_rightRows.map Grid.ofRows
private theorem box14881_7_gram28_right_eq : splitChild? row14881Orientation.signs box14881_7_gram14_right 0 0 3 11 (-93142874121530) true = box14881_7_gram28_right := by decide +kernel

private def box14881_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram28_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_7_gram29_run0 : Option (Grid 12) := box14881_7_gram29_run0Rows.map Grid.ofRows
private theorem box14881_7_gram29_run0_eq : (box14881_7_gram28_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_7_gram29_run0 := by decide +kernel

private theorem box14881_7_gram29_run : box14881_7_gram28_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_7_gram29_run0 :=
  box14881_7_gram29_run0_eq

def box14881_7_gram29 : Tree 12 := .close 1 0xb031
private theorem box14881_7_gram29_checked : box14881_7_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram29_run (by decide +kernel)

private def box14881_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram28_right.bind (run row14881Orientation.signs 2 0x807387b3))).map Grid.toRows)
private def box14881_7_gram30_run0 : Option (Grid 12) := box14881_7_gram30_run0Rows.map Grid.ofRows
private theorem box14881_7_gram30_run0_eq : (box14881_7_gram28_right.bind (run row14881Orientation.signs 2 0x807387b3)) = box14881_7_gram30_run0 := by decide +kernel

private theorem box14881_7_gram30_run : box14881_7_gram28_right.bind (run row14881Orientation.signs 2 0x807387b3) = box14881_7_gram30_run0 :=
  box14881_7_gram30_run0_eq

private def box14881_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram30_run0 0 0 1 11 (131107896671912) false).map Grid.toRows)
private def box14881_7_gram30_left : Option (Grid 12) := box14881_7_gram30_leftRows.map Grid.ofRows
private theorem box14881_7_gram30_left_eq : splitChild? row14881Orientation.signs box14881_7_gram30_run0 0 0 1 11 (131107896671912) false = box14881_7_gram30_left := by decide +kernel

private def box14881_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram30_run0 0 0 1 11 (131107896671912) true).map Grid.toRows)
private def box14881_7_gram30_right : Option (Grid 12) := box14881_7_gram30_rightRows.map Grid.ofRows
private theorem box14881_7_gram30_right_eq : splitChild? row14881Orientation.signs box14881_7_gram30_run0 0 0 1 11 (131107896671912) true = box14881_7_gram30_right := by decide +kernel

private theorem box14881_7_gram31_run : box14881_7_gram30_left.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram30_left :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram30_left

private def box14881_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram30_left 0 0 3 11 (-86264935690849) false).map Grid.toRows)
private def box14881_7_gram31_left : Option (Grid 12) := box14881_7_gram31_leftRows.map Grid.ofRows
private theorem box14881_7_gram31_left_eq : splitChild? row14881Orientation.signs box14881_7_gram30_left 0 0 3 11 (-86264935690849) false = box14881_7_gram31_left := by decide +kernel

private def box14881_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram30_left 0 0 3 11 (-86264935690849) true).map Grid.toRows)
private def box14881_7_gram31_right : Option (Grid 12) := box14881_7_gram31_rightRows.map Grid.ofRows
private theorem box14881_7_gram31_right_eq : splitChild? row14881Orientation.signs box14881_7_gram30_left 0 0 3 11 (-86264935690849) true = box14881_7_gram31_right := by decide +kernel

private def box14881_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram31_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_7_gram32_run0 : Option (Grid 12) := box14881_7_gram32_run0Rows.map Grid.ofRows
private theorem box14881_7_gram32_run0_eq : (box14881_7_gram31_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_7_gram32_run0 := by decide +kernel

private theorem box14881_7_gram32_run : box14881_7_gram31_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_7_gram32_run0 :=
  box14881_7_gram32_run0_eq

def box14881_7_gram32 : Tree 12 := .close 1 0xb031
private theorem box14881_7_gram32_checked : box14881_7_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram32_run (by decide +kernel)

private def box14881_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram31_right.bind (run row14881Orientation.signs 32 0xb142218042a9a27682b5a795a295b2537253a543a59292b042b032b0b295a39495b375b354b381939783807394b092b0948053b8a598928587b395b392b391b390b3b98343b140b1b031))).map Grid.toRows)
private def box14881_7_gram33_run0 : Option (Grid 12) := box14881_7_gram33_run0Rows.map Grid.ofRows
private theorem box14881_7_gram33_run0_eq : (box14881_7_gram31_right.bind (run row14881Orientation.signs 32 0xb142218042a9a27682b5a795a295b2537253a543a59292b042b032b0b295a39495b375b354b381939783807394b092b0948053b8a598928587b395b392b391b390b3b98343b140b1b031)) = box14881_7_gram33_run0 := by decide +kernel

private def box14881_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram33_run0.bind (run row14881Orientation.signs 5 0xb142218042a9a27682b5))).map Grid.toRows)
private def box14881_7_gram33_run32 : Option (Grid 12) := box14881_7_gram33_run32Rows.map Grid.ofRows
private theorem box14881_7_gram33_run32_eq : (box14881_7_gram33_run0.bind (run row14881Orientation.signs 5 0xb142218042a9a27682b5)) = box14881_7_gram33_run32 := by decide +kernel

private theorem box14881_7_gram33_run : box14881_7_gram31_right.bind (run row14881Orientation.signs 37 0xb142218042a9a27682b5a795a295b2537253a543a59292b042b032b0b295a39495b375b354b381939783807394b092b0948053b8a598928587b395b392b391b390b3b98343b140b1b031) = box14881_7_gram33_run32 :=
  run_from_eq row14881Orientation.signs 32 5 0xb142218042a9a27682b5a795a295b2537253a543a59292b042b032b0b295a39495b375b354b381939783807394b092b0948053b8a598928587b395b392b391b390b3b98343b140b1b031 box14881_7_gram33_run0_eq (box14881_7_gram33_run32_eq)

def box14881_7_gram33 : Tree 12 := .close 37 0xb142218042a9a27682b5a795a295b2537253a543a59292b042b032b0b295a39495b375b354b381939783807394b092b0948053b8a598928587b395b392b391b390b3b98343b140b1b031
private theorem box14881_7_gram33_checked : box14881_7_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram33_run (by decide +kernel)

def box14881_7_gram31 : Tree 12 := .split 0 0x0 3 11 (-86264935690849) box14881_7_gram32 box14881_7_gram33
private theorem box14881_7_gram31_checked : box14881_7_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram31_run box14881_7_gram31_left_eq box14881_7_gram31_right_eq box14881_7_gram32_checked box14881_7_gram33_checked

private def box14881_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram30_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_7_gram34_run0 : Option (Grid 12) := box14881_7_gram34_run0Rows.map Grid.ofRows
private theorem box14881_7_gram34_run0_eq : (box14881_7_gram30_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_7_gram34_run0 := by decide +kernel

private theorem box14881_7_gram34_run : box14881_7_gram30_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_7_gram34_run0 :=
  box14881_7_gram34_run0_eq

def box14881_7_gram34 : Tree 12 := .close 1 0xb031
private theorem box14881_7_gram34_checked : box14881_7_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram34_run (by decide +kernel)

def box14881_7_gram30 : Tree 12 := .split 2 0x807387b3 1 11 (131107896671912) box14881_7_gram31 box14881_7_gram34
private theorem box14881_7_gram30_checked : box14881_7_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram30_run box14881_7_gram30_left_eq box14881_7_gram30_right_eq box14881_7_gram31_checked box14881_7_gram34_checked

def box14881_7_gram28 : Tree 12 := .split 0 0x0 3 11 (-93142874121530) box14881_7_gram29 box14881_7_gram30
private theorem box14881_7_gram28_checked : box14881_7_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram28_run box14881_7_gram28_left_eq box14881_7_gram28_right_eq box14881_7_gram29_checked box14881_7_gram30_checked

def box14881_7_gram14 : Tree 12 := .split 0 0x0 1 11 (122245724774993) box14881_7_gram15 box14881_7_gram28
private theorem box14881_7_gram14_checked : box14881_7_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram14_run box14881_7_gram14_left_eq box14881_7_gram14_right_eq box14881_7_gram15_checked box14881_7_gram28_checked

private def box14881_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram13_right.bind (run row14881Orientation.signs 1 0xb397))).map Grid.toRows)
private def box14881_7_gram35_run0 : Option (Grid 12) := box14881_7_gram35_run0Rows.map Grid.ofRows
private theorem box14881_7_gram35_run0_eq : (box14881_7_gram13_right.bind (run row14881Orientation.signs 1 0xb397)) = box14881_7_gram35_run0 := by decide +kernel

private theorem box14881_7_gram35_run : box14881_7_gram13_right.bind (run row14881Orientation.signs 1 0xb397) = box14881_7_gram35_run0 :=
  box14881_7_gram35_run0_eq

private def box14881_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram35_run0 0 0 1 11 (122245724774993) false).map Grid.toRows)
private def box14881_7_gram35_left : Option (Grid 12) := box14881_7_gram35_leftRows.map Grid.ofRows
private theorem box14881_7_gram35_left_eq : splitChild? row14881Orientation.signs box14881_7_gram35_run0 0 0 1 11 (122245724774993) false = box14881_7_gram35_left := by decide +kernel

private def box14881_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram35_run0 0 0 1 11 (122245724774993) true).map Grid.toRows)
private def box14881_7_gram35_right : Option (Grid 12) := box14881_7_gram35_rightRows.map Grid.ofRows
private theorem box14881_7_gram35_right_eq : splitChild? row14881Orientation.signs box14881_7_gram35_run0 0 0 1 11 (122245724774993) true = box14881_7_gram35_right := by decide +kernel

private theorem box14881_7_gram36_run : box14881_7_gram35_left.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram35_left :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram35_left

private def box14881_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram35_left 0 0 3 11 (-68246692963904) false).map Grid.toRows)
private def box14881_7_gram36_left : Option (Grid 12) := box14881_7_gram36_leftRows.map Grid.ofRows
private theorem box14881_7_gram36_left_eq : splitChild? row14881Orientation.signs box14881_7_gram35_left 0 0 3 11 (-68246692963904) false = box14881_7_gram36_left := by decide +kernel

private def box14881_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram35_left 0 0 3 11 (-68246692963904) true).map Grid.toRows)
private def box14881_7_gram36_right : Option (Grid 12) := box14881_7_gram36_rightRows.map Grid.ofRows
private theorem box14881_7_gram36_right_eq : splitChild? row14881Orientation.signs box14881_7_gram35_left 0 0 3 11 (-68246692963904) true = box14881_7_gram36_right := by decide +kernel

private def box14881_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram36_left.bind (run row14881Orientation.signs 5 0xb0979783928587b3b983))).map Grid.toRows)
private def box14881_7_gram37_run0 : Option (Grid 12) := box14881_7_gram37_run0Rows.map Grid.ofRows
private theorem box14881_7_gram37_run0_eq : (box14881_7_gram36_left.bind (run row14881Orientation.signs 5 0xb0979783928587b3b983)) = box14881_7_gram37_run0 := by decide +kernel

private theorem box14881_7_gram37_run : box14881_7_gram36_left.bind (run row14881Orientation.signs 5 0xb0979783928587b3b983) = box14881_7_gram37_run0 :=
  box14881_7_gram37_run0_eq

private def box14881_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram37_run0 0 0 1 11 (113383552878074) false).map Grid.toRows)
private def box14881_7_gram37_left : Option (Grid 12) := box14881_7_gram37_leftRows.map Grid.ofRows
private theorem box14881_7_gram37_left_eq : splitChild? row14881Orientation.signs box14881_7_gram37_run0 0 0 1 11 (113383552878074) false = box14881_7_gram37_left := by decide +kernel

private def box14881_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram37_run0 0 0 1 11 (113383552878074) true).map Grid.toRows)
private def box14881_7_gram37_right : Option (Grid 12) := box14881_7_gram37_rightRows.map Grid.ofRows
private theorem box14881_7_gram37_right_eq : splitChild? row14881Orientation.signs box14881_7_gram37_run0 0 0 1 11 (113383552878074) true = box14881_7_gram37_right := by decide +kernel

private def box14881_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_7_gram38_run0 : Option (Grid 12) := box14881_7_gram38_run0Rows.map Grid.ofRows
private theorem box14881_7_gram38_run0_eq : (box14881_7_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_7_gram38_run0 := by decide +kernel

private theorem box14881_7_gram38_run : box14881_7_gram37_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_7_gram38_run0 :=
  box14881_7_gram38_run0_eq

def box14881_7_gram38 : Tree 12 := .close 2 0xb081b031
private theorem box14881_7_gram38_checked : box14881_7_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram38_run (by decide +kernel)

private theorem box14881_7_gram39_run : box14881_7_gram37_right.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram37_right :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram37_right

private def box14881_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram37_right 0 0 3 11 (-73816845112036) false).map Grid.toRows)
private def box14881_7_gram39_left : Option (Grid 12) := box14881_7_gram39_leftRows.map Grid.ofRows
private theorem box14881_7_gram39_left_eq : splitChild? row14881Orientation.signs box14881_7_gram37_right 0 0 3 11 (-73816845112036) false = box14881_7_gram39_left := by decide +kernel

private def box14881_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram37_right 0 0 3 11 (-73816845112036) true).map Grid.toRows)
private def box14881_7_gram39_right : Option (Grid 12) := box14881_7_gram39_rightRows.map Grid.ofRows
private theorem box14881_7_gram39_right_eq : splitChild? row14881Orientation.signs box14881_7_gram37_right 0 0 3 11 (-73816845112036) true = box14881_7_gram39_right := by decide +kernel

private def box14881_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram39_left.bind (run row14881Orientation.signs 32 0x864064a996b786b794a69675b653653232b0648086b7b6756375b253b6926592603294b092b032b092b3b253605232b096b7639795b375b3978380735073b253b08153b887b3b983b073))).map Grid.toRows)
private def box14881_7_gram40_run0 : Option (Grid 12) := box14881_7_gram40_run0Rows.map Grid.ofRows
private theorem box14881_7_gram40_run0_eq : (box14881_7_gram39_left.bind (run row14881Orientation.signs 32 0x864064a996b786b794a69675b653653232b0648086b7b6756375b253b6926592603294b092b032b092b3b253605232b096b7639795b375b3978380735073b253b08153b887b3b983b073)) = box14881_7_gram40_run0 := by decide +kernel

private def box14881_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram40_run0.bind (run row14881Orientation.signs 5 0x864064a996b786b794a6))).map Grid.toRows)
private def box14881_7_gram40_run32 : Option (Grid 12) := box14881_7_gram40_run32Rows.map Grid.ofRows
private theorem box14881_7_gram40_run32_eq : (box14881_7_gram40_run0.bind (run row14881Orientation.signs 5 0x864064a996b786b794a6)) = box14881_7_gram40_run32 := by decide +kernel

private theorem box14881_7_gram40_run : box14881_7_gram39_left.bind (run row14881Orientation.signs 37 0x864064a996b786b794a69675b653653232b0648086b7b6756375b253b6926592603294b092b032b092b3b253605232b096b7639795b375b3978380735073b253b08153b887b3b983b073) = box14881_7_gram40_run32 :=
  run_from_eq row14881Orientation.signs 32 5 0x864064a996b786b794a69675b653653232b0648086b7b6756375b253b6926592603294b092b032b092b3b253605232b096b7639795b375b3978380735073b253b08153b887b3b983b073 box14881_7_gram40_run0_eq (box14881_7_gram40_run32_eq)

def box14881_7_gram40 : Tree 12 := .close 37 0x864064a996b786b794a69675b653653232b0648086b7b6756375b253b6926592603294b092b032b092b3b253605232b096b7639795b375b3978380735073b253b08153b887b3b983b073
private theorem box14881_7_gram40_checked : box14881_7_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram40_run (by decide +kernel)

private def box14881_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram39_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b6759675b653653232b0648086b76375b253b692659292b032b096b792b3b253605294b032b0639795b375b397835073b253b08153b887b3b093b983))).map Grid.toRows)
private def box14881_7_gram41_run0 : Option (Grid 12) := box14881_7_gram41_run0Rows.map Grid.ofRows
private theorem box14881_7_gram41_run0_eq : (box14881_7_gram39_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b6759675b653653232b0648086b76375b253b692659292b032b096b792b3b253605294b032b0639795b375b397835073b253b08153b887b3b093b983)) = box14881_7_gram41_run0 := by decide +kernel

private def box14881_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram41_run0.bind (run row14881Orientation.signs 3 0x864064a996b7))).map Grid.toRows)
private def box14881_7_gram41_run32 : Option (Grid 12) := box14881_7_gram41_run32Rows.map Grid.ofRows
private theorem box14881_7_gram41_run32_eq : (box14881_7_gram41_run0.bind (run row14881Orientation.signs 3 0x864064a996b7)) = box14881_7_gram41_run32 := by decide +kernel

private theorem box14881_7_gram41_run : box14881_7_gram39_right.bind (run row14881Orientation.signs 35 0x864064a996b786b794a6b6759675b653653232b0648086b76375b253b692659292b032b096b792b3b253605294b032b0639795b375b397835073b253b08153b887b3b093b983) = box14881_7_gram41_run32 :=
  run_from_eq row14881Orientation.signs 32 3 0x864064a996b786b794a6b6759675b653653232b0648086b76375b253b692659292b032b096b792b3b253605294b032b0639795b375b397835073b253b08153b887b3b093b983 box14881_7_gram41_run0_eq (box14881_7_gram41_run32_eq)

def box14881_7_gram41 : Tree 12 := .close 35 0x864064a996b786b794a6b6759675b653653232b0648086b76375b253b692659292b032b096b792b3b253605294b032b0639795b375b397835073b253b08153b887b3b093b983
private theorem box14881_7_gram41_checked : box14881_7_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram41_run (by decide +kernel)

def box14881_7_gram39 : Tree 12 := .split 0 0x0 3 11 (-73816845112036) box14881_7_gram40 box14881_7_gram41
private theorem box14881_7_gram39_checked : box14881_7_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram39_run box14881_7_gram39_left_eq box14881_7_gram39_right_eq box14881_7_gram40_checked box14881_7_gram41_checked

def box14881_7_gram37 : Tree 12 := .split 5 0xb0979783928587b3b983 1 11 (113383552878074) box14881_7_gram38 box14881_7_gram39
private theorem box14881_7_gram37_checked : box14881_7_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram37_run box14881_7_gram37_left_eq box14881_7_gram37_right_eq box14881_7_gram38_checked box14881_7_gram39_checked

private def box14881_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram36_right.bind (run row14881Orientation.signs 5 0xb931b39797b391b3b973))).map Grid.toRows)
private def box14881_7_gram42_run0 : Option (Grid 12) := box14881_7_gram42_run0Rows.map Grid.ofRows
private theorem box14881_7_gram42_run0_eq : (box14881_7_gram36_right.bind (run row14881Orientation.signs 5 0xb931b39797b391b3b973)) = box14881_7_gram42_run0 := by decide +kernel

private theorem box14881_7_gram42_run : box14881_7_gram36_right.bind (run row14881Orientation.signs 5 0xb931b39797b391b3b973) = box14881_7_gram42_run0 :=
  box14881_7_gram42_run0_eq

def box14881_7_gram42 : Tree 12 := .close 5 0xb931b39797b391b3b973
private theorem box14881_7_gram42_checked : box14881_7_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram42_run (by decide +kernel)

def box14881_7_gram36 : Tree 12 := .split 0 0x0 3 11 (-68246692963904) box14881_7_gram37 box14881_7_gram42
private theorem box14881_7_gram36_checked : box14881_7_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram36_run box14881_7_gram36_left_eq box14881_7_gram36_right_eq box14881_7_gram37_checked box14881_7_gram42_checked

private def box14881_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram35_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_7_gram43_run0 : Option (Grid 12) := box14881_7_gram43_run0Rows.map Grid.ofRows
private theorem box14881_7_gram43_run0_eq : (box14881_7_gram35_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_7_gram43_run0 := by decide +kernel

private theorem box14881_7_gram43_run : box14881_7_gram35_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_7_gram43_run0 :=
  box14881_7_gram43_run0_eq

private def box14881_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram43_run0 0 0 3 11 (-68246692963904) false).map Grid.toRows)
private def box14881_7_gram43_left : Option (Grid 12) := box14881_7_gram43_leftRows.map Grid.ofRows
private theorem box14881_7_gram43_left_eq : splitChild? row14881Orientation.signs box14881_7_gram43_run0 0 0 3 11 (-68246692963904) false = box14881_7_gram43_left := by decide +kernel

private def box14881_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram43_run0 0 0 3 11 (-68246692963904) true).map Grid.toRows)
private def box14881_7_gram43_right : Option (Grid 12) := box14881_7_gram43_rightRows.map Grid.ofRows
private theorem box14881_7_gram43_right_eq : splitChild? row14881Orientation.signs box14881_7_gram43_run0 0 0 3 11 (-68246692963904) true = box14881_7_gram43_right := by decide +kernel

private def box14881_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram43_left.bind (run row14881Orientation.signs 9 0x96b795b3978353b8928587b395b392b3b983))).map Grid.toRows)
private def box14881_7_gram44_run0 : Option (Grid 12) := box14881_7_gram44_run0Rows.map Grid.ofRows
private theorem box14881_7_gram44_run0_eq : (box14881_7_gram43_left.bind (run row14881Orientation.signs 9 0x96b795b3978353b8928587b395b392b3b983)) = box14881_7_gram44_run0 := by decide +kernel

private theorem box14881_7_gram44_run : box14881_7_gram43_left.bind (run row14881Orientation.signs 9 0x96b795b3978353b8928587b395b392b3b983) = box14881_7_gram44_run0 :=
  box14881_7_gram44_run0_eq

private def box14881_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram44_run0 0 0 1 11 (131107896671912) false).map Grid.toRows)
private def box14881_7_gram44_left : Option (Grid 12) := box14881_7_gram44_leftRows.map Grid.ofRows
private theorem box14881_7_gram44_left_eq : splitChild? row14881Orientation.signs box14881_7_gram44_run0 0 0 1 11 (131107896671912) false = box14881_7_gram44_left := by decide +kernel

private def box14881_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram44_run0 0 0 1 11 (131107896671912) true).map Grid.toRows)
private def box14881_7_gram44_right : Option (Grid 12) := box14881_7_gram44_rightRows.map Grid.ofRows
private theorem box14881_7_gram44_right_eq : splitChild? row14881Orientation.signs box14881_7_gram44_run0 0 0 1 11 (131107896671912) true = box14881_7_gram44_right := by decide +kernel

private theorem box14881_7_gram45_run : box14881_7_gram44_left.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram44_left :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram44_left

private def box14881_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram44_left 0 0 3 11 (-73816845112036) false).map Grid.toRows)
private def box14881_7_gram45_left : Option (Grid 12) := box14881_7_gram45_leftRows.map Grid.ofRows
private theorem box14881_7_gram45_left_eq : splitChild? row14881Orientation.signs box14881_7_gram44_left 0 0 3 11 (-73816845112036) false = box14881_7_gram45_left := by decide +kernel

private def box14881_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram44_left 0 0 3 11 (-73816845112036) true).map Grid.toRows)
private def box14881_7_gram45_right : Option (Grid 12) := box14881_7_gram45_rightRows.map Grid.ofRows
private theorem box14881_7_gram45_right_eq : splitChild? row14881Orientation.signs box14881_7_gram44_left 0 0 3 11 (-73816845112036) true = box14881_7_gram45_right := by decide +kernel

private def box14881_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram45_left.bind (run row14881Orientation.signs 32 0x86416180864064a996b786b794a69675b6536453653232b06375b2536592615294b092b032b0218082b5b2536592605292b032b096b76397b295617595b375b354b351b39783507392b053b8b29587b395b392b3b093b98343b1))).map Grid.toRows)
private def box14881_7_gram46_run0 : Option (Grid 12) := box14881_7_gram46_run0Rows.map Grid.ofRows
private theorem box14881_7_gram46_run0_eq : (box14881_7_gram45_left.bind (run row14881Orientation.signs 32 0x86416180864064a996b786b794a69675b6536453653232b06375b2536592615294b092b032b0218082b5b2536592605292b032b096b76397b295617595b375b354b351b39783507392b053b8b29587b395b392b3b093b98343b1)) = box14881_7_gram46_run0 := by decide +kernel

private def box14881_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram46_run0.bind (run row14881Orientation.signs 13 0x86416180864064a996b786b794a69675b6536453653232b06375))).map Grid.toRows)
private def box14881_7_gram46_run32 : Option (Grid 12) := box14881_7_gram46_run32Rows.map Grid.ofRows
private theorem box14881_7_gram46_run32_eq : (box14881_7_gram46_run0.bind (run row14881Orientation.signs 13 0x86416180864064a996b786b794a69675b6536453653232b06375)) = box14881_7_gram46_run32 := by decide +kernel

private theorem box14881_7_gram46_run : box14881_7_gram45_left.bind (run row14881Orientation.signs 45 0x86416180864064a996b786b794a69675b6536453653232b06375b2536592615294b092b032b0218082b5b2536592605292b032b096b76397b295617595b375b354b351b39783507392b053b8b29587b395b392b3b093b98343b1) = box14881_7_gram46_run32 :=
  run_from_eq row14881Orientation.signs 32 13 0x86416180864064a996b786b794a69675b6536453653232b06375b2536592615294b092b032b0218082b5b2536592605292b032b096b76397b295617595b375b354b351b39783507392b053b8b29587b395b392b3b093b98343b1 box14881_7_gram46_run0_eq (box14881_7_gram46_run32_eq)

def box14881_7_gram46 : Tree 12 := .close 45 0x86416180864064a996b786b794a69675b6536453653232b06375b2536592615294b092b032b0218082b5b2536592605292b032b096b76397b295617595b375b354b351b39783507392b053b8b29587b395b392b3b093b98343b1
private theorem box14881_7_gram46_checked : box14881_7_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram46_run (by decide +kernel)

private def box14881_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram45_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b6759675b6536532648096b786b76375b653653232b06375659292b0b253605232b06397b29595b375b39783507394b092b053b887b392b3b093b983b253))).map Grid.toRows)
private def box14881_7_gram47_run0 : Option (Grid 12) := box14881_7_gram47_run0Rows.map Grid.ofRows
private theorem box14881_7_gram47_run0_eq : (box14881_7_gram45_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b6759675b6536532648096b786b76375b653653232b06375659292b0b253605232b06397b29595b375b39783507394b092b053b887b392b3b093b983b253)) = box14881_7_gram47_run0 := by decide +kernel

private def box14881_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram47_run0.bind (run row14881Orientation.signs 4 0x864064a996b786b7))).map Grid.toRows)
private def box14881_7_gram47_run32 : Option (Grid 12) := box14881_7_gram47_run32Rows.map Grid.ofRows
private theorem box14881_7_gram47_run32_eq : (box14881_7_gram47_run0.bind (run row14881Orientation.signs 4 0x864064a996b786b7)) = box14881_7_gram47_run32 := by decide +kernel

private theorem box14881_7_gram47_run : box14881_7_gram45_right.bind (run row14881Orientation.signs 36 0x864064a996b786b794a6b6759675b6536532648096b786b76375b653653232b06375659292b0b253605232b06397b29595b375b39783507394b092b053b887b392b3b093b983b253) = box14881_7_gram47_run32 :=
  run_from_eq row14881Orientation.signs 32 4 0x864064a996b786b794a6b6759675b6536532648096b786b76375b653653232b06375659292b0b253605232b06397b29595b375b39783507394b092b053b887b392b3b093b983b253 box14881_7_gram47_run0_eq (box14881_7_gram47_run32_eq)

def box14881_7_gram47 : Tree 12 := .close 36 0x864064a996b786b794a6b6759675b6536532648096b786b76375b653653232b06375659292b0b253605232b06397b29595b375b39783507394b092b053b887b392b3b093b983b253
private theorem box14881_7_gram47_checked : box14881_7_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram47_run (by decide +kernel)

def box14881_7_gram45 : Tree 12 := .split 0 0x0 3 11 (-73816845112036) box14881_7_gram46 box14881_7_gram47
private theorem box14881_7_gram45_checked : box14881_7_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram45_run box14881_7_gram45_left_eq box14881_7_gram45_right_eq box14881_7_gram46_checked box14881_7_gram47_checked

private def box14881_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram44_right.bind (run row14881Orientation.signs 32 0x21b4426364536532218064a996b76375b65365326375653232b063b782b5b253b692659292b032b0b25342b032b0b25394b032b09480b295408192b054b381b343b1b041b031))).map Grid.toRows)
private def box14881_7_gram48_run0 : Option (Grid 12) := box14881_7_gram48_run0Rows.map Grid.ofRows
private theorem box14881_7_gram48_run0_eq : (box14881_7_gram44_right.bind (run row14881Orientation.signs 32 0x21b4426364536532218064a996b76375b65365326375653232b063b782b5b253b692659292b032b0b25342b032b0b25394b032b09480b295408192b054b381b343b1b041b031)) = box14881_7_gram48_run0 := by decide +kernel

private def box14881_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram48_run0.bind (run row14881Orientation.signs 3 0x21b442636453))).map Grid.toRows)
private def box14881_7_gram48_run32 : Option (Grid 12) := box14881_7_gram48_run32Rows.map Grid.ofRows
private theorem box14881_7_gram48_run32_eq : (box14881_7_gram48_run0.bind (run row14881Orientation.signs 3 0x21b442636453)) = box14881_7_gram48_run32 := by decide +kernel

private theorem box14881_7_gram48_run : box14881_7_gram44_right.bind (run row14881Orientation.signs 35 0x21b4426364536532218064a996b76375b65365326375653232b063b782b5b253b692659292b032b0b25342b032b0b25394b032b09480b295408192b054b381b343b1b041b031) = box14881_7_gram48_run32 :=
  run_from_eq row14881Orientation.signs 32 3 0x21b4426364536532218064a996b76375b65365326375653232b063b782b5b253b692659292b032b0b25342b032b0b25394b032b09480b295408192b054b381b343b1b041b031 box14881_7_gram48_run0_eq (box14881_7_gram48_run32_eq)

def box14881_7_gram48 : Tree 12 := .close 35 0x21b4426364536532218064a996b76375b65365326375653232b063b782b5b253b692659292b032b0b25342b032b0b25394b032b09480b295408192b054b381b343b1b041b031
private theorem box14881_7_gram48_checked : box14881_7_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram48_run (by decide +kernel)

def box14881_7_gram44 : Tree 12 := .split 9 0x96b795b3978353b8928587b395b392b3b983 1 11 (131107896671912) box14881_7_gram45 box14881_7_gram48
private theorem box14881_7_gram44_checked : box14881_7_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram44_run box14881_7_gram44_left_eq box14881_7_gram44_right_eq box14881_7_gram45_checked box14881_7_gram48_checked

private def box14881_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram43_right.bind (run row14881Orientation.signs 32 0x864164806180864064a996b786b794a6b6759675b653653232b06480613096b786b7b697b387b67596756375608487b3b2536592605294b092b032b096b786b7b6976397b09792b3978395735073b253925332b075b8b097b38787b395b39783b25353b7b39797b387b3b973))).map Grid.toRows)
private def box14881_7_gram49_run0 : Option (Grid 12) := box14881_7_gram49_run0Rows.map Grid.ofRows
private theorem box14881_7_gram49_run0_eq : (box14881_7_gram43_right.bind (run row14881Orientation.signs 32 0x864164806180864064a996b786b794a6b6759675b653653232b06480613096b786b7b697b387b67596756375608487b3b2536592605294b092b032b096b786b7b6976397b09792b3978395735073b253925332b075b8b097b38787b395b39783b25353b7b39797b387b3b973)) = box14881_7_gram49_run0 := by decide +kernel

private def box14881_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram49_run0.bind (run row14881Orientation.signs 22 0x864164806180864064a996b786b794a6b6759675b653653232b06480613096b786b7b697b387b67596756375))).map Grid.toRows)
private def box14881_7_gram49_run32 : Option (Grid 12) := box14881_7_gram49_run32Rows.map Grid.ofRows
private theorem box14881_7_gram49_run32_eq : (box14881_7_gram49_run0.bind (run row14881Orientation.signs 22 0x864164806180864064a996b786b794a6b6759675b653653232b06480613096b786b7b697b387b67596756375)) = box14881_7_gram49_run32 := by decide +kernel

private theorem box14881_7_gram49_run : box14881_7_gram43_right.bind (run row14881Orientation.signs 54 0x864164806180864064a996b786b794a6b6759675b653653232b06480613096b786b7b697b387b67596756375608487b3b2536592605294b092b032b096b786b7b6976397b09792b3978395735073b253925332b075b8b097b38787b395b39783b25353b7b39797b387b3b973) = box14881_7_gram49_run32 :=
  run_from_eq row14881Orientation.signs 32 22 0x864164806180864064a996b786b794a6b6759675b653653232b06480613096b786b7b697b387b67596756375608487b3b2536592605294b092b032b096b786b7b6976397b09792b3978395735073b253925332b075b8b097b38787b395b39783b25353b7b39797b387b3b973 box14881_7_gram49_run0_eq (box14881_7_gram49_run32_eq)

def box14881_7_gram49 : Tree 12 := .close 54 0x864164806180864064a996b786b794a6b6759675b653653232b06480613096b786b7b697b387b67596756375608487b3b2536592605294b092b032b096b786b7b6976397b09792b3978395735073b253925332b075b8b097b38787b395b39783b25353b7b39797b387b3b973
private theorem box14881_7_gram49_checked : box14881_7_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram49_run (by decide +kernel)

def box14881_7_gram43 : Tree 12 := .split 1 0xb041 3 11 (-68246692963904) box14881_7_gram44 box14881_7_gram49
private theorem box14881_7_gram43_checked : box14881_7_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram43_run box14881_7_gram43_left_eq box14881_7_gram43_right_eq box14881_7_gram44_checked box14881_7_gram49_checked

def box14881_7_gram35 : Tree 12 := .split 1 0xb397 1 11 (122245724774993) box14881_7_gram36 box14881_7_gram43
private theorem box14881_7_gram35_checked : box14881_7_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram35_run box14881_7_gram35_left_eq box14881_7_gram35_right_eq box14881_7_gram36_checked box14881_7_gram43_checked

def box14881_7_gram13 : Tree 12 := .split 0 0x0 3 11 (-79386997260167) box14881_7_gram14 box14881_7_gram35
private theorem box14881_7_gram13_checked : box14881_7_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram13_run box14881_7_gram13_left_eq box14881_7_gram13_right_eq box14881_7_gram14_checked box14881_7_gram35_checked

private def box14881_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram12_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_7_gram50_run0 : Option (Grid 12) := box14881_7_gram50_run0Rows.map Grid.ofRows
private theorem box14881_7_gram50_run0_eq : (box14881_7_gram12_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_7_gram50_run0 := by decide +kernel

private theorem box14881_7_gram50_run : box14881_7_gram12_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_7_gram50_run0 :=
  box14881_7_gram50_run0_eq

private def box14881_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram50_run0 0 0 3 11 (-81370398077685) false).map Grid.toRows)
private def box14881_7_gram50_left : Option (Grid 12) := box14881_7_gram50_leftRows.map Grid.ofRows
private theorem box14881_7_gram50_left_eq : splitChild? row14881Orientation.signs box14881_7_gram50_run0 0 0 3 11 (-81370398077685) false = box14881_7_gram50_left := by decide +kernel

private def box14881_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram50_run0 0 0 3 11 (-81370398077685) true).map Grid.toRows)
private def box14881_7_gram50_right : Option (Grid 12) := box14881_7_gram50_rightRows.map Grid.ofRows
private theorem box14881_7_gram50_right_eq : splitChild? row14881Orientation.signs box14881_7_gram50_run0 0 0 3 11 (-81370398077685) true = box14881_7_gram50_right := by decide +kernel

private def box14881_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram50_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_7_gram51_run0 : Option (Grid 12) := box14881_7_gram51_run0Rows.map Grid.ofRows
private theorem box14881_7_gram51_run0_eq : (box14881_7_gram50_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_7_gram51_run0 := by decide +kernel

private theorem box14881_7_gram51_run : box14881_7_gram50_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_7_gram51_run0 :=
  box14881_7_gram51_run0_eq

def box14881_7_gram51 : Tree 12 := .close 1 0xb031
private theorem box14881_7_gram51_checked : box14881_7_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram51_run (by decide +kernel)

private def box14881_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram50_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973))).map Grid.toRows)
private def box14881_7_gram52_run0 : Option (Grid 12) := box14881_7_gram52_run0Rows.map Grid.ofRows
private theorem box14881_7_gram52_run0_eq : (box14881_7_gram50_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973)) = box14881_7_gram52_run0 := by decide +kernel

private theorem box14881_7_gram52_run : box14881_7_gram50_right.bind (run row14881Orientation.signs 9 0x92b053b8b397b0979783928587b395b3b973) = box14881_7_gram52_run0 :=
  box14881_7_gram52_run0_eq

private def box14881_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram52_run0 0 0 3 11 (-68942455971736) false).map Grid.toRows)
private def box14881_7_gram52_left : Option (Grid 12) := box14881_7_gram52_leftRows.map Grid.ofRows
private theorem box14881_7_gram52_left_eq : splitChild? row14881Orientation.signs box14881_7_gram52_run0 0 0 3 11 (-68942455971736) false = box14881_7_gram52_left := by decide +kernel

private def box14881_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram52_run0 0 0 3 11 (-68942455971736) true).map Grid.toRows)
private def box14881_7_gram52_right : Option (Grid 12) := box14881_7_gram52_rightRows.map Grid.ofRows
private theorem box14881_7_gram52_right_eq : splitChild? row14881Orientation.signs box14881_7_gram52_run0 0 0 3 11 (-68942455971736) true = box14881_7_gram52_right := by decide +kernel

private def box14881_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram52_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_7_gram53_run0 : Option (Grid 12) := box14881_7_gram53_run0Rows.map Grid.ofRows
private theorem box14881_7_gram53_run0_eq : (box14881_7_gram52_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_7_gram53_run0 := by decide +kernel

private theorem box14881_7_gram53_run : box14881_7_gram52_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_7_gram53_run0 :=
  box14881_7_gram53_run0_eq

def box14881_7_gram53 : Tree 12 := .close 1 0xb031
private theorem box14881_7_gram53_checked : box14881_7_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram53_run (by decide +kernel)

private def box14881_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram52_right.bind (run row14881Orientation.signs 32 0x94a69675647596a474b354b374536453653243b194b032b09480637554b3b1938073b253659243b14081b03192b032b075b896b7b39787b395b392b391b381b370b3b1939783b253b03132b053b7b3976397b097b29597b387b395b392b3b193b973))).map Grid.toRows)
private def box14881_7_gram54_run0 : Option (Grid 12) := box14881_7_gram54_run0Rows.map Grid.ofRows
private theorem box14881_7_gram54_run0_eq : (box14881_7_gram52_right.bind (run row14881Orientation.signs 32 0x94a69675647596a474b354b374536453653243b194b032b09480637554b3b1938073b253659243b14081b03192b032b075b896b7b39787b395b392b391b381b370b3b1939783b253b03132b053b7b3976397b097b29597b387b395b392b3b193b973)) = box14881_7_gram54_run0 := by decide +kernel

private def box14881_7_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram54_run0.bind (run row14881Orientation.signs 17 0x94a69675647596a474b354b374536453653243b194b032b09480637554b3b1938073))).map Grid.toRows)
private def box14881_7_gram54_run32 : Option (Grid 12) := box14881_7_gram54_run32Rows.map Grid.ofRows
private theorem box14881_7_gram54_run32_eq : (box14881_7_gram54_run0.bind (run row14881Orientation.signs 17 0x94a69675647596a474b354b374536453653243b194b032b09480637554b3b1938073)) = box14881_7_gram54_run32 := by decide +kernel

private theorem box14881_7_gram54_run : box14881_7_gram52_right.bind (run row14881Orientation.signs 49 0x94a69675647596a474b354b374536453653243b194b032b09480637554b3b1938073b253659243b14081b03192b032b075b896b7b39787b395b392b391b381b370b3b1939783b253b03132b053b7b3976397b097b29597b387b395b392b3b193b973) = box14881_7_gram54_run32 :=
  run_from_eq row14881Orientation.signs 32 17 0x94a69675647596a474b354b374536453653243b194b032b09480637554b3b1938073b253659243b14081b03192b032b075b896b7b39787b395b392b391b381b370b3b1939783b253b03132b053b7b3976397b097b29597b387b395b392b3b193b973 box14881_7_gram54_run0_eq (box14881_7_gram54_run32_eq)

def box14881_7_gram54 : Tree 12 := .close 49 0x94a69675647596a474b354b374536453653243b194b032b09480637554b3b1938073b253659243b14081b03192b032b075b896b7b39787b395b392b391b381b370b3b1939783b253b03132b053b7b3976397b097b29597b387b395b392b3b193b973
private theorem box14881_7_gram54_checked : box14881_7_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram54_run (by decide +kernel)

def box14881_7_gram52 : Tree 12 := .split 9 0x92b053b8b397b0979783928587b395b3b973 3 11 (-68942455971736) box14881_7_gram53 box14881_7_gram54
private theorem box14881_7_gram52_checked : box14881_7_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram52_run box14881_7_gram52_left_eq box14881_7_gram52_right_eq box14881_7_gram53_checked box14881_7_gram54_checked

def box14881_7_gram50 : Tree 12 := .split 1 0xb041 3 11 (-81370398077685) box14881_7_gram51 box14881_7_gram52
private theorem box14881_7_gram50_checked : box14881_7_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram50_run box14881_7_gram50_left_eq box14881_7_gram50_right_eq box14881_7_gram51_checked box14881_7_gram52_checked

def box14881_7_gram12 : Tree 12 := .split 0 0x0 1 11 (139970068568831) box14881_7_gram13 box14881_7_gram50
private theorem box14881_7_gram12_checked : box14881_7_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram12_run box14881_7_gram12_left_eq box14881_7_gram12_right_eq box14881_7_gram13_checked box14881_7_gram50_checked

def box14881_7_gram10 : Tree 12 := .split 0 0x0 3 11 (-106898750982892) box14881_7_gram11 box14881_7_gram12
theorem box14881_7_gram10_checked : box14881_7_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram10_run box14881_7_gram10_left_eq box14881_7_gram10_right_eq box14881_7_gram11_checked box14881_7_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
