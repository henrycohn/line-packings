module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box08.Bounds

/-! # Gram checks for row 27029 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27029_8_gram1_run0 : Option (Grid 12) := box27029_8_gram1_run0Rows.map Grid.ofRows
private theorem box27029_8_gram1_run0_eq : (box27029_8_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_8_gram1_run0 := by decide +kernel

private theorem box27029_8_gram1_run : box27029_8_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_8_gram1_run0 :=
  box27029_8_gram1_run0_eq

private def box27029_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram1_run0 0 0 3 11 (-99116330914926) false).map Grid.toRows)
private def box27029_8_gram1_left : Option (Grid 12) := box27029_8_gram1_leftRows.map Grid.ofRows
private theorem box27029_8_gram1_left_eq : splitChild? row27029Orientation.signs box27029_8_gram1_run0 0 0 3 11 (-99116330914926) false = box27029_8_gram1_left := by decide +kernel

private def box27029_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram1_run0 0 0 3 11 (-99116330914926) true).map Grid.toRows)
private def box27029_8_gram1_right : Option (Grid 12) := box27029_8_gram1_rightRows.map Grid.ofRows
private theorem box27029_8_gram1_right_eq : splitChild? row27029Orientation.signs box27029_8_gram1_run0 0 0 3 11 (-99116330914926) true = box27029_8_gram1_right := by decide +kernel

private def box27029_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram1_left.bind (run row27029Orientation.signs 7 0xa0537031a3b873b8a3b5b483b753))).map Grid.toRows)
private def box27029_8_gram2_run0 : Option (Grid 12) := box27029_8_gram2_run0Rows.map Grid.ofRows
private theorem box27029_8_gram2_run0_eq : (box27029_8_gram1_left.bind (run row27029Orientation.signs 7 0xa0537031a3b873b8a3b5b483b753)) = box27029_8_gram2_run0 := by decide +kernel

private theorem box27029_8_gram2_run : box27029_8_gram1_left.bind (run row27029Orientation.signs 7 0xa0537031a3b873b8a3b5b483b753) = box27029_8_gram2_run0 :=
  box27029_8_gram2_run0_eq

private def box27029_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram2_run0 0 0 1 11 (76424757007964) false).map Grid.toRows)
private def box27029_8_gram2_left : Option (Grid 12) := box27029_8_gram2_leftRows.map Grid.ofRows
private theorem box27029_8_gram2_left_eq : splitChild? row27029Orientation.signs box27029_8_gram2_run0 0 0 1 11 (76424757007964) false = box27029_8_gram2_left := by decide +kernel

private def box27029_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram2_run0 0 0 1 11 (76424757007964) true).map Grid.toRows)
private def box27029_8_gram2_right : Option (Grid 12) := box27029_8_gram2_rightRows.map Grid.ofRows
private theorem box27029_8_gram2_right_eq : splitChild? row27029Orientation.signs box27029_8_gram2_run0 0 0 1 11 (76424757007964) true = box27029_8_gram2_right := by decide +kernel

private def box27029_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram2_left.bind (run row27029Orientation.signs 12 0xa47554a15471a4517431741073b8a1b571b5ba75b781b751))).map Grid.toRows)
private def box27029_8_gram3_run0 : Option (Grid 12) := box27029_8_gram3_run0Rows.map Grid.ofRows
private theorem box27029_8_gram3_run0_eq : (box27029_8_gram2_left.bind (run row27029Orientation.signs 12 0xa47554a15471a4517431741073b8a1b571b5ba75b781b751)) = box27029_8_gram3_run0 := by decide +kernel

private theorem box27029_8_gram3_run : box27029_8_gram2_left.bind (run row27029Orientation.signs 12 0xa47554a15471a4517431741073b8a1b571b5ba75b781b751) = box27029_8_gram3_run0 :=
  box27029_8_gram3_run0_eq

def box27029_8_gram3 : Tree 12 := .close 12 0xa47554a15471a4517431741073b8a1b571b5ba75b781b751
private theorem box27029_8_gram3_checked : box27029_8_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram3_run (by decide +kernel)

private theorem box27029_8_gram4_run : box27029_8_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_8_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_8_gram2_right

private def box27029_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram2_right 0 0 3 11 (-137558979173343) false).map Grid.toRows)
private def box27029_8_gram4_left : Option (Grid 12) := box27029_8_gram4_leftRows.map Grid.ofRows
private theorem box27029_8_gram4_left_eq : splitChild? row27029Orientation.signs box27029_8_gram2_right 0 0 3 11 (-137558979173343) false = box27029_8_gram4_left := by decide +kernel

private def box27029_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram2_right 0 0 3 11 (-137558979173343) true).map Grid.toRows)
private def box27029_8_gram4_right : Option (Grid 12) := box27029_8_gram4_rightRows.map Grid.ofRows
private theorem box27029_8_gram4_right_eq : splitChild? row27029Orientation.signs box27029_8_gram2_right 0 0 3 11 (-137558979173343) true = box27029_8_gram4_right := by decide +kernel

private def box27029_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_8_gram5_run0 : Option (Grid 12) := box27029_8_gram5_run0Rows.map Grid.ofRows
private theorem box27029_8_gram5_run0_eq : (box27029_8_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_8_gram5_run0 := by decide +kernel

private theorem box27029_8_gram5_run : box27029_8_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_8_gram5_run0 :=
  box27029_8_gram5_run0_eq

def box27029_8_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_8_gram5_checked : box27029_8_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram5_run (by decide +kernel)

private def box27029_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram4_right.bind (run row27029Orientation.signs 6 0xb041b4a0a051b041b043b431))).map Grid.toRows)
private def box27029_8_gram6_run0 : Option (Grid 12) := box27029_8_gram6_run0Rows.map Grid.ofRows
private theorem box27029_8_gram6_run0_eq : (box27029_8_gram4_right.bind (run row27029Orientation.signs 6 0xb041b4a0a051b041b043b431)) = box27029_8_gram6_run0 := by decide +kernel

private theorem box27029_8_gram6_run : box27029_8_gram4_right.bind (run row27029Orientation.signs 6 0xb041b4a0a051b041b043b431) = box27029_8_gram6_run0 :=
  box27029_8_gram6_run0_eq

private def box27029_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram6_run0 0 0 1 11 (98206098556788) false).map Grid.toRows)
private def box27029_8_gram6_left : Option (Grid 12) := box27029_8_gram6_leftRows.map Grid.ofRows
private theorem box27029_8_gram6_left_eq : splitChild? row27029Orientation.signs box27029_8_gram6_run0 0 0 1 11 (98206098556788) false = box27029_8_gram6_left := by decide +kernel

private def box27029_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram6_run0 0 0 1 11 (98206098556788) true).map Grid.toRows)
private def box27029_8_gram6_right : Option (Grid 12) := box27029_8_gram6_rightRows.map Grid.ofRows
private theorem box27029_8_gram6_right_eq : splitChild? row27029Orientation.signs box27029_8_gram6_run0 0 0 1 11 (98206098556788) true = box27029_8_gram6_right := by decide +kernel

private def box27029_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram6_left.bind (run row27029Orientation.signs 17 0xa431a143a341a4b8a3b8ba75a17584b3b751b4a0a1b571b5ba75b781b751b431b031))).map Grid.toRows)
private def box27029_8_gram7_run0 : Option (Grid 12) := box27029_8_gram7_run0Rows.map Grid.ofRows
private theorem box27029_8_gram7_run0_eq : (box27029_8_gram6_left.bind (run row27029Orientation.signs 17 0xa431a143a341a4b8a3b8ba75a17584b3b751b4a0a1b571b5ba75b781b751b431b031)) = box27029_8_gram7_run0 := by decide +kernel

private theorem box27029_8_gram7_run : box27029_8_gram6_left.bind (run row27029Orientation.signs 17 0xa431a143a341a4b8a3b8ba75a17584b3b751b4a0a1b571b5ba75b781b751b431b031) = box27029_8_gram7_run0 :=
  box27029_8_gram7_run0_eq

def box27029_8_gram7 : Tree 12 := .close 17 0xa431a143a341a4b8a3b8ba75a17584b3b751b4a0a1b571b5ba75b781b751b431b031
private theorem box27029_8_gram7_checked : box27029_8_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram7_run (by decide +kernel)

private def box27029_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a0b4b041b431b031a4b0))).map Grid.toRows)
private def box27029_8_gram8_run0 : Option (Grid 12) := box27029_8_gram8_run0Rows.map Grid.ofRows
private theorem box27029_8_gram8_run0_eq : (box27029_8_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a0b4b041b431b031a4b0)) = box27029_8_gram8_run0 := by decide +kernel

private theorem box27029_8_gram8_run : box27029_8_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a0b4b041b431b031a4b0) = box27029_8_gram8_run0 :=
  box27029_8_gram8_run0_eq

def box27029_8_gram8 : Tree 12 := .close 8 0xa143a341a4b0a0b4b041b431b031a4b0
private theorem box27029_8_gram8_checked : box27029_8_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram8_run (by decide +kernel)

def box27029_8_gram6 : Tree 12 := .split 6 0xb041b4a0a051b041b043b431 1 11 (98206098556788) box27029_8_gram7 box27029_8_gram8
private theorem box27029_8_gram6_checked : box27029_8_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram6_run box27029_8_gram6_left_eq box27029_8_gram6_right_eq box27029_8_gram7_checked box27029_8_gram8_checked

def box27029_8_gram4 : Tree 12 := .split 0 0x0 3 11 (-137558979173343) box27029_8_gram5 box27029_8_gram6
private theorem box27029_8_gram4_checked : box27029_8_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram4_run box27029_8_gram4_left_eq box27029_8_gram4_right_eq box27029_8_gram5_checked box27029_8_gram6_checked

def box27029_8_gram2 : Tree 12 := .split 7 0xa0537031a3b873b8a3b5b483b753 1 11 (76424757007964) box27029_8_gram3 box27029_8_gram4
private theorem box27029_8_gram2_checked : box27029_8_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram2_run box27029_8_gram2_left_eq box27029_8_gram2_right_eq box27029_8_gram3_checked box27029_8_gram4_checked

private theorem box27029_8_gram9_run : box27029_8_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_8_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_8_gram1_right

private def box27029_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram1_right 0 0 1 11 (76424757007964) false).map Grid.toRows)
private def box27029_8_gram9_left : Option (Grid 12) := box27029_8_gram9_leftRows.map Grid.ofRows
private theorem box27029_8_gram9_left_eq : splitChild? row27029Orientation.signs box27029_8_gram1_right 0 0 1 11 (76424757007964) false = box27029_8_gram9_left := by decide +kernel

private def box27029_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram1_right 0 0 1 11 (76424757007964) true).map Grid.toRows)
private def box27029_8_gram9_right : Option (Grid 12) := box27029_8_gram9_rightRows.map Grid.ofRows
private theorem box27029_8_gram9_right_eq : splitChild? row27029Orientation.signs box27029_8_gram1_right 0 0 1 11 (76424757007964) true = box27029_8_gram9_right := by decide +kernel

private def box27029_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram9_left.bind (run row27029Orientation.signs 32 0x92b69254b9a395a3a341423121b05410b310b21032109354b271a4514251b05193415341b031502121b05410b3a891a5b0a35043a0b154a1a341b04195baa8b7ba75a175b4a1b271b751b451a451b0515021a1b571b521b5ba75b175b781b751))).map Grid.toRows)
private def box27029_8_gram10_run0 : Option (Grid 12) := box27029_8_gram10_run0Rows.map Grid.ofRows
private theorem box27029_8_gram10_run0_eq : (box27029_8_gram9_left.bind (run row27029Orientation.signs 32 0x92b69254b9a395a3a341423121b05410b310b21032109354b271a4514251b05193415341b031502121b05410b3a891a5b0a35043a0b154a1a341b04195baa8b7ba75a175b4a1b271b751b451a451b0515021a1b571b521b5ba75b175b781b751)) = box27029_8_gram10_run0 := by decide +kernel

private def box27029_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram10_run0.bind (run row27029Orientation.signs 16 0x92b69254b9a395a3a341423121b05410b310b21032109354b271a4514251b051))).map Grid.toRows)
private def box27029_8_gram10_run32 : Option (Grid 12) := box27029_8_gram10_run32Rows.map Grid.ofRows
private theorem box27029_8_gram10_run32_eq : (box27029_8_gram10_run0.bind (run row27029Orientation.signs 16 0x92b69254b9a395a3a341423121b05410b310b21032109354b271a4514251b051)) = box27029_8_gram10_run32 := by decide +kernel

private theorem box27029_8_gram10_run : box27029_8_gram9_left.bind (run row27029Orientation.signs 48 0x92b69254b9a395a3a341423121b05410b310b21032109354b271a4514251b05193415341b031502121b05410b3a891a5b0a35043a0b154a1a341b04195baa8b7ba75a175b4a1b271b751b451a451b0515021a1b571b521b5ba75b175b781b751) = box27029_8_gram10_run32 :=
  run_from_eq row27029Orientation.signs 32 16 0x92b69254b9a395a3a341423121b05410b310b21032109354b271a4514251b05193415341b031502121b05410b3a891a5b0a35043a0b154a1a341b04195baa8b7ba75a175b4a1b271b751b451a451b0515021a1b571b521b5ba75b175b781b751 box27029_8_gram10_run0_eq (box27029_8_gram10_run32_eq)

def box27029_8_gram10 : Tree 12 := .close 48 0x92b69254b9a395a3a341423121b05410b310b21032109354b271a4514251b05193415341b031502121b05410b3a891a5b0a35043a0b154a1a341b04195baa8b7ba75a175b4a1b271b751b451a451b0515021a1b571b521b5ba75b175b781b751
private theorem box27029_8_gram10_checked : box27029_8_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram10_run (by decide +kernel)

private def box27029_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram9_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_8_gram11_run0 : Option (Grid 12) := box27029_8_gram11_run0Rows.map Grid.ofRows
private theorem box27029_8_gram11_run0_eq : (box27029_8_gram9_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_8_gram11_run0 := by decide +kernel

private theorem box27029_8_gram11_run : box27029_8_gram9_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_8_gram11_run0 :=
  box27029_8_gram11_run0_eq

private def box27029_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram11_run0 0 0 3 11 (-60673682656509) false).map Grid.toRows)
private def box27029_8_gram11_left : Option (Grid 12) := box27029_8_gram11_leftRows.map Grid.ofRows
private theorem box27029_8_gram11_left_eq : splitChild? row27029Orientation.signs box27029_8_gram11_run0 0 0 3 11 (-60673682656509) false = box27029_8_gram11_left := by decide +kernel

private def box27029_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram11_run0 0 0 3 11 (-60673682656509) true).map Grid.toRows)
private def box27029_8_gram11_right : Option (Grid 12) := box27029_8_gram11_rightRows.map Grid.ofRows
private theorem box27029_8_gram11_right_eq : splitChild? row27029Orientation.signs box27029_8_gram11_run0 0 0 3 11 (-60673682656509) true = box27029_8_gram11_right := by decide +kernel

private def box27029_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_8_gram12_run0 : Option (Grid 12) := box27029_8_gram12_run0Rows.map Grid.ofRows
private theorem box27029_8_gram12_run0_eq : (box27029_8_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_8_gram12_run0 := by decide +kernel

private theorem box27029_8_gram12_run : box27029_8_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_8_gram12_run0 :=
  box27029_8_gram12_run0_eq

private def box27029_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram12_run0 0 0 1 11 (98206098556788) false).map Grid.toRows)
private def box27029_8_gram12_left : Option (Grid 12) := box27029_8_gram12_leftRows.map Grid.ofRows
private theorem box27029_8_gram12_left_eq : splitChild? row27029Orientation.signs box27029_8_gram12_run0 0 0 1 11 (98206098556788) false = box27029_8_gram12_left := by decide +kernel

private def box27029_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram12_run0 0 0 1 11 (98206098556788) true).map Grid.toRows)
private def box27029_8_gram12_right : Option (Grid 12) := box27029_8_gram12_rightRows.map Grid.ofRows
private theorem box27029_8_gram12_right_eq : splitChild? row27029Orientation.signs box27029_8_gram12_run0 0 0 1 11 (98206098556788) true = box27029_8_gram12_right := by decide +kernel

private def box27029_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram12_left.bind (run row27029Orientation.signs 5 0xa175a051a1b571b5b781))).map Grid.toRows)
private def box27029_8_gram13_run0 : Option (Grid 12) := box27029_8_gram13_run0Rows.map Grid.ofRows
private theorem box27029_8_gram13_run0_eq : (box27029_8_gram12_left.bind (run row27029Orientation.signs 5 0xa175a051a1b571b5b781)) = box27029_8_gram13_run0 := by decide +kernel

private theorem box27029_8_gram13_run : box27029_8_gram12_left.bind (run row27029Orientation.signs 5 0xa175a051a1b571b5b781) = box27029_8_gram13_run0 :=
  box27029_8_gram13_run0_eq

private def box27029_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram13_run0 0 0 3 11 (-79895006785718) false).map Grid.toRows)
private def box27029_8_gram13_left : Option (Grid 12) := box27029_8_gram13_leftRows.map Grid.ofRows
private theorem box27029_8_gram13_left_eq : splitChild? row27029Orientation.signs box27029_8_gram13_run0 0 0 3 11 (-79895006785718) false = box27029_8_gram13_left := by decide +kernel

private def box27029_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram13_run0 0 0 3 11 (-79895006785718) true).map Grid.toRows)
private def box27029_8_gram13_right : Option (Grid 12) := box27029_8_gram13_rightRows.map Grid.ofRows
private theorem box27029_8_gram13_right_eq : splitChild? row27029Orientation.signs box27029_8_gram13_run0 0 0 3 11 (-79895006785718) true = box27029_8_gram13_right := by decide +kernel

private def box27029_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram13_left.bind (run row27029Orientation.signs 11 0xb043b4a1a4b0a341a031a4b0a3b8b483a0b1b431b031))).map Grid.toRows)
private def box27029_8_gram14_run0 : Option (Grid 12) := box27029_8_gram14_run0Rows.map Grid.ofRows
private theorem box27029_8_gram14_run0_eq : (box27029_8_gram13_left.bind (run row27029Orientation.signs 11 0xb043b4a1a4b0a341a031a4b0a3b8b483a0b1b431b031)) = box27029_8_gram14_run0 := by decide +kernel

private theorem box27029_8_gram14_run : box27029_8_gram13_left.bind (run row27029Orientation.signs 11 0xb043b4a1a4b0a341a031a4b0a3b8b483a0b1b431b031) = box27029_8_gram14_run0 :=
  box27029_8_gram14_run0_eq

private def box27029_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram14_run0 0 0 1 11 (87315427782376) false).map Grid.toRows)
private def box27029_8_gram14_left : Option (Grid 12) := box27029_8_gram14_leftRows.map Grid.ofRows
private theorem box27029_8_gram14_left_eq : splitChild? row27029Orientation.signs box27029_8_gram14_run0 0 0 1 11 (87315427782376) false = box27029_8_gram14_left := by decide +kernel

private def box27029_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram14_run0 0 0 1 11 (87315427782376) true).map Grid.toRows)
private def box27029_8_gram14_right : Option (Grid 12) := box27029_8_gram14_rightRows.map Grid.ofRows
private theorem box27029_8_gram14_right_eq : splitChild? row27029Orientation.signs box27029_8_gram14_run0 0 0 1 11 (87315427782376) true = box27029_8_gram14_right := by decide +kernel

private def box27029_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram14_left.bind (run row27029Orientation.signs 12 0xa043a0b1a341a431a1b8ba75a4b381b3b781b751b431b031))).map Grid.toRows)
private def box27029_8_gram15_run0 : Option (Grid 12) := box27029_8_gram15_run0Rows.map Grid.ofRows
private theorem box27029_8_gram15_run0_eq : (box27029_8_gram14_left.bind (run row27029Orientation.signs 12 0xa043a0b1a341a431a1b8ba75a4b381b3b781b751b431b031)) = box27029_8_gram15_run0 := by decide +kernel

private theorem box27029_8_gram15_run : box27029_8_gram14_left.bind (run row27029Orientation.signs 12 0xa043a0b1a341a431a1b8ba75a4b381b3b781b751b431b031) = box27029_8_gram15_run0 :=
  box27029_8_gram15_run0_eq

def box27029_8_gram15 : Tree 12 := .close 12 0xa043a0b1a341a431a1b8ba75a4b381b3b781b751b431b031
private theorem box27029_8_gram15_checked : box27029_8_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram15_run (by decide +kernel)

private def box27029_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram14_right.bind (run row27029Orientation.signs 13 0xb3a4b4a3a341b431a431a4b0b4a0a3b8ba75a0b1b751b431b031))).map Grid.toRows)
private def box27029_8_gram16_run0 : Option (Grid 12) := box27029_8_gram16_run0Rows.map Grid.ofRows
private theorem box27029_8_gram16_run0_eq : (box27029_8_gram14_right.bind (run row27029Orientation.signs 13 0xb3a4b4a3a341b431a431a4b0b4a0a3b8ba75a0b1b751b431b031)) = box27029_8_gram16_run0 := by decide +kernel

private theorem box27029_8_gram16_run : box27029_8_gram14_right.bind (run row27029Orientation.signs 13 0xb3a4b4a3a341b431a431a4b0b4a0a3b8ba75a0b1b751b431b031) = box27029_8_gram16_run0 :=
  box27029_8_gram16_run0_eq

def box27029_8_gram16 : Tree 12 := .close 13 0xb3a4b4a3a341b431a431a4b0b4a0a3b8ba75a0b1b751b431b031
private theorem box27029_8_gram16_checked : box27029_8_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram16_run (by decide +kernel)

def box27029_8_gram14 : Tree 12 := .split 11 0xb043b4a1a4b0a341a031a4b0a3b8b483a0b1b431b031 1 11 (87315427782376) box27029_8_gram15 box27029_8_gram16
private theorem box27029_8_gram14_checked : box27029_8_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram14_run box27029_8_gram14_left_eq box27029_8_gram14_right_eq box27029_8_gram15_checked box27029_8_gram16_checked

private def box27029_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram13_right.bind (run row27029Orientation.signs 32 0x3240321042a992b69253b9439352a2b1b28182712130321095a39253935282b132b142312130321042a9b2963295b9a395a392532130329593a4935495a39253321095bab9a321b093b4a341b431a431b031a4b3b043b4a154a1a451a3b8ba75a175b75171b5b781b45181b3b25353b1b431))).map Grid.toRows)
private def box27029_8_gram17_run0 : Option (Grid 12) := box27029_8_gram17_run0Rows.map Grid.ofRows
private theorem box27029_8_gram17_run0_eq : (box27029_8_gram13_right.bind (run row27029Orientation.signs 32 0x3240321042a992b69253b9439352a2b1b28182712130321095a39253935282b132b142312130321042a9b2963295b9a395a392532130329593a4935495a39253321095bab9a321b093b4a341b431a431b031a4b3b043b4a154a1a451a3b8ba75a175b75171b5b781b45181b3b25353b1b431)) = box27029_8_gram17_run0 := by decide +kernel

private def box27029_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram17_run0.bind (run row27029Orientation.signs 25 0x3240321042a992b69253b9439352a2b1b28182712130321095a39253935282b132b142312130321042a9b2963295b9a395a3))).map Grid.toRows)
private def box27029_8_gram17_run32 : Option (Grid 12) := box27029_8_gram17_run32Rows.map Grid.ofRows
private theorem box27029_8_gram17_run32_eq : (box27029_8_gram17_run0.bind (run row27029Orientation.signs 25 0x3240321042a992b69253b9439352a2b1b28182712130321095a39253935282b132b142312130321042a9b2963295b9a395a3)) = box27029_8_gram17_run32 := by decide +kernel

private theorem box27029_8_gram17_run : box27029_8_gram13_right.bind (run row27029Orientation.signs 57 0x3240321042a992b69253b9439352a2b1b28182712130321095a39253935282b132b142312130321042a9b2963295b9a395a392532130329593a4935495a39253321095bab9a321b093b4a341b431a431b031a4b3b043b4a154a1a451a3b8ba75a175b75171b5b781b45181b3b25353b1b431) = box27029_8_gram17_run32 :=
  run_from_eq row27029Orientation.signs 32 25 0x3240321042a992b69253b9439352a2b1b28182712130321095a39253935282b132b142312130321042a9b2963295b9a395a392532130329593a4935495a39253321095bab9a321b093b4a341b431a431b031a4b3b043b4a154a1a451a3b8ba75a175b75171b5b781b45181b3b25353b1b431 box27029_8_gram17_run0_eq (box27029_8_gram17_run32_eq)

def box27029_8_gram17 : Tree 12 := .close 57 0x3240321042a992b69253b9439352a2b1b28182712130321095a39253935282b132b142312130321042a9b2963295b9a395a392532130329593a4935495a39253321095bab9a321b093b4a341b431a431b031a4b3b043b4a154a1a451a3b8ba75a175b75171b5b781b45181b3b25353b1b431
private theorem box27029_8_gram17_checked : box27029_8_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram17_run (by decide +kernel)

def box27029_8_gram13 : Tree 12 := .split 5 0xa175a051a1b571b5b781 3 11 (-79895006785718) box27029_8_gram14 box27029_8_gram17
private theorem box27029_8_gram13_checked : box27029_8_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram13_run box27029_8_gram13_left_eq box27029_8_gram13_right_eq box27029_8_gram14_checked box27029_8_gram17_checked

private def box27029_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram12_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_8_gram18_run0 : Option (Grid 12) := box27029_8_gram18_run0Rows.map Grid.ofRows
private theorem box27029_8_gram18_run0_eq : (box27029_8_gram12_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_8_gram18_run0 := by decide +kernel

private theorem box27029_8_gram18_run : box27029_8_gram12_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_8_gram18_run0 :=
  box27029_8_gram18_run0_eq

private def box27029_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram18_run0 0 0 3 11 (-79895006785718) false).map Grid.toRows)
private def box27029_8_gram18_left : Option (Grid 12) := box27029_8_gram18_leftRows.map Grid.ofRows
private theorem box27029_8_gram18_left_eq : splitChild? row27029Orientation.signs box27029_8_gram18_run0 0 0 3 11 (-79895006785718) false = box27029_8_gram18_left := by decide +kernel

private def box27029_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram18_run0 0 0 3 11 (-79895006785718) true).map Grid.toRows)
private def box27029_8_gram18_right : Option (Grid 12) := box27029_8_gram18_rightRows.map Grid.ofRows
private theorem box27029_8_gram18_right_eq : splitChild? row27029Orientation.signs box27029_8_gram18_run0 0 0 3 11 (-79895006785718) true = box27029_8_gram18_right := by decide +kernel

private def box27029_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram18_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8b483))).map Grid.toRows)
private def box27029_8_gram19_run0 : Option (Grid 12) := box27029_8_gram19_run0Rows.map Grid.ofRows
private theorem box27029_8_gram19_run0_eq : (box27029_8_gram18_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8b483)) = box27029_8_gram19_run0 := by decide +kernel

private theorem box27029_8_gram19_run : box27029_8_gram18_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8b483) = box27029_8_gram19_run0 :=
  box27029_8_gram19_run0_eq

private def box27029_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram19_run0 0 0 1 11 (109096769331200) false).map Grid.toRows)
private def box27029_8_gram19_left : Option (Grid 12) := box27029_8_gram19_leftRows.map Grid.ofRows
private theorem box27029_8_gram19_left_eq : splitChild? row27029Orientation.signs box27029_8_gram19_run0 0 0 1 11 (109096769331200) false = box27029_8_gram19_left := by decide +kernel

private def box27029_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram19_run0 0 0 1 11 (109096769331200) true).map Grid.toRows)
private def box27029_8_gram19_right : Option (Grid 12) := box27029_8_gram19_rightRows.map Grid.ofRows
private theorem box27029_8_gram19_right_eq : splitChild? row27029Orientation.signs box27029_8_gram19_run0 0 0 1 11 (109096769331200) true = box27029_8_gram19_right := by decide +kernel

private def box27029_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram19_left.bind (run row27029Orientation.signs 11 0xa143a341a1b5ba43a341a4b884b3b4a0a0b1b431b031))).map Grid.toRows)
private def box27029_8_gram20_run0 : Option (Grid 12) := box27029_8_gram20_run0Rows.map Grid.ofRows
private theorem box27029_8_gram20_run0_eq : (box27029_8_gram19_left.bind (run row27029Orientation.signs 11 0xa143a341a1b5ba43a341a4b884b3b4a0a0b1b431b031)) = box27029_8_gram20_run0 := by decide +kernel

private theorem box27029_8_gram20_run : box27029_8_gram19_left.bind (run row27029Orientation.signs 11 0xa143a341a1b5ba43a341a4b884b3b4a0a0b1b431b031) = box27029_8_gram20_run0 :=
  box27029_8_gram20_run0_eq

def box27029_8_gram20 : Tree 12 := .close 11 0xa143a341a1b5ba43a341a4b884b3b4a0a0b1b431b031
private theorem box27029_8_gram20_checked : box27029_8_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram20_run (by decide +kernel)

private def box27029_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram19_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031))).map Grid.toRows)
private def box27029_8_gram21_run0 : Option (Grid 12) := box27029_8_gram21_run0Rows.map Grid.ofRows
private theorem box27029_8_gram21_run0_eq : (box27029_8_gram19_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031)) = box27029_8_gram21_run0 := by decide +kernel

private theorem box27029_8_gram21_run : box27029_8_gram19_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031) = box27029_8_gram21_run0 :=
  box27029_8_gram21_run0_eq

def box27029_8_gram21 : Tree 12 := .close 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031
private theorem box27029_8_gram21_checked : box27029_8_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram21_run (by decide +kernel)

def box27029_8_gram19 : Tree 12 := .split 4 0xa051a053a3b8b483 1 11 (109096769331200) box27029_8_gram20 box27029_8_gram21
private theorem box27029_8_gram19_checked : box27029_8_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram19_run box27029_8_gram19_left_eq box27029_8_gram19_right_eq box27029_8_gram20_checked box27029_8_gram21_checked

private def box27029_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram18_right.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_8_gram22_run0 : Option (Grid 12) := box27029_8_gram22_run0Rows.map Grid.ofRows
private theorem box27029_8_gram22_run0_eq : (box27029_8_gram18_right.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_8_gram22_run0 := by decide +kernel

private theorem box27029_8_gram22_run : box27029_8_gram18_right.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_8_gram22_run0 :=
  box27029_8_gram22_run0_eq

private def box27029_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram22_run0 0 0 1 11 (109096769331200) false).map Grid.toRows)
private def box27029_8_gram22_left : Option (Grid 12) := box27029_8_gram22_leftRows.map Grid.ofRows
private theorem box27029_8_gram22_left_eq : splitChild? row27029Orientation.signs box27029_8_gram22_run0 0 0 1 11 (109096769331200) false = box27029_8_gram22_left := by decide +kernel

private def box27029_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram22_run0 0 0 1 11 (109096769331200) true).map Grid.toRows)
private def box27029_8_gram22_right : Option (Grid 12) := box27029_8_gram22_rightRows.map Grid.ofRows
private theorem box27029_8_gram22_right_eq : splitChild? row27029Orientation.signs box27029_8_gram22_run0 0 0 1 11 (109096769331200) true = box27029_8_gram22_right := by decide +kernel

private def box27029_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram22_left.bind (run row27029Orientation.signs 32 0x30a5a3b450a4a094a4b3a0539053a0439062a04192312130a3b83295ba75a3b460b493a491a4a8b3a4b395a3b4a3b78364a9a3b873b873a5ba75a3b493b4a8b3a6b3b4a3b753a143a3b873a5ba75a3b463b495a4b781a341321064a9a4b871b5ba7584b3b781b43121b0b410541081b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_8_gram23_run0 : Option (Grid 12) := box27029_8_gram23_run0Rows.map Grid.ofRows
private theorem box27029_8_gram23_run0_eq : (box27029_8_gram22_left.bind (run row27029Orientation.signs 32 0x30a5a3b450a4a094a4b3a0539053a0439062a04192312130a3b83295ba75a3b460b493a491a4a8b3a4b395a3b4a3b78364a9a3b873b873a5ba75a3b493b4a8b3a6b3b4a3b753a143a3b873a5ba75a3b463b495a4b781a341321064a9a4b871b5ba7584b3b781b43121b0b410541081b3b253605253b150b1b431b031)) = box27029_8_gram23_run0 := by decide +kernel

private def box27029_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram23_run0.bind (run row27029Orientation.signs 30 0x30a5a3b450a4a094a4b3a0539053a0439062a04192312130a3b83295ba75a3b460b493a491a4a8b3a4b395a3b4a3b78364a9a3b873b873a5ba75a3b4))).map Grid.toRows)
private def box27029_8_gram23_run32 : Option (Grid 12) := box27029_8_gram23_run32Rows.map Grid.ofRows
private theorem box27029_8_gram23_run32_eq : (box27029_8_gram23_run0.bind (run row27029Orientation.signs 30 0x30a5a3b450a4a094a4b3a0539053a0439062a04192312130a3b83295ba75a3b460b493a491a4a8b3a4b395a3b4a3b78364a9a3b873b873a5ba75a3b4)) = box27029_8_gram23_run32 := by decide +kernel

private theorem box27029_8_gram23_run : box27029_8_gram22_left.bind (run row27029Orientation.signs 62 0x30a5a3b450a4a094a4b3a0539053a0439062a04192312130a3b83295ba75a3b460b493a491a4a8b3a4b395a3b4a3b78364a9a3b873b873a5ba75a3b493b4a8b3a6b3b4a3b753a143a3b873a5ba75a3b463b495a4b781a341321064a9a4b871b5ba7584b3b781b43121b0b410541081b3b253605253b150b1b431b031) = box27029_8_gram23_run32 :=
  run_from_eq row27029Orientation.signs 32 30 0x30a5a3b450a4a094a4b3a0539053a0439062a04192312130a3b83295ba75a3b460b493a491a4a8b3a4b395a3b4a3b78364a9a3b873b873a5ba75a3b493b4a8b3a6b3b4a3b753a143a3b873a5ba75a3b463b495a4b781a341321064a9a4b871b5ba7584b3b781b43121b0b410541081b3b253605253b150b1b431b031 box27029_8_gram23_run0_eq (box27029_8_gram23_run32_eq)

def box27029_8_gram23 : Tree 12 := .close 62 0x30a5a3b450a4a094a4b3a0539053a0439062a04192312130a3b83295ba75a3b460b493a491a4a8b3a4b395a3b4a3b78364a9a3b873b873a5ba75a3b493b4a8b3a6b3b4a3b753a143a3b873a5ba75a3b463b495a4b781a341321064a9a4b871b5ba7584b3b781b43121b0b410541081b3b253605253b150b1b431b031
private theorem box27029_8_gram23_checked : box27029_8_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram23_run (by decide +kernel)

private def box27029_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram22_right.bind (run row27029Orientation.signs 24 0xb5a7ba87b7a5ba75a8b3b783b753ba4373a5a3b4a4b3a341a4b884b3b431b410b03173b8b05353b150b1b781b431b031))).map Grid.toRows)
private def box27029_8_gram24_run0 : Option (Grid 12) := box27029_8_gram24_run0Rows.map Grid.ofRows
private theorem box27029_8_gram24_run0_eq : (box27029_8_gram22_right.bind (run row27029Orientation.signs 24 0xb5a7ba87b7a5ba75a8b3b783b753ba4373a5a3b4a4b3a341a4b884b3b431b410b03173b8b05353b150b1b781b431b031)) = box27029_8_gram24_run0 := by decide +kernel

private theorem box27029_8_gram24_run : box27029_8_gram22_right.bind (run row27029Orientation.signs 24 0xb5a7ba87b7a5ba75a8b3b783b753ba4373a5a3b4a4b3a341a4b884b3b431b410b03173b8b05353b150b1b781b431b031) = box27029_8_gram24_run0 :=
  box27029_8_gram24_run0_eq

def box27029_8_gram24 : Tree 12 := .close 24 0xb5a7ba87b7a5ba75a8b3b783b753ba4373a5a3b4a4b3a341a4b884b3b431b410b03173b8b05353b150b1b781b431b031
private theorem box27029_8_gram24_checked : box27029_8_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram24_run (by decide +kernel)

def box27029_8_gram22 : Tree 12 := .split 1 0xa3b8 1 11 (109096769331200) box27029_8_gram23 box27029_8_gram24
private theorem box27029_8_gram22_checked : box27029_8_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram22_run box27029_8_gram22_left_eq box27029_8_gram22_right_eq box27029_8_gram23_checked box27029_8_gram24_checked

def box27029_8_gram18 : Tree 12 := .split 1 0xb051 3 11 (-79895006785718) box27029_8_gram19 box27029_8_gram22
private theorem box27029_8_gram18_checked : box27029_8_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram18_run box27029_8_gram18_left_eq box27029_8_gram18_right_eq box27029_8_gram19_checked box27029_8_gram22_checked

def box27029_8_gram12 : Tree 12 := .split 1 0xa3b5 1 11 (98206098556788) box27029_8_gram13 box27029_8_gram18
private theorem box27029_8_gram12_checked : box27029_8_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram12_run box27029_8_gram12_left_eq box27029_8_gram12_right_eq box27029_8_gram13_checked box27029_8_gram18_checked

private theorem box27029_8_gram25_run : box27029_8_gram11_right.bind (run row27029Orientation.signs 0 0x0) = box27029_8_gram11_right :=
  run_from_zero row27029Orientation.signs 0 box27029_8_gram11_right

private def box27029_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram11_right 0 0 1 11 (98206098556788) false).map Grid.toRows)
private def box27029_8_gram25_left : Option (Grid 12) := box27029_8_gram25_leftRows.map Grid.ofRows
private theorem box27029_8_gram25_left_eq : splitChild? row27029Orientation.signs box27029_8_gram11_right 0 0 1 11 (98206098556788) false = box27029_8_gram25_left := by decide +kernel

private def box27029_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram11_right 0 0 1 11 (98206098556788) true).map Grid.toRows)
private def box27029_8_gram25_right : Option (Grid 12) := box27029_8_gram25_rightRows.map Grid.ofRows
private theorem box27029_8_gram25_right_eq : splitChild? row27029Orientation.signs box27029_8_gram11_right 0 0 1 11 (98206098556788) true = box27029_8_gram25_right := by decide +kernel

private def box27029_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram25_left.bind (run row27029Orientation.signs 26 0x4251b051a341502121b05410a4b8ba75a17593b484b3b251b051b431502121b0b210b2a7a1b571b550b1b781b751b451b051b031))).map Grid.toRows)
private def box27029_8_gram26_run0 : Option (Grid 12) := box27029_8_gram26_run0Rows.map Grid.ofRows
private theorem box27029_8_gram26_run0_eq : (box27029_8_gram25_left.bind (run row27029Orientation.signs 26 0x4251b051a341502121b05410a4b8ba75a17593b484b3b251b051b431502121b0b210b2a7a1b571b550b1b781b751b451b051b031)) = box27029_8_gram26_run0 := by decide +kernel

private theorem box27029_8_gram26_run : box27029_8_gram25_left.bind (run row27029Orientation.signs 26 0x4251b051a341502121b05410a4b8ba75a17593b484b3b251b051b431502121b0b210b2a7a1b571b550b1b781b751b451b051b031) = box27029_8_gram26_run0 :=
  box27029_8_gram26_run0_eq

private def box27029_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram26_run0 0 0 3 11 (-41452358527301) false).map Grid.toRows)
private def box27029_8_gram26_left : Option (Grid 12) := box27029_8_gram26_leftRows.map Grid.ofRows
private theorem box27029_8_gram26_left_eq : splitChild? row27029Orientation.signs box27029_8_gram26_run0 0 0 3 11 (-41452358527301) false = box27029_8_gram26_left := by decide +kernel

private def box27029_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram26_run0 0 0 3 11 (-41452358527301) true).map Grid.toRows)
private def box27029_8_gram26_right : Option (Grid 12) := box27029_8_gram26_rightRows.map Grid.ofRows
private theorem box27029_8_gram26_right_eq : splitChild? row27029Orientation.signs box27029_8_gram26_run0 0 0 3 11 (-41452358527301) true = box27029_8_gram26_right := by decide +kernel

private def box27029_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram26_left.bind (run row27029Orientation.signs 28 0x529495a34231214095ba42a992b6a4b3b9a3a253925395baa3b8a3b7ba7593b4b943b781423121b0321073b593b481b3a3b153b1b251b431))).map Grid.toRows)
private def box27029_8_gram27_run0 : Option (Grid 12) := box27029_8_gram27_run0Rows.map Grid.ofRows
private theorem box27029_8_gram27_run0_eq : (box27029_8_gram26_left.bind (run row27029Orientation.signs 28 0x529495a34231214095ba42a992b6a4b3b9a3a253925395baa3b8a3b7ba7593b4b943b781423121b0321073b593b481b3a3b153b1b251b431)) = box27029_8_gram27_run0 := by decide +kernel

private theorem box27029_8_gram27_run : box27029_8_gram26_left.bind (run row27029Orientation.signs 28 0x529495a34231214095ba42a992b6a4b3b9a3a253925395baa3b8a3b7ba7593b4b943b781423121b0321073b593b481b3a3b153b1b251b431) = box27029_8_gram27_run0 :=
  box27029_8_gram27_run0_eq

def box27029_8_gram27 : Tree 12 := .close 28 0x529495a34231214095ba42a992b6a4b3b9a3a253925395baa3b8a3b7ba7593b4b943b781423121b0321073b593b481b3a3b153b1b251b431
private theorem box27029_8_gram27_checked : box27029_8_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram27_run (by decide +kernel)

private def box27029_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram26_right.bind (run row27029Orientation.signs 32 0x4230321042a9a4b892b6ba75925495b39253b94332b1b251a2514231b721213054105310b2105210321095ba42b693b484b3b94332b150b1b251b431b231b03121b03210))).map Grid.toRows)
private def box27029_8_gram28_run0 : Option (Grid 12) := box27029_8_gram28_run0Rows.map Grid.ofRows
private theorem box27029_8_gram28_run0_eq : (box27029_8_gram26_right.bind (run row27029Orientation.signs 32 0x4230321042a9a4b892b6ba75925495b39253b94332b1b251a2514231b721213054105310b2105210321095ba42b693b484b3b94332b150b1b251b431b231b03121b03210)) = box27029_8_gram28_run0 := by decide +kernel

private def box27029_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram28_run0.bind (run row27029Orientation.signs 2 0x42303210))).map Grid.toRows)
private def box27029_8_gram28_run32 : Option (Grid 12) := box27029_8_gram28_run32Rows.map Grid.ofRows
private theorem box27029_8_gram28_run32_eq : (box27029_8_gram28_run0.bind (run row27029Orientation.signs 2 0x42303210)) = box27029_8_gram28_run32 := by decide +kernel

private theorem box27029_8_gram28_run : box27029_8_gram26_right.bind (run row27029Orientation.signs 34 0x4230321042a9a4b892b6ba75925495b39253b94332b1b251a2514231b721213054105310b2105210321095ba42b693b484b3b94332b150b1b251b431b231b03121b03210) = box27029_8_gram28_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x4230321042a9a4b892b6ba75925495b39253b94332b1b251a2514231b721213054105310b2105210321095ba42b693b484b3b94332b150b1b251b431b231b03121b03210 box27029_8_gram28_run0_eq (box27029_8_gram28_run32_eq)

def box27029_8_gram28 : Tree 12 := .close 34 0x4230321042a9a4b892b6ba75925495b39253b94332b1b251a2514231b721213054105310b2105210321095ba42b693b484b3b94332b150b1b251b431b231b03121b03210
private theorem box27029_8_gram28_checked : box27029_8_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram28_run (by decide +kernel)

def box27029_8_gram26 : Tree 12 := .split 26 0x4251b051a341502121b05410a4b8ba75a17593b484b3b251b051b431502121b0b210b2a7a1b571b550b1b781b751b451b051b031 3 11 (-41452358527301) box27029_8_gram27 box27029_8_gram28
private theorem box27029_8_gram26_checked : box27029_8_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram26_run box27029_8_gram26_left_eq box27029_8_gram26_right_eq box27029_8_gram27_checked box27029_8_gram28_checked

private def box27029_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram25_right.bind (run row27029Orientation.signs 3 0x61b5b451b051))).map Grid.toRows)
private def box27029_8_gram29_run0 : Option (Grid 12) := box27029_8_gram29_run0Rows.map Grid.ofRows
private theorem box27029_8_gram29_run0_eq : (box27029_8_gram25_right.bind (run row27029Orientation.signs 3 0x61b5b451b051)) = box27029_8_gram29_run0 := by decide +kernel

private theorem box27029_8_gram29_run : box27029_8_gram25_right.bind (run row27029Orientation.signs 3 0x61b5b451b051) = box27029_8_gram29_run0 :=
  box27029_8_gram29_run0_eq

private def box27029_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram29_run0 0 0 3 11 (-41452358527301) false).map Grid.toRows)
private def box27029_8_gram29_left : Option (Grid 12) := box27029_8_gram29_leftRows.map Grid.ofRows
private theorem box27029_8_gram29_left_eq : splitChild? row27029Orientation.signs box27029_8_gram29_run0 0 0 3 11 (-41452358527301) false = box27029_8_gram29_left := by decide +kernel

private def box27029_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram29_run0 0 0 3 11 (-41452358527301) true).map Grid.toRows)
private def box27029_8_gram29_right : Option (Grid 12) := box27029_8_gram29_rightRows.map Grid.ofRows
private theorem box27029_8_gram29_right_eq : splitChild? row27029Orientation.signs box27029_8_gram29_run0 0 0 3 11 (-41452358527301) true = box27029_8_gram29_right := by decide +kernel

private def box27029_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram29_left.bind (run row27029Orientation.signs 3 0x4210b430b031))).map Grid.toRows)
private def box27029_8_gram30_run0 : Option (Grid 12) := box27029_8_gram30_run0Rows.map Grid.ofRows
private theorem box27029_8_gram30_run0_eq : (box27029_8_gram29_left.bind (run row27029Orientation.signs 3 0x4210b430b031)) = box27029_8_gram30_run0 := by decide +kernel

private theorem box27029_8_gram30_run : box27029_8_gram29_left.bind (run row27029Orientation.signs 3 0x4210b430b031) = box27029_8_gram30_run0 :=
  box27029_8_gram30_run0_eq

private def box27029_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram30_run0 0 0 1 11 (109096769331200) false).map Grid.toRows)
private def box27029_8_gram30_left : Option (Grid 12) := box27029_8_gram30_leftRows.map Grid.ofRows
private theorem box27029_8_gram30_left_eq : splitChild? row27029Orientation.signs box27029_8_gram30_run0 0 0 1 11 (109096769331200) false = box27029_8_gram30_left := by decide +kernel

private def box27029_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram30_run0 0 0 1 11 (109096769331200) true).map Grid.toRows)
private def box27029_8_gram30_right : Option (Grid 12) := box27029_8_gram30_rightRows.map Grid.ofRows
private theorem box27029_8_gram30_right_eq : splitChild? row27029Orientation.signs box27029_8_gram30_run0 0 0 1 11 (109096769331200) true = box27029_8_gram30_right := by decide +kernel

private def box27029_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram30_left.bind (run row27029Orientation.signs 32 0x954242315421214042303210429532959354925495a395ba92b642b6b9a3a3b142312180321064a9a4b8a3b8ba75a175b7818271a1b8a3b7a3b573b571b58043b78121b05410b21093b484b381b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_8_gram31_run0 : Option (Grid 12) := box27029_8_gram31_run0Rows.map Grid.ofRows
private theorem box27029_8_gram31_run0_eq : (box27029_8_gram30_left.bind (run row27029Orientation.signs 32 0x954242315421214042303210429532959354925495a395ba92b642b6b9a3a3b142312180321064a9a4b8a3b8ba75a175b7818271a1b8a3b7a3b573b571b58043b78121b05410b21093b484b381b3b25353b150b1b431b031)) = box27029_8_gram31_run0 := by decide +kernel

private def box27029_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram31_run0.bind (run row27029Orientation.signs 12 0x954242315421214042303210429532959354925495a395ba))).map Grid.toRows)
private def box27029_8_gram31_run32 : Option (Grid 12) := box27029_8_gram31_run32Rows.map Grid.ofRows
private theorem box27029_8_gram31_run32_eq : (box27029_8_gram31_run0.bind (run row27029Orientation.signs 12 0x954242315421214042303210429532959354925495a395ba)) = box27029_8_gram31_run32 := by decide +kernel

private theorem box27029_8_gram31_run : box27029_8_gram30_left.bind (run row27029Orientation.signs 44 0x954242315421214042303210429532959354925495a395ba92b642b6b9a3a3b142312180321064a9a4b8a3b8ba75a175b7818271a1b8a3b7a3b573b571b58043b78121b05410b21093b484b381b3b25353b150b1b431b031) = box27029_8_gram31_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0x954242315421214042303210429532959354925495a395ba92b642b6b9a3a3b142312180321064a9a4b8a3b8ba75a175b7818271a1b8a3b7a3b573b571b58043b78121b05410b21093b484b381b3b25353b150b1b431b031 box27029_8_gram31_run0_eq (box27029_8_gram31_run32_eq)

def box27029_8_gram31 : Tree 12 := .close 44 0x954242315421214042303210429532959354925495a395ba92b642b6b9a3a3b142312180321064a9a4b8a3b8ba75a175b7818271a1b8a3b7a3b573b571b58043b78121b05410b21093b484b381b3b25353b150b1b431b031
private theorem box27029_8_gram31_checked : box27029_8_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram31_run (by decide +kernel)

private def box27029_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram30_right.bind (run row27029Orientation.signs 32 0x65b36372827132102180a3b873a5a3b476b185b165b1b7818271a341852161b02180a4b8a3b7a3b571b5ba75b7818271a1b863b481b38143804321b064a9a4b873b861b584b3b253605253b150b1b781b431b031))).map Grid.toRows)
private def box27029_8_gram32_run0 : Option (Grid 12) := box27029_8_gram32_run0Rows.map Grid.ofRows
private theorem box27029_8_gram32_run0_eq : (box27029_8_gram30_right.bind (run row27029Orientation.signs 32 0x65b36372827132102180a3b873a5a3b476b185b165b1b7818271a341852161b02180a4b8a3b7a3b571b5ba75b7818271a1b863b481b38143804321b064a9a4b873b861b584b3b253605253b150b1b781b431b031)) = box27029_8_gram32_run0 := by decide +kernel

private def box27029_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram32_run0.bind (run row27029Orientation.signs 10 0x65b36372827132102180a3b873a5a3b476b185b1))).map Grid.toRows)
private def box27029_8_gram32_run32 : Option (Grid 12) := box27029_8_gram32_run32Rows.map Grid.ofRows
private theorem box27029_8_gram32_run32_eq : (box27029_8_gram32_run0.bind (run row27029Orientation.signs 10 0x65b36372827132102180a3b873a5a3b476b185b1)) = box27029_8_gram32_run32 := by decide +kernel

private theorem box27029_8_gram32_run : box27029_8_gram30_right.bind (run row27029Orientation.signs 42 0x65b36372827132102180a3b873a5a3b476b185b165b1b7818271a341852161b02180a4b8a3b7a3b571b5ba75b7818271a1b863b481b38143804321b064a9a4b873b861b584b3b253605253b150b1b781b431b031) = box27029_8_gram32_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0x65b36372827132102180a3b873a5a3b476b185b165b1b7818271a341852161b02180a4b8a3b7a3b571b5ba75b7818271a1b863b481b38143804321b064a9a4b873b861b584b3b253605253b150b1b781b431b031 box27029_8_gram32_run0_eq (box27029_8_gram32_run32_eq)

private def box27029_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram32_run32 0 0 3 11 (-51063020591905) false).map Grid.toRows)
private def box27029_8_gram32_left : Option (Grid 12) := box27029_8_gram32_leftRows.map Grid.ofRows
private theorem box27029_8_gram32_left_eq : splitChild? row27029Orientation.signs box27029_8_gram32_run32 0 0 3 11 (-51063020591905) false = box27029_8_gram32_left := by decide +kernel

private def box27029_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram32_run32 0 0 3 11 (-51063020591905) true).map Grid.toRows)
private def box27029_8_gram32_right : Option (Grid 12) := box27029_8_gram32_rightRows.map Grid.ofRows
private theorem box27029_8_gram32_right_eq : splitChild? row27029Orientation.signs box27029_8_gram32_run32 0 0 3 11 (-51063020591905) true = box27029_8_gram32_right := by decide +kernel

private def box27029_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram32_left.bind (run row27029Orientation.signs 21 0x542042a992b6b9a3ba53b253a253925342313210a3b8a3b493b495a4a4b354b353b150b1b431b0312180))).map Grid.toRows)
private def box27029_8_gram33_run0 : Option (Grid 12) := box27029_8_gram33_run0Rows.map Grid.ofRows
private theorem box27029_8_gram33_run0_eq : (box27029_8_gram32_left.bind (run row27029Orientation.signs 21 0x542042a992b6b9a3ba53b253a253925342313210a3b8a3b493b495a4a4b354b353b150b1b431b0312180)) = box27029_8_gram33_run0 := by decide +kernel

private theorem box27029_8_gram33_run : box27029_8_gram32_left.bind (run row27029Orientation.signs 21 0x542042a992b6b9a3ba53b253a253925342313210a3b8a3b493b495a4a4b354b353b150b1b431b0312180) = box27029_8_gram33_run0 :=
  box27029_8_gram33_run0_eq

def box27029_8_gram33 : Tree 12 := .close 21 0x542042a992b6b9a3ba53b253a253925342313210a3b8a3b493b495a4a4b354b353b150b1b431b0312180
private theorem box27029_8_gram33_checked : box27029_8_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram33_run (by decide +kernel)

private def box27029_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram32_right.bind (run row27029Orientation.signs 31 0x32b6b29663959354925465b3b9a395a3ba53b953b2539253423163503210a3b8a875a3b493b463b460b485b365b354b3ba53605353b150b1b431b0312180))).map Grid.toRows)
private def box27029_8_gram34_run0 : Option (Grid 12) := box27029_8_gram34_run0Rows.map Grid.ofRows
private theorem box27029_8_gram34_run0_eq : (box27029_8_gram32_right.bind (run row27029Orientation.signs 31 0x32b6b29663959354925465b3b9a395a3ba53b953b2539253423163503210a3b8a875a3b493b463b460b485b365b354b3ba53605353b150b1b431b0312180)) = box27029_8_gram34_run0 := by decide +kernel

private theorem box27029_8_gram34_run : box27029_8_gram32_right.bind (run row27029Orientation.signs 31 0x32b6b29663959354925465b3b9a395a3ba53b953b2539253423163503210a3b8a875a3b493b463b460b485b365b354b3ba53605353b150b1b431b0312180) = box27029_8_gram34_run0 :=
  box27029_8_gram34_run0_eq

def box27029_8_gram34 : Tree 12 := .close 31 0x32b6b29663959354925465b3b9a395a3ba53b953b2539253423163503210a3b8a875a3b493b463b460b485b365b354b3ba53605353b150b1b431b0312180
private theorem box27029_8_gram34_checked : box27029_8_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram34_run (by decide +kernel)

def box27029_8_gram32 : Tree 12 := .split 42 0x65b36372827132102180a3b873a5a3b476b185b165b1b7818271a341852161b02180a4b8a3b7a3b571b5ba75b7818271a1b863b481b38143804321b064a9a4b873b861b584b3b253605253b150b1b781b431b031 3 11 (-51063020591905) box27029_8_gram33 box27029_8_gram34
private theorem box27029_8_gram32_checked : box27029_8_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram32_run box27029_8_gram32_left_eq box27029_8_gram32_right_eq box27029_8_gram33_checked box27029_8_gram34_checked

def box27029_8_gram30 : Tree 12 := .split 3 0x4210b430b031 1 11 (109096769331200) box27029_8_gram31 box27029_8_gram32
private theorem box27029_8_gram30_checked : box27029_8_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram30_run box27029_8_gram30_left_eq box27029_8_gram30_right_eq box27029_8_gram31_checked box27029_8_gram32_checked

private def box27029_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram29_right.bind (run row27029Orientation.signs 23 0x82b33210218082b33210218082b332103280218082b342838043b21093b463b484b382b380b3605250b1b431b031))).map Grid.toRows)
private def box27029_8_gram35_run0 : Option (Grid 12) := box27029_8_gram35_run0Rows.map Grid.ofRows
private theorem box27029_8_gram35_run0_eq : (box27029_8_gram29_right.bind (run row27029Orientation.signs 23 0x82b33210218082b33210218082b332103280218082b342838043b21093b463b484b382b380b3605250b1b431b031)) = box27029_8_gram35_run0 := by decide +kernel

private theorem box27029_8_gram35_run : box27029_8_gram29_right.bind (run row27029Orientation.signs 23 0x82b33210218082b33210218082b332103280218082b342838043b21093b463b484b382b380b3605250b1b431b031) = box27029_8_gram35_run0 :=
  box27029_8_gram35_run0_eq

private def box27029_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram35_run0 0 0 1 11 (109096769331200) false).map Grid.toRows)
private def box27029_8_gram35_left : Option (Grid 12) := box27029_8_gram35_leftRows.map Grid.ofRows
private theorem box27029_8_gram35_left_eq : splitChild? row27029Orientation.signs box27029_8_gram35_run0 0 0 1 11 (109096769331200) false = box27029_8_gram35_left := by decide +kernel

private def box27029_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_8_gram35_run0 0 0 1 11 (109096769331200) true).map Grid.toRows)
private def box27029_8_gram35_right : Option (Grid 12) := box27029_8_gram35_rightRows.map Grid.ofRows
private theorem box27029_8_gram35_right_eq : splitChild? row27029Orientation.signs box27029_8_gram35_run0 0 0 1 11 (109096769331200) true = box27029_8_gram35_right := by decide +kernel

private def box27029_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram35_left.bind (run row27029Orientation.signs 32 0xb952b9429542b9324231b921214042a9a28792b6b26593b465b382b3b96392534253b9439143635232b163205410b210a4b893b463b495b365b3b943605265b153b132b150b1b251b431b031502161b06320))).map Grid.toRows)
private def box27029_8_gram36_run0 : Option (Grid 12) := box27029_8_gram36_run0Rows.map Grid.ofRows
private theorem box27029_8_gram36_run0_eq : (box27029_8_gram35_left.bind (run row27029Orientation.signs 32 0xb952b9429542b9324231b921214042a9a28792b6b26593b465b382b3b96392534253b9439143635232b163205410b210a4b893b463b495b365b3b943605265b153b132b150b1b251b431b031502161b06320)) = box27029_8_gram36_run0 := by decide +kernel

private def box27029_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram36_run0.bind (run row27029Orientation.signs 9 0xb952b9429542b9324231b921214042a9a287))).map Grid.toRows)
private def box27029_8_gram36_run32 : Option (Grid 12) := box27029_8_gram36_run32Rows.map Grid.ofRows
private theorem box27029_8_gram36_run32_eq : (box27029_8_gram36_run0.bind (run row27029Orientation.signs 9 0xb952b9429542b9324231b921214042a9a287)) = box27029_8_gram36_run32 := by decide +kernel

private theorem box27029_8_gram36_run : box27029_8_gram35_left.bind (run row27029Orientation.signs 41 0xb952b9429542b9324231b921214042a9a28792b6b26593b465b382b3b96392534253b9439143635232b163205410b210a4b893b463b495b365b3b943605265b153b132b150b1b251b431b031502161b06320) = box27029_8_gram36_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0xb952b9429542b9324231b921214042a9a28792b6b26593b465b382b3b96392534253b9439143635232b163205410b210a4b893b463b495b365b3b943605265b153b132b150b1b251b431b031502161b06320 box27029_8_gram36_run0_eq (box27029_8_gram36_run32_eq)

def box27029_8_gram36 : Tree 12 := .close 41 0xb952b9429542b9324231b921214042a9a28792b6b26593b465b382b3b96392534253b9439143635232b163205410b210a4b893b463b495b365b3b943605265b153b132b150b1b251b431b031502161b06320
private theorem box27029_8_gram36_checked : box27029_8_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27029_8_gram36_run (by decide +kernel)

private def box27029_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram35_right.bind (run row27029Orientation.signs 32 0x91a5a19595b3b9639143a1726352a25121403210429693b492b465b364b392b3b9636352423121b0b26593b465b3635232806320321065b3804360b161b021b06320b210321061b563b484b3b253605265b153b150b1b431b03161b02180))).map Grid.toRows)
private def box27029_8_gram37_run0 : Option (Grid 12) := box27029_8_gram37_run0Rows.map Grid.ofRows
private theorem box27029_8_gram37_run0_eq : (box27029_8_gram35_right.bind (run row27029Orientation.signs 32 0x91a5a19595b3b9639143a1726352a25121403210429693b492b465b364b392b3b9636352423121b0b26593b465b3635232806320321065b3804360b161b021b06320b210321061b563b484b3b253605265b153b150b1b431b03161b02180)) = box27029_8_gram37_run0 := by decide +kernel

private def box27029_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_8_gram37_run0.bind (run row27029Orientation.signs 15 0x91a5a19595b3b9639143a1726352a25121403210429693b492b465b364b3))).map Grid.toRows)
private def box27029_8_gram37_run32 : Option (Grid 12) := box27029_8_gram37_run32Rows.map Grid.ofRows
private theorem box27029_8_gram37_run32_eq : (box27029_8_gram37_run0.bind (run row27029Orientation.signs 15 0x91a5a19595b3b9639143a1726352a25121403210429693b492b465b364b3)) = box27029_8_gram37_run32 := by decide +kernel

private theorem box27029_8_gram37_run : box27029_8_gram35_right.bind (run row27029Orientation.signs 47 0x91a5a19595b3b9639143a1726352a25121403210429693b492b465b364b392b3b9636352423121b0b26593b465b3635232806320321065b3804360b161b021b06320b210321061b563b484b3b253605265b153b150b1b431b03161b02180) = box27029_8_gram37_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0x91a5a19595b3b9639143a1726352a25121403210429693b492b465b364b392b3b9636352423121b0b26593b465b3635232806320321065b3804360b161b021b06320b210321061b563b484b3b253605265b153b150b1b431b03161b02180 box27029_8_gram37_run0_eq (box27029_8_gram37_run32_eq)

def box27029_8_gram37 : Tree 12 := .close 47 0x91a5a19595b3b9639143a1726352a25121403210429693b492b465b364b392b3b9636352423121b0b26593b465b3635232806320321065b3804360b161b021b06320b210321061b563b484b3b253605265b153b150b1b431b03161b02180
private theorem box27029_8_gram37_checked : box27029_8_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27029_8_gram37_run (by decide +kernel)

def box27029_8_gram35 : Tree 12 := .split 23 0x82b33210218082b33210218082b332103280218082b342838043b21093b463b484b382b380b3605250b1b431b031 1 11 (109096769331200) box27029_8_gram36 box27029_8_gram37
private theorem box27029_8_gram35_checked : box27029_8_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram35_run box27029_8_gram35_left_eq box27029_8_gram35_right_eq box27029_8_gram36_checked box27029_8_gram37_checked

def box27029_8_gram29 : Tree 12 := .split 3 0x61b5b451b051 3 11 (-41452358527301) box27029_8_gram30 box27029_8_gram35
private theorem box27029_8_gram29_checked : box27029_8_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram29_run box27029_8_gram29_left_eq box27029_8_gram29_right_eq box27029_8_gram30_checked box27029_8_gram35_checked

def box27029_8_gram25 : Tree 12 := .split 0 0x0 1 11 (98206098556788) box27029_8_gram26 box27029_8_gram29
private theorem box27029_8_gram25_checked : box27029_8_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram25_run box27029_8_gram25_left_eq box27029_8_gram25_right_eq box27029_8_gram26_checked box27029_8_gram29_checked

def box27029_8_gram11 : Tree 12 := .split 1 0xb051 3 11 (-60673682656509) box27029_8_gram12 box27029_8_gram25
private theorem box27029_8_gram11_checked : box27029_8_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram11_run box27029_8_gram11_left_eq box27029_8_gram11_right_eq box27029_8_gram12_checked box27029_8_gram25_checked

def box27029_8_gram9 : Tree 12 := .split 0 0x0 1 11 (76424757007964) box27029_8_gram10 box27029_8_gram11
private theorem box27029_8_gram9_checked : box27029_8_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram9_run box27029_8_gram9_left_eq box27029_8_gram9_right_eq box27029_8_gram10_checked box27029_8_gram11_checked

def box27029_8_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-99116330914926) box27029_8_gram2 box27029_8_gram9
theorem box27029_8_gram1_checked : box27029_8_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_8_gram1_run box27029_8_gram1_left_eq box27029_8_gram1_right_eq box27029_8_gram2_checked box27029_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
