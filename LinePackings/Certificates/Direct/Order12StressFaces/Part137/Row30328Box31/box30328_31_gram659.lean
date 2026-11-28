module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_31_gram659_run : box30328_31_gram658_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram658_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram658_left

private def box30328_31_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram658_left 0 0 0 5 (187289763459257) false).map Grid.toRows)
private def box30328_31_gram659_left : Option (Grid 12) := box30328_31_gram659_leftRows.map Grid.ofRows
private theorem box30328_31_gram659_left_eq : splitChild? row30328Orientation.signs box30328_31_gram658_left 0 0 0 5 (187289763459257) false = box30328_31_gram659_left := by decide +kernel

private def box30328_31_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram658_left 0 0 0 5 (187289763459257) true).map Grid.toRows)
private def box30328_31_gram659_right : Option (Grid 12) := box30328_31_gram659_rightRows.map Grid.ofRows
private theorem box30328_31_gram659_right_eq : splitChild? row30328Orientation.signs box30328_31_gram658_left 0 0 0 5 (187289763459257) true = box30328_31_gram659_right := by decide +kernel

private theorem box30328_31_gram660_run : box30328_31_gram659_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram659_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram659_left

private def box30328_31_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram659_left 0 0 0 7 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram660_left : Option (Grid 12) := box30328_31_gram660_leftRows.map Grid.ofRows
private theorem box30328_31_gram660_left_eq : splitChild? row30328Orientation.signs box30328_31_gram659_left 0 0 0 7 (97653386698533) false = box30328_31_gram660_left := by decide +kernel

private def box30328_31_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram659_left 0 0 0 7 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram660_right : Option (Grid 12) := box30328_31_gram660_rightRows.map Grid.ofRows
private theorem box30328_31_gram660_right_eq : splitChild? row30328Orientation.signs box30328_31_gram659_left 0 0 0 7 (97653386698533) true = box30328_31_gram660_right := by decide +kernel

private theorem box30328_31_gram661_run : box30328_31_gram660_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram660_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram660_left

private def box30328_31_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram660_left 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram661_left : Option (Grid 12) := box30328_31_gram661_leftRows.map Grid.ofRows
private theorem box30328_31_gram661_left_eq : splitChild? row30328Orientation.signs box30328_31_gram660_left 0 0 5 7 (-190008291879914) false = box30328_31_gram661_left := by decide +kernel

private def box30328_31_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram660_left 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram661_right : Option (Grid 12) := box30328_31_gram661_rightRows.map Grid.ofRows
private theorem box30328_31_gram661_right_eq : splitChild? row30328Orientation.signs box30328_31_gram660_left 0 0 5 7 (-190008291879914) true = box30328_31_gram661_right := by decide +kernel

private def box30328_31_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram661_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram662_run0 : Option (Grid 12) := box30328_31_gram662_run0Rows.map Grid.ofRows
private theorem box30328_31_gram662_run0_eq : (box30328_31_gram661_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram662_run0 := by decide +kernel

private theorem box30328_31_gram662_run : box30328_31_gram661_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram662_run0 :=
  box30328_31_gram662_run0_eq

def box30328_31_gram662 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram662_checked : box30328_31_gram662.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram661_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram662_run (by decide +kernel)

private def box30328_31_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram661_right.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_31_gram663_run0 : Option (Grid 12) := box30328_31_gram663_run0Rows.map Grid.ofRows
private theorem box30328_31_gram663_run0_eq : (box30328_31_gram661_right.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_31_gram663_run0 := by decide +kernel

private theorem box30328_31_gram663_run : box30328_31_gram661_right.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_31_gram663_run0 :=
  box30328_31_gram663_run0_eq

private def box30328_31_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram663_run0 0 0 0 5 (176085216364166) false).map Grid.toRows)
private def box30328_31_gram663_left : Option (Grid 12) := box30328_31_gram663_leftRows.map Grid.ofRows
private theorem box30328_31_gram663_left_eq : splitChild? row30328Orientation.signs box30328_31_gram663_run0 0 0 0 5 (176085216364166) false = box30328_31_gram663_left := by decide +kernel

private def box30328_31_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram663_run0 0 0 0 5 (176085216364166) true).map Grid.toRows)
private def box30328_31_gram663_right : Option (Grid 12) := box30328_31_gram663_rightRows.map Grid.ofRows
private theorem box30328_31_gram663_right_eq : splitChild? row30328Orientation.signs box30328_31_gram663_run0 0 0 0 5 (176085216364166) true = box30328_31_gram663_right := by decide +kernel

private def box30328_31_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram663_left.bind (run row30328Orientation.signs 23 0x6372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b05272502150))).map Grid.toRows)
private def box30328_31_gram664_run0 : Option (Grid 12) := box30328_31_gram664_run0Rows.map Grid.ofRows
private theorem box30328_31_gram664_run0_eq : (box30328_31_gram663_left.bind (run row30328Orientation.signs 23 0x6372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b05272502150)) = box30328_31_gram664_run0 := by decide +kernel

private theorem box30328_31_gram664_run : box30328_31_gram663_left.bind (run row30328Orientation.signs 23 0x6372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b05272502150) = box30328_31_gram664_run0 :=
  box30328_31_gram664_run0_eq

private def box30328_31_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram664_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram664_left : Option (Grid 12) := box30328_31_gram664_leftRows.map Grid.ofRows
private theorem box30328_31_gram664_left_eq : splitChild? row30328Orientation.signs box30328_31_gram664_run0 0 0 0 7 (86448839603442) false = box30328_31_gram664_left := by decide +kernel

private def box30328_31_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram664_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram664_right : Option (Grid 12) := box30328_31_gram664_rightRows.map Grid.ofRows
private theorem box30328_31_gram664_right_eq : splitChild? row30328Orientation.signs box30328_31_gram664_run0 0 0 0 7 (86448839603442) true = box30328_31_gram664_right := by decide +kernel

private def box30328_31_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram664_left.bind (run row30328Orientation.signs 3 0x6370607272a0))).map Grid.toRows)
private def box30328_31_gram665_run0 : Option (Grid 12) := box30328_31_gram665_run0Rows.map Grid.ofRows
private theorem box30328_31_gram665_run0_eq : (box30328_31_gram664_left.bind (run row30328Orientation.signs 3 0x6370607272a0)) = box30328_31_gram665_run0 := by decide +kernel

private theorem box30328_31_gram665_run : box30328_31_gram664_left.bind (run row30328Orientation.signs 3 0x6370607272a0) = box30328_31_gram665_run0 :=
  box30328_31_gram665_run0_eq

private def box30328_31_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram665_run0 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram665_left : Option (Grid 12) := box30328_31_gram665_leftRows.map Grid.ofRows
private theorem box30328_31_gram665_left_eq : splitChild? row30328Orientation.signs box30328_31_gram665_run0 0 0 5 7 (-180163008995152) false = box30328_31_gram665_left := by decide +kernel

private def box30328_31_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram665_run0 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram665_right : Option (Grid 12) := box30328_31_gram665_rightRows.map Grid.ofRows
private theorem box30328_31_gram665_right_eq : splitChild? row30328Orientation.signs box30328_31_gram665_run0 0 0 5 7 (-180163008995152) true = box30328_31_gram665_right := by decide +kernel

private def box30328_31_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram665_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram666_run0 : Option (Grid 12) := box30328_31_gram666_run0Rows.map Grid.ofRows
private theorem box30328_31_gram666_run0_eq : (box30328_31_gram665_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram666_run0 := by decide +kernel

private theorem box30328_31_gram666_run : box30328_31_gram665_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram666_run0 :=
  box30328_31_gram666_run0_eq

def box30328_31_gram666 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram666_checked : box30328_31_gram666.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram665_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram666_run (by decide +kernel)

private def box30328_31_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram665_right.bind (run row30328Orientation.signs 32 0x658386535382853263707630652063b882b6607386538253653263b853b782b6b3a5867387536572b3706370b3105310321063b8865365a03170312063b8b3a7a0b56072b052a051a6b0a1b071b0b2a072a0b370a37063703270a2b5a0b5b1a5b0a586736072b052a051a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_31_gram667_run0 : Option (Grid 12) := box30328_31_gram667_run0Rows.map Grid.ofRows
private theorem box30328_31_gram667_run0_eq : (box30328_31_gram665_right.bind (run row30328Orientation.signs 32 0x658386535382853263707630652063b882b6607386538253653263b853b782b6b3a5867387536572b3706370b3105310321063b8865365a03170312063b8b3a7a0b56072b052a051a6b0a1b071b0b2a072a0b370a37063703270a2b5a0b5b1a5b0a586736072b052a051a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5ba7587535370)) = box30328_31_gram667_run0 := by decide +kernel

private def box30328_31_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram667_run0.bind (run row30328Orientation.signs 32 0x658386535382853263707630652063b882b6607386538253653263b853b782b6b3a5867387536572b3706370b3105310321063b8865365a03170312063b8b3a7a0b5))).map Grid.toRows)
private def box30328_31_gram667_run32 : Option (Grid 12) := box30328_31_gram667_run32Rows.map Grid.ofRows
private theorem box30328_31_gram667_run32_eq : (box30328_31_gram667_run0.bind (run row30328Orientation.signs 32 0x658386535382853263707630652063b882b6607386538253653263b853b782b6b3a5867387536572b3706370b3105310321063b8865365a03170312063b8b3a7a0b5)) = box30328_31_gram667_run32 := by decide +kernel

private def box30328_31_gram667_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram667_run32.bind (run row30328Orientation.signs 1 0x6583))).map Grid.toRows)
private def box30328_31_gram667_run64 : Option (Grid 12) := box30328_31_gram667_run64Rows.map Grid.ofRows
private theorem box30328_31_gram667_run64_eq : (box30328_31_gram667_run32.bind (run row30328Orientation.signs 1 0x6583)) = box30328_31_gram667_run64 := by decide +kernel

private theorem box30328_31_gram667_run : box30328_31_gram665_right.bind (run row30328Orientation.signs 65 0x658386535382853263707630652063b882b6607386538253653263b853b782b6b3a5867387536572b3706370b3105310321063b8865365a03170312063b8b3a7a0b56072b052a051a6b0a1b071b0b2a072a0b370a37063703270a2b5a0b5b1a5b0a586736072b052a051a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5ba7587535370) = box30328_31_gram667_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x658386535382853263707630652063b882b6607386538253653263b853b782b6b3a5867387536572b3706370b3105310321063b8865365a03170312063b8b3a7a0b56072b052a051a6b0a1b071b0b2a072a0b370a37063703270a2b5a0b5b1a5b0a586736072b052a051a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5ba7587535370 box30328_31_gram667_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x658386535382853263707630652063b882b6607386538253653263b853b782b6b3a5867387536572b3706370b3105310321063b8865365a03170312063b8b3a7a0b5 box30328_31_gram667_run32_eq (box30328_31_gram667_run64_eq))

def box30328_31_gram667 : Tree 12 := .close 65 0x658386535382853263707630652063b882b6607386538253653263b853b782b6b3a5867387536572b3706370b3105310321063b8865365a03170312063b8b3a7a0b56072b052a051a6b0a1b071b0b2a072a0b370a37063703270a2b5a0b5b1a5b0a586736072b052a051a1b0b2a072a0a2b572b5a0b5b1a571a5b0a5ba7587535370
private theorem box30328_31_gram667_checked : box30328_31_gram667.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram665_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram667_run (by decide +kernel)

def box30328_31_gram665 : Tree 12 := .split 3 0x6370607272a0 5 7 (-180163008995152) box30328_31_gram666 box30328_31_gram667
private theorem box30328_31_gram665_checked : box30328_31_gram665.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram664_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram665_run box30328_31_gram665_left_eq box30328_31_gram665_right_eq box30328_31_gram666_checked box30328_31_gram667_checked

private def box30328_31_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram664_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram668_run0 : Option (Grid 12) := box30328_31_gram668_run0Rows.map Grid.ofRows
private theorem box30328_31_gram668_run0_eq : (box30328_31_gram664_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram668_run0 := by decide +kernel

private theorem box30328_31_gram668_run : box30328_31_gram664_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram668_run0 :=
  box30328_31_gram668_run0_eq

def box30328_31_gram668 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram668_checked : box30328_31_gram668.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram664_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram668_run (by decide +kernel)

def box30328_31_gram664 : Tree 12 := .split 23 0x6372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b05272502150 0 7 (86448839603442) box30328_31_gram665 box30328_31_gram668
private theorem box30328_31_gram664_checked : box30328_31_gram664.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram663_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram664_run box30328_31_gram664_left_eq box30328_31_gram664_right_eq box30328_31_gram665_checked box30328_31_gram668_checked

private def box30328_31_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram663_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram669_run0 : Option (Grid 12) := box30328_31_gram669_run0Rows.map Grid.ofRows
private theorem box30328_31_gram669_run0_eq : (box30328_31_gram663_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram669_run0 := by decide +kernel

private theorem box30328_31_gram669_run : box30328_31_gram663_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram669_run0 :=
  box30328_31_gram669_run0_eq

def box30328_31_gram669 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram669_checked : box30328_31_gram669.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram663_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram669_run (by decide +kernel)

def box30328_31_gram663 : Tree 12 := .split 2 0xb2a5ba75 0 5 (176085216364166) box30328_31_gram664 box30328_31_gram669
private theorem box30328_31_gram663_checked : box30328_31_gram663.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram661_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram663_run box30328_31_gram663_left_eq box30328_31_gram663_right_eq box30328_31_gram664_checked box30328_31_gram669_checked

def box30328_31_gram661 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram662 box30328_31_gram663
private theorem box30328_31_gram661_checked : box30328_31_gram661.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram660_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram661_run box30328_31_gram661_left_eq box30328_31_gram661_right_eq box30328_31_gram662_checked box30328_31_gram663_checked

private def box30328_31_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram660_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram670_run0 : Option (Grid 12) := box30328_31_gram670_run0Rows.map Grid.ofRows
private theorem box30328_31_gram670_run0_eq : (box30328_31_gram660_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram670_run0 := by decide +kernel

private theorem box30328_31_gram670_run : box30328_31_gram660_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram670_run0 :=
  box30328_31_gram670_run0_eq

def box30328_31_gram670 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram670_checked : box30328_31_gram670.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram660_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram670_run (by decide +kernel)

def box30328_31_gram660 : Tree 12 := .split 0 0x0 0 7 (97653386698533) box30328_31_gram661 box30328_31_gram670
private theorem box30328_31_gram660_checked : box30328_31_gram660.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram659_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram660_run box30328_31_gram660_left_eq box30328_31_gram660_right_eq box30328_31_gram661_checked box30328_31_gram670_checked

private def box30328_31_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram659_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram671_run0 : Option (Grid 12) := box30328_31_gram671_run0Rows.map Grid.ofRows
private theorem box30328_31_gram671_run0_eq : (box30328_31_gram659_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram671_run0 := by decide +kernel

private theorem box30328_31_gram671_run : box30328_31_gram659_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram671_run0 :=
  box30328_31_gram671_run0_eq

def box30328_31_gram671 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram671_checked : box30328_31_gram671.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram659_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram671_run (by decide +kernel)

def box30328_31_gram659 : Tree 12 := .split 0 0x0 0 5 (187289763459257) box30328_31_gram660 box30328_31_gram671
theorem box30328_31_gram659_checked : box30328_31_gram659.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram658_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram659_run box30328_31_gram659_left_eq box30328_31_gram659_right_eq box30328_31_gram660_checked box30328_31_gram671_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
