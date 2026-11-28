module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box26864_13_start : Option (Grid 12) := box26864_13_startRows.map Grid.ofRows
private theorem box26864_13_start_eq : (some (angleStart row26864Pattern row26864Cuts (208590549928640, 208959985835573))) = box26864_13_start := by decide +kernel

private def box26864_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_start.bind (run row26864Orientation.signs 6 0x7184a0839043804380412130))).map Grid.toRows)
private def box26864_13_gram0_run0 : Option (Grid 12) := box26864_13_gram0_run0Rows.map Grid.ofRows
private theorem box26864_13_gram0_run0_eq : (box26864_13_start.bind (run row26864Orientation.signs 6 0x7184a0839043804380412130)) = box26864_13_gram0_run0 := by decide +kernel

private theorem box26864_13_gram0_run : box26864_13_start.bind (run row26864Orientation.signs 6 0x7184a0839043804380412130) = box26864_13_gram0_run0 :=
  box26864_13_gram0_run0_eq

private def box26864_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram0_run0 0 0 1 7 (-47279264902689) false).map Grid.toRows)
private def box26864_13_gram0_left : Option (Grid 12) := box26864_13_gram0_leftRows.map Grid.ofRows
private theorem box26864_13_gram0_left_eq : splitChild? row26864Orientation.signs box26864_13_gram0_run0 0 0 1 7 (-47279264902689) false = box26864_13_gram0_left := by decide +kernel

private def box26864_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram0_run0 0 0 1 7 (-47279264902689) true).map Grid.toRows)
private def box26864_13_gram0_right : Option (Grid 12) := box26864_13_gram0_rightRows.map Grid.ofRows
private theorem box26864_13_gram0_right_eq : splitChild? row26864Orientation.signs box26864_13_gram0_run0 0 0 1 7 (-47279264902689) true = box26864_13_gram0_right := by decide +kernel

private def box26864_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_13_gram1_run0 : Option (Grid 12) := box26864_13_gram1_run0Rows.map Grid.ofRows
private theorem box26864_13_gram1_run0_eq : (box26864_13_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_13_gram1_run0 := by decide +kernel

private theorem box26864_13_gram1_run : box26864_13_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_13_gram1_run0 :=
  box26864_13_gram1_run0_eq

private def box26864_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram1_run0 0 0 1 10 (102778817596736) false).map Grid.toRows)
private def box26864_13_gram1_left : Option (Grid 12) := box26864_13_gram1_leftRows.map Grid.ofRows
private theorem box26864_13_gram1_left_eq : splitChild? row26864Orientation.signs box26864_13_gram1_run0 0 0 1 10 (102778817596736) false = box26864_13_gram1_left := by decide +kernel

private def box26864_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram1_run0 0 0 1 10 (102778817596736) true).map Grid.toRows)
private def box26864_13_gram1_right : Option (Grid 12) := box26864_13_gram1_rightRows.map Grid.ofRows
private theorem box26864_13_gram1_right_eq : splitChild? row26864Orientation.signs box26864_13_gram1_run0 0 0 1 10 (102778817596736) true = box26864_13_gram1_right := by decide +kernel

private theorem box26864_13_gram2_run : box26864_13_gram1_left.bind (run row26864Orientation.signs 0 0x0) = box26864_13_gram1_left :=
  run_from_zero row26864Orientation.signs 0 box26864_13_gram1_left

private def box26864_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram1_left 0 0 1 7 (-103632835530926) false).map Grid.toRows)
private def box26864_13_gram2_left : Option (Grid 12) := box26864_13_gram2_leftRows.map Grid.ofRows
private theorem box26864_13_gram2_left_eq : splitChild? row26864Orientation.signs box26864_13_gram1_left 0 0 1 7 (-103632835530926) false = box26864_13_gram2_left := by decide +kernel

private def box26864_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram1_left 0 0 1 7 (-103632835530926) true).map Grid.toRows)
private def box26864_13_gram2_right : Option (Grid 12) := box26864_13_gram2_rightRows.map Grid.ofRows
private theorem box26864_13_gram2_right_eq : splitChild? row26864Orientation.signs box26864_13_gram1_left 0 0 1 7 (-103632835530926) true = box26864_13_gram2_right := by decide +kernel

private def box26864_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram2_left.bind (run row26864Orientation.signs 24 0x74a9a97474a9a974742142318721321074a9218082303210428132802180823032102180823032107180827090727081))).map Grid.toRows)
private def box26864_13_gram3_run0 : Option (Grid 12) := box26864_13_gram3_run0Rows.map Grid.ofRows
private theorem box26864_13_gram3_run0_eq : (box26864_13_gram2_left.bind (run row26864Orientation.signs 24 0x74a9a97474a9a974742142318721321074a9218082303210428132802180823032102180823032107180827090727081)) = box26864_13_gram3_run0 := by decide +kernel

private theorem box26864_13_gram3_run : box26864_13_gram2_left.bind (run row26864Orientation.signs 24 0x74a9a97474a9a974742142318721321074a9218082303210428132802180823032102180823032107180827090727081) = box26864_13_gram3_run0 :=
  box26864_13_gram3_run0_eq

private def box26864_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram3_run0 0 0 1 10 (65230554849532) false).map Grid.toRows)
private def box26864_13_gram3_left : Option (Grid 12) := box26864_13_gram3_leftRows.map Grid.ofRows
private theorem box26864_13_gram3_left_eq : splitChild? row26864Orientation.signs box26864_13_gram3_run0 0 0 1 10 (65230554849532) false = box26864_13_gram3_left := by decide +kernel

private def box26864_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram3_run0 0 0 1 10 (65230554849532) true).map Grid.toRows)
private def box26864_13_gram3_right : Option (Grid 12) := box26864_13_gram3_rightRows.map Grid.ofRows
private theorem box26864_13_gram3_right_eq : splitChild? row26864Orientation.signs box26864_13_gram3_run0 0 0 1 10 (65230554849532) true = box26864_13_gram3_right := by decide +kernel

private def box26864_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram3_left.bind (run row26864Orientation.signs 15 0x3280824032404297928174a0a4809870984090a798a487a1a481a081a041))).map Grid.toRows)
private def box26864_13_gram4_run0 : Option (Grid 12) := box26864_13_gram4_run0Rows.map Grid.ofRows
private theorem box26864_13_gram4_run0_eq : (box26864_13_gram3_left.bind (run row26864Orientation.signs 15 0x3280824032404297928174a0a4809870984090a798a487a1a481a081a041)) = box26864_13_gram4_run0 := by decide +kernel

private theorem box26864_13_gram4_run : box26864_13_gram3_left.bind (run row26864Orientation.signs 15 0x3280824032404297928174a0a4809870984090a798a487a1a481a081a041) = box26864_13_gram4_run0 :=
  box26864_13_gram4_run0_eq

def box26864_13_gram4 : Tree 12 := .close 15 0x3280824032404297928174a0a4809870984090a798a487a1a481a081a041
private theorem box26864_13_gram4_checked : box26864_13_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_13_gram4_run (by decide +kernel)

private def box26864_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram3_right.bind (run row26864Orientation.signs 26 0x423032104297928432818231748021809870824074a9429790a492a3a38187a074a0a480a970a974a35454a1a481a281a081a051))).map Grid.toRows)
private def box26864_13_gram5_run0 : Option (Grid 12) := box26864_13_gram5_run0Rows.map Grid.ofRows
private theorem box26864_13_gram5_run0_eq : (box26864_13_gram3_right.bind (run row26864Orientation.signs 26 0x423032104297928432818231748021809870824074a9429790a492a3a38187a074a0a480a970a974a35454a1a481a281a081a051)) = box26864_13_gram5_run0 := by decide +kernel

private theorem box26864_13_gram5_run : box26864_13_gram3_right.bind (run row26864Orientation.signs 26 0x423032104297928432818231748021809870824074a9429790a492a3a38187a074a0a480a970a974a35454a1a481a281a081a051) = box26864_13_gram5_run0 :=
  box26864_13_gram5_run0_eq

def box26864_13_gram5 : Tree 12 := .close 26 0x423032104297928432818231748021809870824074a9429790a492a3a38187a074a0a480a970a974a35454a1a481a281a081a051
private theorem box26864_13_gram5_checked : box26864_13_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_13_gram5_run (by decide +kernel)

def box26864_13_gram3 : Tree 12 := .split 24 0x74a9a97474a9a974742142318721321074a9218082303210428132802180823032102180823032107180827090727081 1 10 (65230554849532) box26864_13_gram4 box26864_13_gram5
private theorem box26864_13_gram3_checked : box26864_13_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_13_gram3_run box26864_13_gram3_left_eq box26864_13_gram3_right_eq box26864_13_gram4_checked box26864_13_gram5_checked

private theorem box26864_13_gram6_run : box26864_13_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_13_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_13_gram2_right

private def box26864_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram2_right 0 0 1 10 (65230554849532) false).map Grid.toRows)
private def box26864_13_gram6_left : Option (Grid 12) := box26864_13_gram6_leftRows.map Grid.ofRows
private theorem box26864_13_gram6_left_eq : splitChild? row26864Orientation.signs box26864_13_gram2_right 0 0 1 10 (65230554849532) false = box26864_13_gram6_left := by decide +kernel

private def box26864_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram2_right 0 0 1 10 (65230554849532) true).map Grid.toRows)
private def box26864_13_gram6_right : Option (Grid 12) := box26864_13_gram6_rightRows.map Grid.ofRows
private theorem box26864_13_gram6_right_eq : splitChild? row26864Orientation.signs box26864_13_gram2_right 0 0 1 10 (65230554849532) true = box26864_13_gram6_right := by decide +kernel

private def box26864_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram6_left.bind (run row26864Orientation.signs 11 0x8230321074a99084a974a480748074a987a1a081a041))).map Grid.toRows)
private def box26864_13_gram7_run0 : Option (Grid 12) := box26864_13_gram7_run0Rows.map Grid.ofRows
private theorem box26864_13_gram7_run0_eq : (box26864_13_gram6_left.bind (run row26864Orientation.signs 11 0x8230321074a99084a974a480748074a987a1a081a041)) = box26864_13_gram7_run0 := by decide +kernel

private theorem box26864_13_gram7_run : box26864_13_gram6_left.bind (run row26864Orientation.signs 11 0x8230321074a99084a974a480748074a987a1a081a041) = box26864_13_gram7_run0 :=
  box26864_13_gram7_run0_eq

private def box26864_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram7_run0 0 0 1 7 (-75456050216808) false).map Grid.toRows)
private def box26864_13_gram7_left : Option (Grid 12) := box26864_13_gram7_leftRows.map Grid.ofRows
private theorem box26864_13_gram7_left_eq : splitChild? row26864Orientation.signs box26864_13_gram7_run0 0 0 1 7 (-75456050216808) false = box26864_13_gram7_left := by decide +kernel

private def box26864_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram7_run0 0 0 1 7 (-75456050216808) true).map Grid.toRows)
private def box26864_13_gram7_right : Option (Grid 12) := box26864_13_gram7_rightRows.map Grid.ofRows
private theorem box26864_13_gram7_right_eq : splitChild? row26864Orientation.signs box26864_13_gram7_run0 0 0 1 7 (-75456050216808) true = box26864_13_gram7_right := by decide +kernel

private def box26864_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram7_left.bind (run row26864Orientation.signs 13 0x9084907292a121809870a270827090a4a974917487a174817081))).map Grid.toRows)
private def box26864_13_gram8_run0 : Option (Grid 12) := box26864_13_gram8_run0Rows.map Grid.ofRows
private theorem box26864_13_gram8_run0_eq : (box26864_13_gram7_left.bind (run row26864Orientation.signs 13 0x9084907292a121809870a270827090a4a974917487a174817081)) = box26864_13_gram8_run0 := by decide +kernel

private theorem box26864_13_gram8_run : box26864_13_gram7_left.bind (run row26864Orientation.signs 13 0x9084907292a121809870a270827090a4a974917487a174817081) = box26864_13_gram8_run0 :=
  box26864_13_gram8_run0_eq

def box26864_13_gram8 : Tree 12 := .close 13 0x9084907292a121809870a270827090a4a974917487a174817081
private theorem box26864_13_gram8_checked : box26864_13_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box26864_13_gram8_run (by decide +kernel)

private def box26864_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram7_right.bind (run row26864Orientation.signs 11 0x90849072987192313280218082709174748170818271))).map Grid.toRows)
private def box26864_13_gram9_run0 : Option (Grid 12) := box26864_13_gram9_run0Rows.map Grid.ofRows
private theorem box26864_13_gram9_run0_eq : (box26864_13_gram7_right.bind (run row26864Orientation.signs 11 0x90849072987192313280218082709174748170818271)) = box26864_13_gram9_run0 := by decide +kernel

private theorem box26864_13_gram9_run : box26864_13_gram7_right.bind (run row26864Orientation.signs 11 0x90849072987192313280218082709174748170818271) = box26864_13_gram9_run0 :=
  box26864_13_gram9_run0_eq

def box26864_13_gram9 : Tree 12 := .close 11 0x90849072987192313280218082709174748170818271
private theorem box26864_13_gram9_checked : box26864_13_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box26864_13_gram9_run (by decide +kernel)

def box26864_13_gram7 : Tree 12 := .split 11 0x8230321074a99084a974a480748074a987a1a081a041 1 7 (-75456050216808) box26864_13_gram8 box26864_13_gram9
private theorem box26864_13_gram7_checked : box26864_13_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box26864_13_gram7_run box26864_13_gram7_left_eq box26864_13_gram7_right_eq box26864_13_gram8_checked box26864_13_gram9_checked

private def box26864_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram6_right.bind (run row26864Orientation.signs 20 0x21808230321021808230321021808230321021808230321098a491a487a187a082a0a480a081a051))).map Grid.toRows)
private def box26864_13_gram10_run0 : Option (Grid 12) := box26864_13_gram10_run0Rows.map Grid.ofRows
private theorem box26864_13_gram10_run0_eq : (box26864_13_gram6_right.bind (run row26864Orientation.signs 20 0x21808230321021808230321021808230321021808230321098a491a487a187a082a0a480a081a051)) = box26864_13_gram10_run0 := by decide +kernel

private theorem box26864_13_gram10_run : box26864_13_gram6_right.bind (run row26864Orientation.signs 20 0x21808230321021808230321021808230321021808230321098a491a487a187a082a0a480a081a051) = box26864_13_gram10_run0 :=
  box26864_13_gram10_run0_eq

private def box26864_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram10_run0 0 0 1 7 (-75456050216808) false).map Grid.toRows)
private def box26864_13_gram10_left : Option (Grid 12) := box26864_13_gram10_leftRows.map Grid.ofRows
private theorem box26864_13_gram10_left_eq : splitChild? row26864Orientation.signs box26864_13_gram10_run0 0 0 1 7 (-75456050216808) false = box26864_13_gram10_left := by decide +kernel

private def box26864_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram10_run0 0 0 1 7 (-75456050216808) true).map Grid.toRows)
private def box26864_13_gram10_right : Option (Grid 12) := box26864_13_gram10_rightRows.map Grid.ofRows
private theorem box26864_13_gram10_right_eq : splitChild? row26864Orientation.signs box26864_13_gram10_run0 0 0 1 7 (-75456050216808) true = box26864_13_gram10_right := by decide +kernel

private def box26864_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram10_left.bind (run row26864Orientation.signs 28 0xa97474a17490a940a497907292819041a98091809840917490729281984074a9917490729281a97174a9a97491747481708174a987a1a971))).map Grid.toRows)
private def box26864_13_gram11_run0 : Option (Grid 12) := box26864_13_gram11_run0Rows.map Grid.ofRows
private theorem box26864_13_gram11_run0_eq : (box26864_13_gram10_left.bind (run row26864Orientation.signs 28 0xa97474a17490a940a497907292819041a98091809840917490729281984074a9917490729281a97174a9a97491747481708174a987a1a971)) = box26864_13_gram11_run0 := by decide +kernel

private theorem box26864_13_gram11_run : box26864_13_gram10_left.bind (run row26864Orientation.signs 28 0xa97474a17490a940a497907292819041a98091809840917490729281984074a9917490729281a97174a9a97491747481708174a987a1a971) = box26864_13_gram11_run0 :=
  box26864_13_gram11_run0_eq

def box26864_13_gram11 : Tree 12 := .close 28 0xa97474a17490a940a497907292819041a98091809840917490729281984074a9917490729281a97174a9a97491747481708174a987a1a971
private theorem box26864_13_gram11_checked : box26864_13_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box26864_13_gram11_run (by decide +kernel)

private def box26864_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram10_right.bind (run row26864Orientation.signs 13 0xa497a98098409072928198409072748192817081917487a17481))).map Grid.toRows)
private def box26864_13_gram12_run0 : Option (Grid 12) := box26864_13_gram12_run0Rows.map Grid.ofRows
private theorem box26864_13_gram12_run0_eq : (box26864_13_gram10_right.bind (run row26864Orientation.signs 13 0xa497a98098409072928198409072748192817081917487a17481)) = box26864_13_gram12_run0 := by decide +kernel

private theorem box26864_13_gram12_run : box26864_13_gram10_right.bind (run row26864Orientation.signs 13 0xa497a98098409072928198409072748192817081917487a17481) = box26864_13_gram12_run0 :=
  box26864_13_gram12_run0_eq

def box26864_13_gram12 : Tree 12 := .close 13 0xa497a98098409072928198409072748192817081917487a17481
private theorem box26864_13_gram12_checked : box26864_13_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box26864_13_gram12_run (by decide +kernel)

def box26864_13_gram10 : Tree 12 := .split 20 0x21808230321021808230321021808230321021808230321098a491a487a187a082a0a480a081a051 1 7 (-75456050216808) box26864_13_gram11 box26864_13_gram12
private theorem box26864_13_gram10_checked : box26864_13_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_13_gram10_run box26864_13_gram10_left_eq box26864_13_gram10_right_eq box26864_13_gram11_checked box26864_13_gram12_checked

def box26864_13_gram6 : Tree 12 := .split 0 0x0 1 10 (65230554849532) box26864_13_gram7 box26864_13_gram10
private theorem box26864_13_gram6_checked : box26864_13_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_13_gram6_run box26864_13_gram6_left_eq box26864_13_gram6_right_eq box26864_13_gram7_checked box26864_13_gram10_checked

def box26864_13_gram2 : Tree 12 := .split 0 0x0 1 7 (-103632835530926) box26864_13_gram3 box26864_13_gram6
private theorem box26864_13_gram2_checked : box26864_13_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_13_gram2_run box26864_13_gram2_left_eq box26864_13_gram2_right_eq box26864_13_gram3_checked box26864_13_gram6_checked

private def box26864_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram1_right.bind (run row26864Orientation.signs 10 0x10a550a4a05454a354a1a381a184a084a451a041))).map Grid.toRows)
private def box26864_13_gram13_run0 : Option (Grid 12) := box26864_13_gram13_run0Rows.map Grid.ofRows
private theorem box26864_13_gram13_run0_eq : (box26864_13_gram1_right.bind (run row26864Orientation.signs 10 0x10a550a4a05454a354a1a381a184a084a451a041)) = box26864_13_gram13_run0 := by decide +kernel

private theorem box26864_13_gram13_run : box26864_13_gram1_right.bind (run row26864Orientation.signs 10 0x10a550a4a05454a354a1a381a184a084a451a041) = box26864_13_gram13_run0 :=
  box26864_13_gram13_run0_eq

def box26864_13_gram13 : Tree 12 := .close 10 0x10a550a4a05454a354a1a381a184a084a451a041
private theorem box26864_13_gram13_checked : box26864_13_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_13_gram13_run (by decide +kernel)

def box26864_13_gram1 : Tree 12 := .split 2 0x87407081 1 10 (102778817596736) box26864_13_gram2 box26864_13_gram13
private theorem box26864_13_gram1_checked : box26864_13_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_13_gram1_run box26864_13_gram1_left_eq box26864_13_gram1_right_eq box26864_13_gram2_checked box26864_13_gram13_checked

private def box26864_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram0_right.bind (run row26864Orientation.signs 5 0xa0727081874070818740))).map Grid.toRows)
private def box26864_13_gram14_run0 : Option (Grid 12) := box26864_13_gram14_run0Rows.map Grid.ofRows
private theorem box26864_13_gram14_run0_eq : (box26864_13_gram0_right.bind (run row26864Orientation.signs 5 0xa0727081874070818740)) = box26864_13_gram14_run0 := by decide +kernel

private theorem box26864_13_gram14_run : box26864_13_gram0_right.bind (run row26864Orientation.signs 5 0xa0727081874070818740) = box26864_13_gram14_run0 :=
  box26864_13_gram14_run0_eq

private def box26864_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram14_run0 0 0 1 10 (87468522349011) false).map Grid.toRows)
private def box26864_13_gram14_left : Option (Grid 12) := box26864_13_gram14_leftRows.map Grid.ofRows
private theorem box26864_13_gram14_left_eq : splitChild? row26864Orientation.signs box26864_13_gram14_run0 0 0 1 10 (87468522349011) false = box26864_13_gram14_left := by decide +kernel

private def box26864_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram14_run0 0 0 1 10 (87468522349011) true).map Grid.toRows)
private def box26864_13_gram14_right : Option (Grid 12) := box26864_13_gram14_rightRows.map Grid.ofRows
private theorem box26864_13_gram14_right_eq : splitChild? row26864Orientation.signs box26864_13_gram14_run0 0 0 1 10 (87468522349011) true = box26864_13_gram14_right := by decide +kernel

private def box26864_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram14_left.bind (run row26864Orientation.signs 14 0xa287218082303210218082305210321071a4504182a0a48054a1a081))).map Grid.toRows)
private def box26864_13_gram15_run0 : Option (Grid 12) := box26864_13_gram15_run0Rows.map Grid.ofRows
private theorem box26864_13_gram15_run0_eq : (box26864_13_gram14_left.bind (run row26864Orientation.signs 14 0xa287218082303210218082305210321071a4504182a0a48054a1a081)) = box26864_13_gram15_run0 := by decide +kernel

private theorem box26864_13_gram15_run : box26864_13_gram14_left.bind (run row26864Orientation.signs 14 0xa287218082303210218082305210321071a4504182a0a48054a1a081) = box26864_13_gram15_run0 :=
  box26864_13_gram15_run0_eq

private def box26864_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram15_run0 0 0 1 7 (8361130787434) false).map Grid.toRows)
private def box26864_13_gram15_left : Option (Grid 12) := box26864_13_gram15_leftRows.map Grid.ofRows
private theorem box26864_13_gram15_left_eq : splitChild? row26864Orientation.signs box26864_13_gram15_run0 0 0 1 7 (8361130787434) false = box26864_13_gram15_left := by decide +kernel

private def box26864_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram15_run0 0 0 1 7 (8361130787434) true).map Grid.toRows)
private def box26864_13_gram15_right : Option (Grid 12) := box26864_13_gram15_rightRows.map Grid.ofRows
private theorem box26864_13_gram15_right_eq : splitChild? row26864Orientation.signs box26864_13_gram15_run0 0 0 1 7 (8361130787434) true = box26864_13_gram15_right := by decide +kernel

private def box26864_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram15_left.bind (run row26864Orientation.signs 2 0x708187a1))).map Grid.toRows)
private def box26864_13_gram16_run0 : Option (Grid 12) := box26864_13_gram16_run0Rows.map Grid.ofRows
private theorem box26864_13_gram16_run0_eq : (box26864_13_gram15_left.bind (run row26864Orientation.signs 2 0x708187a1)) = box26864_13_gram16_run0 := by decide +kernel

private theorem box26864_13_gram16_run : box26864_13_gram15_left.bind (run row26864Orientation.signs 2 0x708187a1) = box26864_13_gram16_run0 :=
  box26864_13_gram16_run0_eq

private def box26864_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram16_run0 0 0 1 10 (57575407225669) false).map Grid.toRows)
private def box26864_13_gram16_left : Option (Grid 12) := box26864_13_gram16_leftRows.map Grid.ofRows
private theorem box26864_13_gram16_left_eq : splitChild? row26864Orientation.signs box26864_13_gram16_run0 0 0 1 10 (57575407225669) false = box26864_13_gram16_left := by decide +kernel

private def box26864_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram16_run0 0 0 1 10 (57575407225669) true).map Grid.toRows)
private def box26864_13_gram16_right : Option (Grid 12) := box26864_13_gram16_rightRows.map Grid.ofRows
private theorem box26864_13_gram16_right_eq : splitChild? row26864Orientation.signs box26864_13_gram16_run0 0 0 1 10 (57575407225669) true = box26864_13_gram16_right := by decide +kernel

private def box26864_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram16_left.bind (run row26864Orientation.signs 24 0x907292a0904191849840907292a09072a27192a021a0907292a1a27121a098a4a974917474817081a271a48087a1a081))).map Grid.toRows)
private def box26864_13_gram17_run0 : Option (Grid 12) := box26864_13_gram17_run0Rows.map Grid.ofRows
private theorem box26864_13_gram17_run0_eq : (box26864_13_gram16_left.bind (run row26864Orientation.signs 24 0x907292a0904191849840907292a09072a27192a021a0907292a1a27121a098a4a974917474817081a271a48087a1a081)) = box26864_13_gram17_run0 := by decide +kernel

private theorem box26864_13_gram17_run : box26864_13_gram16_left.bind (run row26864Orientation.signs 24 0x907292a0904191849840907292a09072a27192a021a0907292a1a27121a098a4a974917474817081a271a48087a1a081) = box26864_13_gram17_run0 :=
  box26864_13_gram17_run0_eq

private def box26864_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram17_run0 0 0 1 7 (-19459067057628) false).map Grid.toRows)
private def box26864_13_gram17_left : Option (Grid 12) := box26864_13_gram17_leftRows.map Grid.ofRows
private theorem box26864_13_gram17_left_eq : splitChild? row26864Orientation.signs box26864_13_gram17_run0 0 0 1 7 (-19459067057628) false = box26864_13_gram17_left := by decide +kernel

private def box26864_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_13_gram17_run0 0 0 1 7 (-19459067057628) true).map Grid.toRows)
private def box26864_13_gram17_right : Option (Grid 12) := box26864_13_gram17_rightRows.map Grid.ofRows
private theorem box26864_13_gram17_right_eq : splitChild? row26864Orientation.signs box26864_13_gram17_run0 0 0 1 7 (-19459067057628) true = box26864_13_gram17_right := by decide +kernel

private def box26864_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram17_left.bind (run row26864Orientation.signs 7 0x819771949184917487a174819840))).map Grid.toRows)
private def box26864_13_gram18_run0 : Option (Grid 12) := box26864_13_gram18_run0Rows.map Grid.ofRows
private theorem box26864_13_gram18_run0_eq : (box26864_13_gram17_left.bind (run row26864Orientation.signs 7 0x819771949184917487a174819840)) = box26864_13_gram18_run0 := by decide +kernel

private theorem box26864_13_gram18_run : box26864_13_gram17_left.bind (run row26864Orientation.signs 7 0x819771949184917487a174819840) = box26864_13_gram18_run0 :=
  box26864_13_gram18_run0_eq

def box26864_13_gram18 : Tree 12 := .close 7 0x819771949184917487a174819840
private theorem box26864_13_gram18_checked : box26864_13_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box26864_13_gram18_run (by decide +kernel)

private def box26864_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram17_right.bind (run row26864Orientation.signs 4 0xa42042977481a271))).map Grid.toRows)
private def box26864_13_gram19_run0 : Option (Grid 12) := box26864_13_gram19_run0Rows.map Grid.ofRows
private theorem box26864_13_gram19_run0_eq : (box26864_13_gram17_right.bind (run row26864Orientation.signs 4 0xa42042977481a271)) = box26864_13_gram19_run0 := by decide +kernel

private theorem box26864_13_gram19_run : box26864_13_gram17_right.bind (run row26864Orientation.signs 4 0xa42042977481a271) = box26864_13_gram19_run0 :=
  box26864_13_gram19_run0_eq

def box26864_13_gram19 : Tree 12 := .close 4 0xa42042977481a271
private theorem box26864_13_gram19_checked : box26864_13_gram19.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box26864_13_gram19_run (by decide +kernel)

def box26864_13_gram17 : Tree 12 := .split 24 0x907292a0904191849840907292a09072a27192a021a0907292a1a27121a098a4a974917474817081a271a48087a1a081 1 7 (-19459067057628) box26864_13_gram18 box26864_13_gram19
private theorem box26864_13_gram17_checked : box26864_13_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box26864_13_gram17_run box26864_13_gram17_left_eq box26864_13_gram17_right_eq box26864_13_gram18_checked box26864_13_gram19_checked

private def box26864_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram16_right.bind (run row26864Orientation.signs 32 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a98021809840914092a7a297b29652a4a9749072b2a1b9819281a271904182a042a07490a98091802180984070a290729281a271904182a0918021809840851070a2907285a154a192a1a27182a021a0a480b1a591a4a9749174854370a274a154a1ba81a481a081a271))).map Grid.toRows)
private def box26864_13_gram20_run0 : Option (Grid 12) := box26864_13_gram20_run0Rows.map Grid.ofRows
private theorem box26864_13_gram20_run0_eq : (box26864_13_gram16_right.bind (run row26864Orientation.signs 32 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a98021809840914092a7a297b29652a4a9749072b2a1b9819281a271904182a042a07490a98091802180984070a290729281a271904182a0918021809840851070a2907285a154a192a1a27182a021a0a480b1a591a4a9749174854370a274a154a1ba81a481a081a271)) = box26864_13_gram20_run0 := by decide +kernel

private def box26864_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram20_run0.bind (run row26864Orientation.signs 32 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a98021809840914092a7a297b29652a4a9749072b2a1b9819281a271904182a042a07490a98091802180))).map Grid.toRows)
private def box26864_13_gram20_run32 : Option (Grid 12) := box26864_13_gram20_run32Rows.map Grid.ofRows
private theorem box26864_13_gram20_run32_eq : (box26864_13_gram20_run0.bind (run row26864Orientation.signs 32 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a98021809840914092a7a297b29652a4a9749072b2a1b9819281a271904182a042a07490a98091802180)) = box26864_13_gram20_run32 := by decide +kernel

private def box26864_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram20_run32.bind (run row26864Orientation.signs 26 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297))).map Grid.toRows)
private def box26864_13_gram20_run64 : Option (Grid 12) := box26864_13_gram20_run64Rows.map Grid.ofRows
private theorem box26864_13_gram20_run64_eq : (box26864_13_gram20_run32.bind (run row26864Orientation.signs 26 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297)) = box26864_13_gram20_run64 := by decide +kernel

private theorem box26864_13_gram20_run : box26864_13_gram16_right.bind (run row26864Orientation.signs 90 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a98021809840914092a7a297b29652a4a9749072b2a1b9819281a271904182a042a07490a98091802180984070a290729281a271904182a0918021809840851070a2907285a154a192a1a27182a021a0a480b1a591a4a9749174854370a274a154a1ba81a481a081a271) = box26864_13_gram20_run64 :=
  run_from_eq row26864Orientation.signs 32 58 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a98021809840914092a7a297b29652a4a9749072b2a1b9819281a271904182a042a07490a98091802180984070a290729281a271904182a0918021809840851070a2907285a154a192a1a27182a021a0a480b1a591a4a9749174854370a274a154a1ba81a481a081a271 box26864_13_gram20_run0_eq (run_from_eq row26864Orientation.signs 32 26 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a98021809840914092a7a297b29652a4a9749072b2a1b9819281a271904182a042a07490a98091802180 box26864_13_gram20_run32_eq (box26864_13_gram20_run64_eq))

def box26864_13_gram20 : Tree 12 := .close 90 0x218686b582b561b586b285b265b261b28692b182654282b152a1b28192a082a042a021809840b12052b8b0a8b298619892a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a98021809840914092a7a297b29652a4a9749072b2a1b9819281a271904182a042a07490a98091802180984070a290729281a271904182a0918021809840851070a2907285a154a192a1a27182a021a0a480b1a591a4a9749174854370a274a154a1ba81a481a081a271
private theorem box26864_13_gram20_checked : box26864_13_gram20.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box26864_13_gram20_run (by decide +kernel)

def box26864_13_gram16 : Tree 12 := .split 2 0x708187a1 1 10 (57575407225669) box26864_13_gram17 box26864_13_gram20
private theorem box26864_13_gram16_checked : box26864_13_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box26864_13_gram16_run box26864_13_gram16_left_eq box26864_13_gram16_right_eq box26864_13_gram17_checked box26864_13_gram20_checked

private def box26864_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram15_right.bind (run row26864Orientation.signs 32 0x609464936392609263729072607276427381928190819841934164a042a0a69082903290a980a480928032802180984087409340914076206098a6974297829670a29072607292819081a271984182a08690a180918021809840a974917470a2a0729072607292a1748190817081a971a27182717380a1807180218082a798a491a4a974917470a2a07287a174a17081a971a27182718741))).map Grid.toRows)
private def box26864_13_gram21_run0 : Option (Grid 12) := box26864_13_gram21_run0Rows.map Grid.ofRows
private theorem box26864_13_gram21_run0_eq : (box26864_13_gram15_right.bind (run row26864Orientation.signs 32 0x609464936392609263729072607276427381928190819841934164a042a0a69082903290a980a480928032802180984087409340914076206098a6974297829670a29072607292819081a271984182a08690a180918021809840a974917470a2a0729072607292a1748190817081a971a27182717380a1807180218082a798a491a4a974917470a2a07287a174a17081a971a27182718741)) = box26864_13_gram21_run0 := by decide +kernel

private def box26864_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram21_run0.bind (run row26864Orientation.signs 32 0x609464936392609263729072607276427381928190819841934164a042a0a69082903290a980a480928032802180984087409340914076206098a6974297829670a29072607292819081a271984182a08690a18091802180))).map Grid.toRows)
private def box26864_13_gram21_run32 : Option (Grid 12) := box26864_13_gram21_run32Rows.map Grid.ofRows
private theorem box26864_13_gram21_run32_eq : (box26864_13_gram21_run0.bind (run row26864Orientation.signs 32 0x609464936392609263729072607276427381928190819841934164a042a0a69082903290a980a480928032802180984087409340914076206098a6974297829670a29072607292819081a271984182a08690a18091802180)) = box26864_13_gram21_run32 := by decide +kernel

private def box26864_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram21_run32.bind (run row26864Orientation.signs 12 0x609464936392609263729072607276427381928190819841))).map Grid.toRows)
private def box26864_13_gram21_run64 : Option (Grid 12) := box26864_13_gram21_run64Rows.map Grid.ofRows
private theorem box26864_13_gram21_run64_eq : (box26864_13_gram21_run32.bind (run row26864Orientation.signs 12 0x609464936392609263729072607276427381928190819841)) = box26864_13_gram21_run64 := by decide +kernel

private theorem box26864_13_gram21_run : box26864_13_gram15_right.bind (run row26864Orientation.signs 76 0x609464936392609263729072607276427381928190819841934164a042a0a69082903290a980a480928032802180984087409340914076206098a6974297829670a29072607292819081a271984182a08690a180918021809840a974917470a2a0729072607292a1748190817081a971a27182717380a1807180218082a798a491a4a974917470a2a07287a174a17081a971a27182718741) = box26864_13_gram21_run64 :=
  run_from_eq row26864Orientation.signs 32 44 0x609464936392609263729072607276427381928190819841934164a042a0a69082903290a980a480928032802180984087409340914076206098a6974297829670a29072607292819081a271984182a08690a180918021809840a974917470a2a0729072607292a1748190817081a971a27182717380a1807180218082a798a491a4a974917470a2a07287a174a17081a971a27182718741 box26864_13_gram21_run0_eq (run_from_eq row26864Orientation.signs 32 12 0x609464936392609263729072607276427381928190819841934164a042a0a69082903290a980a480928032802180984087409340914076206098a6974297829670a29072607292819081a271984182a08690a18091802180 box26864_13_gram21_run32_eq (box26864_13_gram21_run64_eq))

def box26864_13_gram21 : Tree 12 := .close 76 0x609464936392609263729072607276427381928190819841934164a042a0a69082903290a980a480928032802180984087409340914076206098a6974297829670a29072607292819081a271984182a08690a180918021809840a974917470a2a0729072607292a1748190817081a971a27182717380a1807180218082a798a491a4a974917470a2a07287a174a17081a971a27182718741
private theorem box26864_13_gram21_checked : box26864_13_gram21.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box26864_13_gram21_run (by decide +kernel)

def box26864_13_gram15 : Tree 12 := .split 14 0xa287218082303210218082305210321071a4504182a0a48054a1a081 1 7 (8361130787434) box26864_13_gram16 box26864_13_gram21
private theorem box26864_13_gram15_checked : box26864_13_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box26864_13_gram15_run box26864_13_gram15_left_eq box26864_13_gram15_right_eq box26864_13_gram16_checked box26864_13_gram21_checked

private def box26864_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram14_right.bind (run row26864Orientation.signs 32 0xb296b962b9819281218098408230b2103210b0849174907274a1b4819281b0819081708182719841b43182a021808740b1a591a471a49874a174917470a2a07287a174a182a1ba817081a451a041a180874082303210))).map Grid.toRows)
private def box26864_13_gram22_run0 : Option (Grid 12) := box26864_13_gram22_run0Rows.map Grid.ofRows
private theorem box26864_13_gram22_run0_eq : (box26864_13_gram14_right.bind (run row26864Orientation.signs 32 0xb296b962b9819281218098408230b2103210b0849174907274a1b4819281b0819081708182719841b43182a021808740b1a591a471a49874a174917470a2a07287a174a182a1ba817081a451a041a180874082303210)) = box26864_13_gram22_run0 := by decide +kernel

private def box26864_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_13_gram22_run0.bind (run row26864Orientation.signs 11 0xb296b962b9819281218098408230b2103210b0849174))).map Grid.toRows)
private def box26864_13_gram22_run32 : Option (Grid 12) := box26864_13_gram22_run32Rows.map Grid.ofRows
private theorem box26864_13_gram22_run32_eq : (box26864_13_gram22_run0.bind (run row26864Orientation.signs 11 0xb296b962b9819281218098408230b2103210b0849174)) = box26864_13_gram22_run32 := by decide +kernel

private theorem box26864_13_gram22_run : box26864_13_gram14_right.bind (run row26864Orientation.signs 43 0xb296b962b9819281218098408230b2103210b0849174907274a1b4819281b0819081708182719841b43182a021808740b1a591a471a49874a174917470a2a07287a174a182a1ba817081a451a041a180874082303210) = box26864_13_gram22_run32 :=
  run_from_eq row26864Orientation.signs 32 11 0xb296b962b9819281218098408230b2103210b0849174907274a1b4819281b0819081708182719841b43182a021808740b1a591a471a49874a174917470a2a07287a174a182a1ba817081a451a041a180874082303210 box26864_13_gram22_run0_eq (box26864_13_gram22_run32_eq)

def box26864_13_gram22 : Tree 12 := .close 43 0xb296b962b9819281218098408230b2103210b0849174907274a1b4819281b0819081708182719841b43182a021808740b1a591a471a49874a174917470a2a07287a174a182a1ba817081a451a041a180874082303210
private theorem box26864_13_gram22_checked : box26864_13_gram22.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_13_gram22_run (by decide +kernel)

def box26864_13_gram14 : Tree 12 := .split 5 0xa0727081874070818740 1 10 (87468522349011) box26864_13_gram15 box26864_13_gram22
private theorem box26864_13_gram14_checked : box26864_13_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_13_gram14_run box26864_13_gram14_left_eq box26864_13_gram14_right_eq box26864_13_gram15_checked box26864_13_gram22_checked

def box26864_13_gram0 : Tree 12 := .split 6 0x7184a0839043804380412130 1 7 (-47279264902689) box26864_13_gram1 box26864_13_gram14
private theorem box26864_13_gram0_checked : box26864_13_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_13_start = true :=
  Tree.checkToFrom_split_eq box26864_13_gram0_run box26864_13_gram0_left_eq box26864_13_gram0_right_eq box26864_13_gram1_checked box26864_13_gram14_checked

def box26864_13 : CoherenceTree 12 := .box box26864_13_gram0

theorem box26864_13_checked : box26864_13.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26864_13_gram0)
    box26864_13_start_eq box26864_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
