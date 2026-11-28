module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box26864_12_start : Option (Grid 12) := box26864_12_startRows.map Grid.ofRows
private theorem box26864_12_start_eq : (some (angleStart row26864Pattern row26864Cuts (208221114021707, 208590549928640))) = box26864_12_start := by decide +kernel

private def box26864_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_start.bind (run row26864Orientation.signs 8 0x2130321071a4a0839043804380412130))).map Grid.toRows)
private def box26864_12_gram0_run0 : Option (Grid 12) := box26864_12_gram0_run0Rows.map Grid.ofRows
private theorem box26864_12_gram0_run0_eq : (box26864_12_start.bind (run row26864Orientation.signs 8 0x2130321071a4a0839043804380412130)) = box26864_12_gram0_run0 := by decide +kernel

private theorem box26864_12_gram0_run : box26864_12_start.bind (run row26864Orientation.signs 8 0x2130321071a4a0839043804380412130) = box26864_12_gram0_run0 :=
  box26864_12_gram0_run0_eq

private def box26864_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram0_run0 0 0 1 7 (-46132632409310) false).map Grid.toRows)
private def box26864_12_gram0_left : Option (Grid 12) := box26864_12_gram0_leftRows.map Grid.ofRows
private theorem box26864_12_gram0_left_eq : splitChild? row26864Orientation.signs box26864_12_gram0_run0 0 0 1 7 (-46132632409310) false = box26864_12_gram0_left := by decide +kernel

private def box26864_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram0_run0 0 0 1 7 (-46132632409310) true).map Grid.toRows)
private def box26864_12_gram0_right : Option (Grid 12) := box26864_12_gram0_rightRows.map Grid.ofRows
private theorem box26864_12_gram0_right_eq : splitChild? row26864Orientation.signs box26864_12_gram0_run0 0 0 1 7 (-46132632409310) true = box26864_12_gram0_right := by decide +kernel

private def box26864_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram0_left.bind (run row26864Orientation.signs 3 0x738087407081))).map Grid.toRows)
private def box26864_12_gram1_run0 : Option (Grid 12) := box26864_12_gram1_run0Rows.map Grid.ofRows
private theorem box26864_12_gram1_run0_eq : (box26864_12_gram0_left.bind (run row26864Orientation.signs 3 0x738087407081)) = box26864_12_gram1_run0 := by decide +kernel

private theorem box26864_12_gram1_run : box26864_12_gram0_left.bind (run row26864Orientation.signs 3 0x738087407081) = box26864_12_gram1_run0 :=
  box26864_12_gram1_run0_eq

private def box26864_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram1_run0 0 0 1 10 (102976096674522) false).map Grid.toRows)
private def box26864_12_gram1_left : Option (Grid 12) := box26864_12_gram1_leftRows.map Grid.ofRows
private theorem box26864_12_gram1_left_eq : splitChild? row26864Orientation.signs box26864_12_gram1_run0 0 0 1 10 (102976096674522) false = box26864_12_gram1_left := by decide +kernel

private def box26864_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram1_run0 0 0 1 10 (102976096674522) true).map Grid.toRows)
private def box26864_12_gram1_right : Option (Grid 12) := box26864_12_gram1_rightRows.map Grid.ofRows
private theorem box26864_12_gram1_right_eq : splitChild? row26864Orientation.signs box26864_12_gram1_run0 0 0 1 10 (102976096674522) true = box26864_12_gram1_right := by decide +kernel

private theorem box26864_12_gram2_run : box26864_12_gram1_left.bind (run row26864Orientation.signs 0 0x0) = box26864_12_gram1_left :=
  run_from_zero row26864Orientation.signs 0 box26864_12_gram1_left

private def box26864_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram1_left 0 0 1 7 (-103822818268186) false).map Grid.toRows)
private def box26864_12_gram2_left : Option (Grid 12) := box26864_12_gram2_leftRows.map Grid.ofRows
private theorem box26864_12_gram2_left_eq : splitChild? row26864Orientation.signs box26864_12_gram1_left 0 0 1 7 (-103822818268186) false = box26864_12_gram2_left := by decide +kernel

private def box26864_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram1_left 0 0 1 7 (-103822818268186) true).map Grid.toRows)
private def box26864_12_gram2_right : Option (Grid 12) := box26864_12_gram2_rightRows.map Grid.ofRows
private theorem box26864_12_gram2_right_eq : splitChild? row26864Orientation.signs box26864_12_gram1_left 0 0 1 7 (-103822818268186) true = box26864_12_gram2_right := by decide +kernel

private def box26864_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram2_left.bind (run row26864Orientation.signs 22 0x74a9a97474a9a9747421423187214281328021808230321074a9218082303210218082307180827090727081))).map Grid.toRows)
private def box26864_12_gram3_run0 : Option (Grid 12) := box26864_12_gram3_run0Rows.map Grid.ofRows
private theorem box26864_12_gram3_run0_eq : (box26864_12_gram2_left.bind (run row26864Orientation.signs 22 0x74a9a97474a9a9747421423187214281328021808230321074a9218082303210218082307180827090727081)) = box26864_12_gram3_run0 := by decide +kernel

private theorem box26864_12_gram3_run : box26864_12_gram2_left.bind (run row26864Orientation.signs 22 0x74a9a97474a9a9747421423187214281328021808230321074a9218082303210218082307180827090727081) = box26864_12_gram3_run0 :=
  box26864_12_gram3_run0_eq

private def box26864_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram3_run0 0 0 1 10 (64782129079490) false).map Grid.toRows)
private def box26864_12_gram3_left : Option (Grid 12) := box26864_12_gram3_leftRows.map Grid.ofRows
private theorem box26864_12_gram3_left_eq : splitChild? row26864Orientation.signs box26864_12_gram3_run0 0 0 1 10 (64782129079490) false = box26864_12_gram3_left := by decide +kernel

private def box26864_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram3_run0 0 0 1 10 (64782129079490) true).map Grid.toRows)
private def box26864_12_gram3_right : Option (Grid 12) := box26864_12_gram3_rightRows.map Grid.ofRows
private theorem box26864_12_gram3_right_eq : splitChild? row26864Orientation.signs box26864_12_gram3_run0 0 0 1 10 (64782129079490) true = box26864_12_gram3_right := by decide +kernel

private def box26864_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram3_left.bind (run row26864Orientation.signs 19 0x32404297329793847381928187a074a098709840734074a990a798a4a97487a1a481a081a041))).map Grid.toRows)
private def box26864_12_gram4_run0 : Option (Grid 12) := box26864_12_gram4_run0Rows.map Grid.ofRows
private theorem box26864_12_gram4_run0_eq : (box26864_12_gram3_left.bind (run row26864Orientation.signs 19 0x32404297329793847381928187a074a098709840734074a990a798a4a97487a1a481a081a041)) = box26864_12_gram4_run0 := by decide +kernel

private theorem box26864_12_gram4_run : box26864_12_gram3_left.bind (run row26864Orientation.signs 19 0x32404297329793847381928187a074a098709840734074a990a798a4a97487a1a481a081a041) = box26864_12_gram4_run0 :=
  box26864_12_gram4_run0_eq

def box26864_12_gram4 : Tree 12 := .close 19 0x32404297329793847381928187a074a098709840734074a990a798a4a97487a1a481a081a041
private theorem box26864_12_gram4_checked : box26864_12_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_12_gram4_run (by decide +kernel)

private def box26864_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram3_right.bind (run row26864Orientation.signs 32 0x72949274927374827382823142319280328021809870734082408230321074a94297a974907492a374802180a97074a990a4a974a38187a074a082a0a480a34074a9a974a481a281a081a051))).map Grid.toRows)
private def box26864_12_gram5_run0 : Option (Grid 12) := box26864_12_gram5_run0Rows.map Grid.ofRows
private theorem box26864_12_gram5_run0_eq : (box26864_12_gram3_right.bind (run row26864Orientation.signs 32 0x72949274927374827382823142319280328021809870734082408230321074a94297a974907492a374802180a97074a990a4a974a38187a074a082a0a480a34074a9a974a481a281a081a051)) = box26864_12_gram5_run0 := by decide +kernel

private def box26864_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram5_run0.bind (run row26864Orientation.signs 6 0x729492749273748273828231))).map Grid.toRows)
private def box26864_12_gram5_run32 : Option (Grid 12) := box26864_12_gram5_run32Rows.map Grid.ofRows
private theorem box26864_12_gram5_run32_eq : (box26864_12_gram5_run0.bind (run row26864Orientation.signs 6 0x729492749273748273828231)) = box26864_12_gram5_run32 := by decide +kernel

private theorem box26864_12_gram5_run : box26864_12_gram3_right.bind (run row26864Orientation.signs 38 0x72949274927374827382823142319280328021809870734082408230321074a94297a974907492a374802180a97074a990a4a974a38187a074a082a0a480a34074a9a974a481a281a081a051) = box26864_12_gram5_run32 :=
  run_from_eq row26864Orientation.signs 32 6 0x72949274927374827382823142319280328021809870734082408230321074a94297a974907492a374802180a97074a990a4a974a38187a074a082a0a480a34074a9a974a481a281a081a051 box26864_12_gram5_run0_eq (box26864_12_gram5_run32_eq)

def box26864_12_gram5 : Tree 12 := .close 38 0x72949274927374827382823142319280328021809870734082408230321074a94297a974907492a374802180a97074a990a4a974a38187a074a082a0a480a34074a9a974a481a281a081a051
private theorem box26864_12_gram5_checked : box26864_12_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_12_gram5_run (by decide +kernel)

def box26864_12_gram3 : Tree 12 := .split 22 0x74a9a97474a9a9747421423187214281328021808230321074a9218082303210218082307180827090727081 1 10 (64782129079490) box26864_12_gram4 box26864_12_gram5
private theorem box26864_12_gram3_checked : box26864_12_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_12_gram3_run box26864_12_gram3_left_eq box26864_12_gram3_right_eq box26864_12_gram4_checked box26864_12_gram5_checked

private def box26864_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram2_right.bind (run row26864Orientation.signs 1 0x4210))).map Grid.toRows)
private def box26864_12_gram6_run0 : Option (Grid 12) := box26864_12_gram6_run0Rows.map Grid.ofRows
private theorem box26864_12_gram6_run0_eq : (box26864_12_gram2_right.bind (run row26864Orientation.signs 1 0x4210)) = box26864_12_gram6_run0 := by decide +kernel

private theorem box26864_12_gram6_run : box26864_12_gram2_right.bind (run row26864Orientation.signs 1 0x4210) = box26864_12_gram6_run0 :=
  box26864_12_gram6_run0_eq

private def box26864_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram6_run0 0 0 1 10 (64782129079490) false).map Grid.toRows)
private def box26864_12_gram6_left : Option (Grid 12) := box26864_12_gram6_leftRows.map Grid.ofRows
private theorem box26864_12_gram6_left_eq : splitChild? row26864Orientation.signs box26864_12_gram6_run0 0 0 1 10 (64782129079490) false = box26864_12_gram6_left := by decide +kernel

private def box26864_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram6_run0 0 0 1 10 (64782129079490) true).map Grid.toRows)
private def box26864_12_gram6_right : Option (Grid 12) := box26864_12_gram6_rightRows.map Grid.ofRows
private theorem box26864_12_gram6_right_eq : splitChild? row26864Orientation.signs box26864_12_gram6_run0 0 0 1 10 (64782129079490) true = box26864_12_gram6_right := by decide +kernel

private def box26864_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram6_left.bind (run row26864Orientation.signs 9 0x823074a99084a9747481a48087a1a081a041))).map Grid.toRows)
private def box26864_12_gram7_run0 : Option (Grid 12) := box26864_12_gram7_run0Rows.map Grid.ofRows
private theorem box26864_12_gram7_run0_eq : (box26864_12_gram6_left.bind (run row26864Orientation.signs 9 0x823074a99084a9747481a48087a1a081a041)) = box26864_12_gram7_run0 := by decide +kernel

private theorem box26864_12_gram7_run : box26864_12_gram6_left.bind (run row26864Orientation.signs 9 0x823074a99084a9747481a48087a1a081a041) = box26864_12_gram7_run0 :=
  box26864_12_gram7_run0_eq

private def box26864_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram7_run0 0 0 1 7 (-74977725338748) false).map Grid.toRows)
private def box26864_12_gram7_left : Option (Grid 12) := box26864_12_gram7_leftRows.map Grid.ofRows
private theorem box26864_12_gram7_left_eq : splitChild? row26864Orientation.signs box26864_12_gram7_run0 0 0 1 7 (-74977725338748) false = box26864_12_gram7_left := by decide +kernel

private def box26864_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram7_run0 0 0 1 7 (-74977725338748) true).map Grid.toRows)
private def box26864_12_gram7_right : Option (Grid 12) := box26864_12_gram7_rightRows.map Grid.ofRows
private theorem box26864_12_gram7_right_eq : splitChild? row26864Orientation.signs box26864_12_gram7_run0 0 0 1 7 (-74977725338748) true = box26864_12_gram7_right := by decide +kernel

private def box26864_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram7_left.bind (run row26864Orientation.signs 12 0x9084907292a121809870a270827090a4a974917474817081))).map Grid.toRows)
private def box26864_12_gram8_run0 : Option (Grid 12) := box26864_12_gram8_run0Rows.map Grid.ofRows
private theorem box26864_12_gram8_run0_eq : (box26864_12_gram7_left.bind (run row26864Orientation.signs 12 0x9084907292a121809870a270827090a4a974917474817081)) = box26864_12_gram8_run0 := by decide +kernel

private theorem box26864_12_gram8_run : box26864_12_gram7_left.bind (run row26864Orientation.signs 12 0x9084907292a121809870a270827090a4a974917474817081) = box26864_12_gram8_run0 :=
  box26864_12_gram8_run0_eq

def box26864_12_gram8 : Tree 12 := .close 12 0x9084907292a121809870a270827090a4a974917474817081
private theorem box26864_12_gram8_checked : box26864_12_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box26864_12_gram8_run (by decide +kernel)

private def box26864_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram7_right.bind (run row26864Orientation.signs 11 0x90849072987192313280218082709174748170818271))).map Grid.toRows)
private def box26864_12_gram9_run0 : Option (Grid 12) := box26864_12_gram9_run0Rows.map Grid.ofRows
private theorem box26864_12_gram9_run0_eq : (box26864_12_gram7_right.bind (run row26864Orientation.signs 11 0x90849072987192313280218082709174748170818271)) = box26864_12_gram9_run0 := by decide +kernel

private theorem box26864_12_gram9_run : box26864_12_gram7_right.bind (run row26864Orientation.signs 11 0x90849072987192313280218082709174748170818271) = box26864_12_gram9_run0 :=
  box26864_12_gram9_run0_eq

def box26864_12_gram9 : Tree 12 := .close 11 0x90849072987192313280218082709174748170818271
private theorem box26864_12_gram9_checked : box26864_12_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box26864_12_gram9_run (by decide +kernel)

def box26864_12_gram7 : Tree 12 := .split 9 0x823074a99084a9747481a48087a1a081a041 1 7 (-74977725338748) box26864_12_gram8 box26864_12_gram9
private theorem box26864_12_gram7_checked : box26864_12_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box26864_12_gram7_run box26864_12_gram7_left_eq box26864_12_gram7_right_eq box26864_12_gram8_checked box26864_12_gram9_checked

private def box26864_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram6_right.bind (run row26864Orientation.signs 18 0x4231218082303210218082303210328021808230321098a491a487a082a0a480a081a051))).map Grid.toRows)
private def box26864_12_gram10_run0 : Option (Grid 12) := box26864_12_gram10_run0Rows.map Grid.ofRows
private theorem box26864_12_gram10_run0_eq : (box26864_12_gram6_right.bind (run row26864Orientation.signs 18 0x4231218082303210218082303210328021808230321098a491a487a082a0a480a081a051)) = box26864_12_gram10_run0 := by decide +kernel

private theorem box26864_12_gram10_run : box26864_12_gram6_right.bind (run row26864Orientation.signs 18 0x4231218082303210218082303210328021808230321098a491a487a082a0a480a081a051) = box26864_12_gram10_run0 :=
  box26864_12_gram10_run0_eq

private def box26864_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram10_run0 0 0 1 7 (-74977725338748) false).map Grid.toRows)
private def box26864_12_gram10_left : Option (Grid 12) := box26864_12_gram10_leftRows.map Grid.ofRows
private theorem box26864_12_gram10_left_eq : splitChild? row26864Orientation.signs box26864_12_gram10_run0 0 0 1 7 (-74977725338748) false = box26864_12_gram10_left := by decide +kernel

private def box26864_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram10_run0 0 0 1 7 (-74977725338748) true).map Grid.toRows)
private def box26864_12_gram10_right : Option (Grid 12) := box26864_12_gram10_rightRows.map Grid.ofRows
private theorem box26864_12_gram10_right_eq : splitChild? row26864Orientation.signs box26864_12_gram10_run0 0 0 1 7 (-74977725338748) true = box26864_12_gram10_right := by decide +kernel

private def box26864_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram10_left.bind (run row26864Orientation.signs 22 0xa19771949174917292817490a98021809840824042979072928198409072928191747481708174a987a1a971))).map Grid.toRows)
private def box26864_12_gram11_run0 : Option (Grid 12) := box26864_12_gram11_run0Rows.map Grid.ofRows
private theorem box26864_12_gram11_run0_eq : (box26864_12_gram10_left.bind (run row26864Orientation.signs 22 0xa19771949174917292817490a98021809840824042979072928198409072928191747481708174a987a1a971)) = box26864_12_gram11_run0 := by decide +kernel

private theorem box26864_12_gram11_run : box26864_12_gram10_left.bind (run row26864Orientation.signs 22 0xa19771949174917292817490a98021809840824042979072928198409072928191747481708174a987a1a971) = box26864_12_gram11_run0 :=
  box26864_12_gram11_run0_eq

def box26864_12_gram11 : Tree 12 := .close 22 0xa19771949174917292817490a98021809840824042979072928198409072928191747481708174a987a1a971
private theorem box26864_12_gram11_checked : box26864_12_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box26864_12_gram11_run (by decide +kernel)

private def box26864_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram10_right.bind (run row26864Orientation.signs 13 0xa497a94090729281984091749072748192817081917487a174a1))).map Grid.toRows)
private def box26864_12_gram12_run0 : Option (Grid 12) := box26864_12_gram12_run0Rows.map Grid.ofRows
private theorem box26864_12_gram12_run0_eq : (box26864_12_gram10_right.bind (run row26864Orientation.signs 13 0xa497a94090729281984091749072748192817081917487a174a1)) = box26864_12_gram12_run0 := by decide +kernel

private theorem box26864_12_gram12_run : box26864_12_gram10_right.bind (run row26864Orientation.signs 13 0xa497a94090729281984091749072748192817081917487a174a1) = box26864_12_gram12_run0 :=
  box26864_12_gram12_run0_eq

def box26864_12_gram12 : Tree 12 := .close 13 0xa497a94090729281984091749072748192817081917487a174a1
private theorem box26864_12_gram12_checked : box26864_12_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box26864_12_gram12_run (by decide +kernel)

def box26864_12_gram10 : Tree 12 := .split 18 0x4231218082303210218082303210328021808230321098a491a487a082a0a480a081a051 1 7 (-74977725338748) box26864_12_gram11 box26864_12_gram12
private theorem box26864_12_gram10_checked : box26864_12_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_12_gram10_run box26864_12_gram10_left_eq box26864_12_gram10_right_eq box26864_12_gram11_checked box26864_12_gram12_checked

def box26864_12_gram6 : Tree 12 := .split 1 0x4210 1 10 (64782129079490) box26864_12_gram7 box26864_12_gram10
private theorem box26864_12_gram6_checked : box26864_12_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_12_gram6_run box26864_12_gram6_left_eq box26864_12_gram6_right_eq box26864_12_gram7_checked box26864_12_gram10_checked

def box26864_12_gram2 : Tree 12 := .split 0 0x0 1 7 (-103822818268186) box26864_12_gram3 box26864_12_gram6
private theorem box26864_12_gram2_checked : box26864_12_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_12_gram2_run box26864_12_gram2_left_eq box26864_12_gram2_right_eq box26864_12_gram3_checked box26864_12_gram6_checked

private def box26864_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram1_right.bind (run row26864Orientation.signs 11 0x10a550a4a154a05454a354a1a381a051a184a451a041))).map Grid.toRows)
private def box26864_12_gram13_run0 : Option (Grid 12) := box26864_12_gram13_run0Rows.map Grid.ofRows
private theorem box26864_12_gram13_run0_eq : (box26864_12_gram1_right.bind (run row26864Orientation.signs 11 0x10a550a4a154a05454a354a1a381a051a184a451a041)) = box26864_12_gram13_run0 := by decide +kernel

private theorem box26864_12_gram13_run : box26864_12_gram1_right.bind (run row26864Orientation.signs 11 0x10a550a4a154a05454a354a1a381a051a184a451a041) = box26864_12_gram13_run0 :=
  box26864_12_gram13_run0_eq

def box26864_12_gram13 : Tree 12 := .close 11 0x10a550a4a154a05454a354a1a381a051a184a451a041
private theorem box26864_12_gram13_checked : box26864_12_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_12_gram13_run (by decide +kernel)

def box26864_12_gram1 : Tree 12 := .split 3 0x738087407081 1 10 (102976096674522) box26864_12_gram2 box26864_12_gram13
private theorem box26864_12_gram1_checked : box26864_12_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_12_gram1_run box26864_12_gram1_left_eq box26864_12_gram1_right_eq box26864_12_gram2_checked box26864_12_gram13_checked

private def box26864_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram0_right.bind (run row26864Orientation.signs 5 0xa0727081874070818740))).map Grid.toRows)
private def box26864_12_gram14_run0 : Option (Grid 12) := box26864_12_gram14_run0Rows.map Grid.ofRows
private theorem box26864_12_gram14_run0_eq : (box26864_12_gram0_right.bind (run row26864Orientation.signs 5 0xa0727081874070818740)) = box26864_12_gram14_run0 := by decide +kernel

private theorem box26864_12_gram14_run : box26864_12_gram0_right.bind (run row26864Orientation.signs 5 0xa0727081874070818740) = box26864_12_gram14_run0 :=
  box26864_12_gram14_run0_eq

private def box26864_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram14_run0 0 0 1 10 (86331735883551) false).map Grid.toRows)
private def box26864_12_gram14_left : Option (Grid 12) := box26864_12_gram14_leftRows.map Grid.ofRows
private theorem box26864_12_gram14_left_eq : splitChild? row26864Orientation.signs box26864_12_gram14_run0 0 0 1 10 (86331735883551) false = box26864_12_gram14_left := by decide +kernel

private def box26864_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram14_run0 0 0 1 10 (86331735883551) true).map Grid.toRows)
private def box26864_12_gram14_right : Option (Grid 12) := box26864_12_gram14_rightRows.map Grid.ofRows
private theorem box26864_12_gram14_right_eq : splitChild? row26864Orientation.signs box26864_12_gram14_run0 0 0 1 10 (86331735883551) true = box26864_12_gram14_right := by decide +kernel

private def box26864_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram14_left.bind (run row26864Orientation.signs 11 0xa2872180823032102180823091a471a482a0a480a081))).map Grid.toRows)
private def box26864_12_gram15_run0 : Option (Grid 12) := box26864_12_gram15_run0Rows.map Grid.ofRows
private theorem box26864_12_gram15_run0_eq : (box26864_12_gram14_left.bind (run row26864Orientation.signs 11 0xa2872180823032102180823091a471a482a0a480a081)) = box26864_12_gram15_run0 := by decide +kernel

private theorem box26864_12_gram15_run : box26864_12_gram14_left.bind (run row26864Orientation.signs 11 0xa2872180823032102180823091a471a482a0a480a081) = box26864_12_gram15_run0 :=
  box26864_12_gram15_run0_eq

private def box26864_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram15_run0 0 0 1 7 (10802921539237) false).map Grid.toRows)
private def box26864_12_gram15_left : Option (Grid 12) := box26864_12_gram15_leftRows.map Grid.ofRows
private theorem box26864_12_gram15_left_eq : splitChild? row26864Orientation.signs box26864_12_gram15_run0 0 0 1 7 (10802921539237) false = box26864_12_gram15_left := by decide +kernel

private def box26864_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram15_run0 0 0 1 7 (10802921539237) true).map Grid.toRows)
private def box26864_12_gram15_right : Option (Grid 12) := box26864_12_gram15_rightRows.map Grid.ofRows
private theorem box26864_12_gram15_right_eq : splitChild? row26864Orientation.signs box26864_12_gram15_run0 0 0 1 7 (10802921539237) true = box26864_12_gram15_right := by decide +kernel

private def box26864_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram15_left.bind (run row26864Orientation.signs 3 0x6072708187a1))).map Grid.toRows)
private def box26864_12_gram16_run0 : Option (Grid 12) := box26864_12_gram16_run0Rows.map Grid.ofRows
private theorem box26864_12_gram16_run0_eq : (box26864_12_gram15_left.bind (run row26864Orientation.signs 3 0x6072708187a1)) = box26864_12_gram16_run0 := by decide +kernel

private theorem box26864_12_gram16_run : box26864_12_gram15_left.bind (run row26864Orientation.signs 3 0x6072708187a1) = box26864_12_gram16_run0 :=
  box26864_12_gram16_run0_eq

private def box26864_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram16_run0 0 0 1 10 (56459948684004) false).map Grid.toRows)
private def box26864_12_gram16_left : Option (Grid 12) := box26864_12_gram16_leftRows.map Grid.ofRows
private theorem box26864_12_gram16_left_eq : splitChild? row26864Orientation.signs box26864_12_gram16_run0 0 0 1 10 (56459948684004) false = box26864_12_gram16_left := by decide +kernel

private def box26864_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram16_run0 0 0 1 10 (56459948684004) true).map Grid.toRows)
private def box26864_12_gram16_right : Option (Grid 12) := box26864_12_gram16_rightRows.map Grid.ofRows
private theorem box26864_12_gram16_right_eq : splitChild? row26864Orientation.signs box26864_12_gram16_run0 0 0 1 10 (56459948684004) true = box26864_12_gram16_right := by decide +kernel

private def box26864_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram16_left.bind (run row26864Orientation.signs 19 0x907292a0908191809840907292a1a27121a098a4a974917474817081a27121a087a1a081a271))).map Grid.toRows)
private def box26864_12_gram17_run0 : Option (Grid 12) := box26864_12_gram17_run0Rows.map Grid.ofRows
private theorem box26864_12_gram17_run0_eq : (box26864_12_gram16_left.bind (run row26864Orientation.signs 19 0x907292a0908191809840907292a1a27121a098a4a974917474817081a27121a087a1a081a271)) = box26864_12_gram17_run0 := by decide +kernel

private theorem box26864_12_gram17_run : box26864_12_gram16_left.bind (run row26864Orientation.signs 19 0x907292a0908191809840907292a1a27121a098a4a974917474817081a27121a087a1a081a271) = box26864_12_gram17_run0 :=
  box26864_12_gram17_run0_eq

private def box26864_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram17_run0 0 0 1 7 (-17664855435037) false).map Grid.toRows)
private def box26864_12_gram17_left : Option (Grid 12) := box26864_12_gram17_leftRows.map Grid.ofRows
private theorem box26864_12_gram17_left_eq : splitChild? row26864Orientation.signs box26864_12_gram17_run0 0 0 1 7 (-17664855435037) false = box26864_12_gram17_left := by decide +kernel

private def box26864_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_12_gram17_run0 0 0 1 7 (-17664855435037) true).map Grid.toRows)
private def box26864_12_gram17_right : Option (Grid 12) := box26864_12_gram17_rightRows.map Grid.ofRows
private theorem box26864_12_gram17_right_eq : splitChild? row26864Orientation.signs box26864_12_gram17_run0 0 0 1 7 (-17664855435037) true = box26864_12_gram17_right := by decide +kernel

private def box26864_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram17_left.bind (run row26864Orientation.signs 5 0x8197917487a174819840))).map Grid.toRows)
private def box26864_12_gram18_run0 : Option (Grid 12) := box26864_12_gram18_run0Rows.map Grid.ofRows
private theorem box26864_12_gram18_run0_eq : (box26864_12_gram17_left.bind (run row26864Orientation.signs 5 0x8197917487a174819840)) = box26864_12_gram18_run0 := by decide +kernel

private theorem box26864_12_gram18_run : box26864_12_gram17_left.bind (run row26864Orientation.signs 5 0x8197917487a174819840) = box26864_12_gram18_run0 :=
  box26864_12_gram18_run0_eq

def box26864_12_gram18 : Tree 12 := .close 5 0x8197917487a174819840
private theorem box26864_12_gram18_checked : box26864_12_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box26864_12_gram18_run (by decide +kernel)

private def box26864_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram17_right.bind (run row26864Orientation.signs 4 0xa42042977481a271))).map Grid.toRows)
private def box26864_12_gram19_run0 : Option (Grid 12) := box26864_12_gram19_run0Rows.map Grid.ofRows
private theorem box26864_12_gram19_run0_eq : (box26864_12_gram17_right.bind (run row26864Orientation.signs 4 0xa42042977481a271)) = box26864_12_gram19_run0 := by decide +kernel

private theorem box26864_12_gram19_run : box26864_12_gram17_right.bind (run row26864Orientation.signs 4 0xa42042977481a271) = box26864_12_gram19_run0 :=
  box26864_12_gram19_run0_eq

def box26864_12_gram19 : Tree 12 := .close 4 0xa42042977481a271
private theorem box26864_12_gram19_checked : box26864_12_gram19.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box26864_12_gram19_run (by decide +kernel)

def box26864_12_gram17 : Tree 12 := .split 19 0x907292a0908191809840907292a1a27121a098a4a974917474817081a27121a087a1a081a271 1 7 (-17664855435037) box26864_12_gram18 box26864_12_gram19
private theorem box26864_12_gram17_checked : box26864_12_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box26864_12_gram17_run box26864_12_gram17_left_eq box26864_12_gram17_right_eq box26864_12_gram18_checked box26864_12_gram19_checked

private def box26864_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram16_right.bind (run row26864Orientation.signs 32 0x4096609464a260a29072904164a092a042a09140a62092a7a297a6949174904192a07490a9809840914090729281a2719041918021809840a97470a2907292a1a27182a021a0a48091a4a974917470a274a1a481a081a271))).map Grid.toRows)
private def box26864_12_gram20_run0 : Option (Grid 12) := box26864_12_gram20_run0Rows.map Grid.ofRows
private theorem box26864_12_gram20_run0_eq : (box26864_12_gram16_right.bind (run row26864Orientation.signs 32 0x4096609464a260a29072904164a092a042a09140a62092a7a297a6949174904192a07490a9809840914090729281a2719041918021809840a97470a2907292a1a27182a021a0a48091a4a974917470a274a1a481a081a271)) = box26864_12_gram20_run0 := by decide +kernel

private def box26864_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram20_run0.bind (run row26864Orientation.signs 12 0x4096609464a260a29072904164a092a042a09140a62092a7))).map Grid.toRows)
private def box26864_12_gram20_run32 : Option (Grid 12) := box26864_12_gram20_run32Rows.map Grid.ofRows
private theorem box26864_12_gram20_run32_eq : (box26864_12_gram20_run0.bind (run row26864Orientation.signs 12 0x4096609464a260a29072904164a092a042a09140a62092a7)) = box26864_12_gram20_run32 := by decide +kernel

private theorem box26864_12_gram20_run : box26864_12_gram16_right.bind (run row26864Orientation.signs 44 0x4096609464a260a29072904164a092a042a09140a62092a7a297a6949174904192a07490a9809840914090729281a2719041918021809840a97470a2907292a1a27182a021a0a48091a4a974917470a274a1a481a081a271) = box26864_12_gram20_run32 :=
  run_from_eq row26864Orientation.signs 32 12 0x4096609464a260a29072904164a092a042a09140a62092a7a297a6949174904192a07490a9809840914090729281a2719041918021809840a97470a2907292a1a27182a021a0a48091a4a974917470a274a1a481a081a271 box26864_12_gram20_run0_eq (box26864_12_gram20_run32_eq)

def box26864_12_gram20 : Tree 12 := .close 44 0x4096609464a260a29072904164a092a042a09140a62092a7a297a6949174904192a07490a9809840914090729281a2719041918021809840a97470a2907292a1a27182a021a0a48091a4a974917470a274a1a481a081a271
private theorem box26864_12_gram20_checked : box26864_12_gram20.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box26864_12_gram20_run (by decide +kernel)

def box26864_12_gram16 : Tree 12 := .split 3 0x6072708187a1 1 10 (56459948684004) box26864_12_gram17 box26864_12_gram20
private theorem box26864_12_gram16_checked : box26864_12_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box26864_12_gram16_run box26864_12_gram16_left_eq box26864_12_gram16_right_eq box26864_12_gram17_checked box26864_12_gram20_checked

private def box26864_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram15_right.bind (run row26864Orientation.signs 32 0x608464938692639260926372907260729862764292813281908198419341829092802180984091409820821021a74297829676929072748192819081a271984182a042a08690a1809180218098407140917470a2a0729072607292a1748190817081a971a2718271984187417380a18071802180874082a798a491a4a974917470a2a07287a174a17081a971a27182718741))).map Grid.toRows)
private def box26864_12_gram21_run0 : Option (Grid 12) := box26864_12_gram21_run0Rows.map Grid.ofRows
private theorem box26864_12_gram21_run0_eq : (box26864_12_gram15_right.bind (run row26864Orientation.signs 32 0x608464938692639260926372907260729862764292813281908198419341829092802180984091409820821021a74297829676929072748192819081a271984182a042a08690a1809180218098407140917470a2a0729072607292a1748190817081a971a2718271984187417380a18071802180874082a798a491a4a974917470a2a07287a174a17081a971a27182718741)) = box26864_12_gram21_run0 := by decide +kernel

private def box26864_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram21_run0.bind (run row26864Orientation.signs 32 0x608464938692639260926372907260729862764292813281908198419341829092802180984091409820821021a74297829676929072748192819081a271984182a042a08690a18091802180984071409174))).map Grid.toRows)
private def box26864_12_gram21_run32 : Option (Grid 12) := box26864_12_gram21_run32Rows.map Grid.ofRows
private theorem box26864_12_gram21_run32_eq : (box26864_12_gram21_run0.bind (run row26864Orientation.signs 32 0x608464938692639260926372907260729862764292813281908198419341829092802180984091409820821021a74297829676929072748192819081a271984182a042a08690a18091802180984071409174)) = box26864_12_gram21_run32 := by decide +kernel

private def box26864_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram21_run32.bind (run row26864Orientation.signs 9 0x608464938692639260926372907260729862))).map Grid.toRows)
private def box26864_12_gram21_run64 : Option (Grid 12) := box26864_12_gram21_run64Rows.map Grid.ofRows
private theorem box26864_12_gram21_run64_eq : (box26864_12_gram21_run32.bind (run row26864Orientation.signs 9 0x608464938692639260926372907260729862)) = box26864_12_gram21_run64 := by decide +kernel

private theorem box26864_12_gram21_run : box26864_12_gram15_right.bind (run row26864Orientation.signs 73 0x608464938692639260926372907260729862764292813281908198419341829092802180984091409820821021a74297829676929072748192819081a271984182a042a08690a1809180218098407140917470a2a0729072607292a1748190817081a971a2718271984187417380a18071802180874082a798a491a4a974917470a2a07287a174a17081a971a27182718741) = box26864_12_gram21_run64 :=
  run_from_eq row26864Orientation.signs 32 41 0x608464938692639260926372907260729862764292813281908198419341829092802180984091409820821021a74297829676929072748192819081a271984182a042a08690a1809180218098407140917470a2a0729072607292a1748190817081a971a2718271984187417380a18071802180874082a798a491a4a974917470a2a07287a174a17081a971a27182718741 box26864_12_gram21_run0_eq (run_from_eq row26864Orientation.signs 32 9 0x608464938692639260926372907260729862764292813281908198419341829092802180984091409820821021a74297829676929072748192819081a271984182a042a08690a18091802180984071409174 box26864_12_gram21_run32_eq (box26864_12_gram21_run64_eq))

def box26864_12_gram21 : Tree 12 := .close 73 0x608464938692639260926372907260729862764292813281908198419341829092802180984091409820821021a74297829676929072748192819081a271984182a042a08690a1809180218098407140917470a2a0729072607292a1748190817081a971a2718271984187417380a18071802180874082a798a491a4a974917470a2a07287a174a17081a971a27182718741
private theorem box26864_12_gram21_checked : box26864_12_gram21.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box26864_12_gram21_run (by decide +kernel)

def box26864_12_gram15 : Tree 12 := .split 11 0xa2872180823032102180823091a471a482a0a480a081 1 7 (10802921539237) box26864_12_gram16 box26864_12_gram21
private theorem box26864_12_gram15_checked : box26864_12_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box26864_12_gram15_run box26864_12_gram15_left_eq box26864_12_gram15_right_eq box26864_12_gram16_checked box26864_12_gram21_checked

private def box26864_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram14_right.bind (run row26864Orientation.signs 32 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b2819281708198718271b43182a02180874082303210b0a882a7b1a591a471a4a174917470a287a174a1ba81a081a451a180))).map Grid.toRows)
private def box26864_12_gram22_run0 : Option (Grid 12) := box26864_12_gram22_run0Rows.map Grid.ofRows
private theorem box26864_12_gram22_run0_eq : (box26864_12_gram14_right.bind (run row26864Orientation.signs 32 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b2819281708198718271b43182a02180874082303210b0a882a7b1a591a471a4a174917470a287a174a1ba81a081a451a180)) = box26864_12_gram22_run0 := by decide +kernel

private def box26864_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_12_gram22_run0.bind (run row26864Orientation.signs 9 0xb296b962b98192819180218098408230b210))).map Grid.toRows)
private def box26864_12_gram22_run32 : Option (Grid 12) := box26864_12_gram22_run32Rows.map Grid.ofRows
private theorem box26864_12_gram22_run32_eq : (box26864_12_gram22_run0.bind (run row26864Orientation.signs 9 0xb296b962b98192819180218098408230b210)) = box26864_12_gram22_run32 := by decide +kernel

private theorem box26864_12_gram22_run : box26864_12_gram14_right.bind (run row26864Orientation.signs 41 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b2819281708198718271b43182a02180874082303210b0a882a7b1a591a471a4a174917470a287a174a1ba81a081a451a180) = box26864_12_gram22_run32 :=
  run_from_eq row26864Orientation.signs 32 9 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b2819281708198718271b43182a02180874082303210b0a882a7b1a591a471a4a174917470a287a174a1ba81a081a451a180 box26864_12_gram22_run0_eq (box26864_12_gram22_run32_eq)

def box26864_12_gram22 : Tree 12 := .close 41 0xb296b962b98192819180218098408230b2103210b0849174907282b174a1b481b2819281708198718271b43182a02180874082303210b0a882a7b1a591a471a4a174917470a287a174a1ba81a081a451a180
private theorem box26864_12_gram22_checked : box26864_12_gram22.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_12_gram22_run (by decide +kernel)

def box26864_12_gram14 : Tree 12 := .split 5 0xa0727081874070818740 1 10 (86331735883551) box26864_12_gram15 box26864_12_gram22
private theorem box26864_12_gram14_checked : box26864_12_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_12_gram14_run box26864_12_gram14_left_eq box26864_12_gram14_right_eq box26864_12_gram15_checked box26864_12_gram22_checked

def box26864_12_gram0 : Tree 12 := .split 8 0x2130321071a4a0839043804380412130 1 7 (-46132632409310) box26864_12_gram1 box26864_12_gram14
private theorem box26864_12_gram0_checked : box26864_12_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_12_start = true :=
  Tree.checkToFrom_split_eq box26864_12_gram0_run box26864_12_gram0_left_eq box26864_12_gram0_right_eq box26864_12_gram1_checked box26864_12_gram14_checked

def box26864_12 : CoherenceTree 12 := .box box26864_12_gram0

theorem box26864_12_checked : box26864_12.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26864_12_gram0)
    box26864_12_start_eq box26864_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
