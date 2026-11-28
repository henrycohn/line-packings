module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1020_right.bind (run row17503Orientation.signs 7 0x619464a9a94191a891a4718387a1))).map Grid.toRows)
private def box17503_15_gram1052_run0 : Option (Grid 11) := box17503_15_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1052_run0_eq : (box17503_15_gram1020_right.bind (run row17503Orientation.signs 7 0x619464a9a94191a891a4718387a1)) = box17503_15_gram1052_run0 := by decide +kernel

private theorem box17503_15_gram1052_run : box17503_15_gram1020_right.bind (run row17503Orientation.signs 7 0x619464a9a94191a891a4718387a1) = box17503_15_gram1052_run0 :=
  box17503_15_gram1052_run0_eq

private def box17503_15_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1052_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram1052_left : Option (Grid 11) := box17503_15_gram1052_leftRows.map Grid.ofRows
private theorem box17503_15_gram1052_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1052_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram1052_left := by decide +kernel

private def box17503_15_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1052_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram1052_right : Option (Grid 11) := box17503_15_gram1052_rightRows.map Grid.ofRows
private theorem box17503_15_gram1052_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1052_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram1052_right := by decide +kernel

private def box17503_15_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1052_left.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_15_gram1053_run0 : Option (Grid 11) := box17503_15_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1053_run0_eq : (box17503_15_gram1052_left.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_15_gram1053_run0 := by decide +kernel

private theorem box17503_15_gram1053_run : box17503_15_gram1052_left.bind (run row17503Orientation.signs 1 0x41a8) = box17503_15_gram1053_run0 :=
  box17503_15_gram1053_run0_eq

def box17503_15_gram1053 : Tree 11 := .close 1 0x41a8
private theorem box17503_15_gram1053_checked : box17503_15_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1052_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1053_run (by decide +kernel)

private def box17503_15_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1052_right.bind (run row17503Orientation.signs 2 0x903182a5))).map Grid.toRows)
private def box17503_15_gram1054_run0 : Option (Grid 11) := box17503_15_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1054_run0_eq : (box17503_15_gram1052_right.bind (run row17503Orientation.signs 2 0x903182a5)) = box17503_15_gram1054_run0 := by decide +kernel

private theorem box17503_15_gram1054_run : box17503_15_gram1052_right.bind (run row17503Orientation.signs 2 0x903182a5) = box17503_15_gram1054_run0 :=
  box17503_15_gram1054_run0_eq

private def box17503_15_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1054_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1054_left : Option (Grid 11) := box17503_15_gram1054_leftRows.map Grid.ofRows
private theorem box17503_15_gram1054_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1054_run0 0 0 1 8 (129488755795221) false = box17503_15_gram1054_left := by decide +kernel

private def box17503_15_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1054_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1054_right : Option (Grid 11) := box17503_15_gram1054_rightRows.map Grid.ofRows
private theorem box17503_15_gram1054_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1054_run0 0 0 1 8 (129488755795221) true = box17503_15_gram1054_right := by decide +kernel

private def box17503_15_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1054_left.bind (run row17503Orientation.signs 5 0x8490a098a08190818031))).map Grid.toRows)
private def box17503_15_gram1055_run0 : Option (Grid 11) := box17503_15_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1055_run0_eq : (box17503_15_gram1054_left.bind (run row17503Orientation.signs 5 0x8490a098a08190818031)) = box17503_15_gram1055_run0 := by decide +kernel

private theorem box17503_15_gram1055_run : box17503_15_gram1054_left.bind (run row17503Orientation.signs 5 0x8490a098a08190818031) = box17503_15_gram1055_run0 :=
  box17503_15_gram1055_run0_eq

private def box17503_15_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1055_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1055_left : Option (Grid 11) := box17503_15_gram1055_leftRows.map Grid.ofRows
private theorem box17503_15_gram1055_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1055_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1055_left := by decide +kernel

private def box17503_15_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1055_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1055_right : Option (Grid 11) := box17503_15_gram1055_rightRows.map Grid.ofRows
private theorem box17503_15_gram1055_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1055_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1055_right := by decide +kernel

private def box17503_15_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1055_left.bind (run row17503Orientation.signs 6 0x619464a961a984a1a371a941))).map Grid.toRows)
private def box17503_15_gram1056_run0 : Option (Grid 11) := box17503_15_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1056_run0_eq : (box17503_15_gram1055_left.bind (run row17503Orientation.signs 6 0x619464a961a984a1a371a941)) = box17503_15_gram1056_run0 := by decide +kernel

private theorem box17503_15_gram1056_run : box17503_15_gram1055_left.bind (run row17503Orientation.signs 6 0x619464a961a984a1a371a941) = box17503_15_gram1056_run0 :=
  box17503_15_gram1056_run0_eq

private def box17503_15_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1056_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram1056_left : Option (Grid 11) := box17503_15_gram1056_leftRows.map Grid.ofRows
private theorem box17503_15_gram1056_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1056_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram1056_left := by decide +kernel

private def box17503_15_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1056_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram1056_right : Option (Grid 11) := box17503_15_gram1056_rightRows.map Grid.ofRows
private theorem box17503_15_gram1056_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1056_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram1056_right := by decide +kernel

private def box17503_15_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1056_left.bind (run row17503Orientation.signs 8 0x9410409660949062605240a160818671657192a061a975a891a851a890a850a8a098718387a1a081a980))).map Grid.toRows)
private def box17503_15_gram1057_run0 : Option (Grid 11) := box17503_15_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1057_run0_eq : (box17503_15_gram1056_left.bind (run row17503Orientation.signs 8 0x9410409660949062605240a160818671657192a061a975a891a851a890a850a8a098718387a1a081a980)) = box17503_15_gram1057_run0 := by decide +kernel

private def box17503_15_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1057_run0.bind (run row17503Orientation.signs 8 0x9410409660949062605240a160818671657192a061a975a891a8))).map Grid.toRows)
private def box17503_15_gram1057_run8 : Option (Grid 11) := box17503_15_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1057_run8_eq : (box17503_15_gram1057_run0.bind (run row17503Orientation.signs 8 0x9410409660949062605240a160818671657192a061a975a891a8)) = box17503_15_gram1057_run8 := by decide +kernel

private def box17503_15_gram1057_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1057_run8.bind (run row17503Orientation.signs 5 0x94104096609490626052))).map Grid.toRows)
private def box17503_15_gram1057_run16 : Option (Grid 11) := box17503_15_gram1057_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1057_run16_eq : (box17503_15_gram1057_run8.bind (run row17503Orientation.signs 5 0x94104096609490626052)) = box17503_15_gram1057_run16 := by decide +kernel

private theorem box17503_15_gram1057_run : box17503_15_gram1056_left.bind (run row17503Orientation.signs 21 0x9410409660949062605240a160818671657192a061a975a891a851a890a850a8a098718387a1a081a980) = box17503_15_gram1057_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9410409660949062605240a160818671657192a061a975a891a851a890a850a8a098718387a1a081a980 box17503_15_gram1057_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9410409660949062605240a160818671657192a061a975a891a8 box17503_15_gram1057_run8_eq (box17503_15_gram1057_run16_eq))

def box17503_15_gram1057 : Tree 11 := .close 21 0x9410409660949062605240a160818671657192a061a975a891a851a890a850a8a098718387a1a081a980
private theorem box17503_15_gram1057_checked : box17503_15_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1056_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1057_run (by decide +kernel)

private def box17503_15_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1056_right.bind (run row17503Orientation.signs 4 0x53a8605295a850a8))).map Grid.toRows)
private def box17503_15_gram1058_run0 : Option (Grid 11) := box17503_15_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1058_run0_eq : (box17503_15_gram1056_right.bind (run row17503Orientation.signs 4 0x53a8605295a850a8)) = box17503_15_gram1058_run0 := by decide +kernel

private theorem box17503_15_gram1058_run : box17503_15_gram1056_right.bind (run row17503Orientation.signs 4 0x53a8605295a850a8) = box17503_15_gram1058_run0 :=
  box17503_15_gram1058_run0_eq

private def box17503_15_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1058_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1058_left : Option (Grid 11) := box17503_15_gram1058_leftRows.map Grid.ofRows
private theorem box17503_15_gram1058_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1058_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1058_left := by decide +kernel

private def box17503_15_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1058_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1058_right : Option (Grid 11) := box17503_15_gram1058_rightRows.map Grid.ofRows
private theorem box17503_15_gram1058_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1058_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1058_right := by decide +kernel

private def box17503_15_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1058_left.bind (run row17503Orientation.signs 8 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a084906480218051a850a85198a09895a384a1a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_15_gram1059_run0 : Option (Grid 11) := box17503_15_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1059_run0_eq : (box17503_15_gram1058_left.bind (run row17503Orientation.signs 8 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a084906480218051a850a85198a09895a384a1a3819381a0819081408186718031)) = box17503_15_gram1059_run0 := by decide +kernel

private def box17503_15_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1059_run0.bind (run row17503Orientation.signs 8 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a084906480218051a850a85198a09895a3))).map Grid.toRows)
private def box17503_15_gram1059_run8 : Option (Grid 11) := box17503_15_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1059_run8_eq : (box17503_15_gram1059_run0.bind (run row17503Orientation.signs 8 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a084906480218051a850a85198a09895a3)) = box17503_15_gram1059_run8 := by decide +kernel

private def box17503_15_gram1059_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1059_run8.bind (run row17503Orientation.signs 8 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a0))).map Grid.toRows)
private def box17503_15_gram1059_run16 : Option (Grid 11) := box17503_15_gram1059_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1059_run16_eq : (box17503_15_gram1059_run8.bind (run row17503Orientation.signs 8 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a0)) = box17503_15_gram1059_run16 := by decide +kernel

private def box17503_15_gram1059_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1059_run16.bind (run row17503Orientation.signs 8 0x862161802180824084206120429682a561946094))).map Grid.toRows)
private def box17503_15_gram1059_run24 : Option (Grid 11) := box17503_15_gram1059_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1059_run24_eq : (box17503_15_gram1059_run16.bind (run row17503Orientation.signs 8 0x862161802180824084206120429682a561946094)) = box17503_15_gram1059_run24 := by decide +kernel

private def box17503_15_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1059_run24.bind (run row17503Orientation.signs 2 0x86216180))).map Grid.toRows)
private def box17503_15_gram1059_run32 : Option (Grid 11) := box17503_15_gram1059_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1059_run32_eq : (box17503_15_gram1059_run24.bind (run row17503Orientation.signs 2 0x86216180)) = box17503_15_gram1059_run32 := by decide +kernel

private theorem box17503_15_gram1059_run : box17503_15_gram1058_left.bind (run row17503Orientation.signs 34 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a084906480218051a850a85198a09895a384a1a3819381a0819081408186718031) = box17503_15_gram1059_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a084906480218051a850a85198a09895a384a1a3819381a0819081408186718031 box17503_15_gram1059_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a084906480218051a850a85198a09895a3 box17503_15_gram1059_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a0 box17503_15_gram1059_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x862161802180824084206120429682a561946094 box17503_15_gram1059_run24_eq (box17503_15_gram1059_run32_eq))))

def box17503_15_gram1059 : Tree 11 := .close 34 0x862161802180824084206120429682a56194609460849052605292a142a14081a25142a084906480218051a850a85198a09895a384a1a3819381a0819081408186718031
private theorem box17503_15_gram1059_checked : box17503_15_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1058_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1059_run (by decide +kernel)

private def box17503_15_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1058_right.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a85198a098608495a3718387a184a1a9819781a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_15_gram1060_run0 : Option (Grid 11) := box17503_15_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1060_run0_eq : (box17503_15_gram1058_right.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a85198a098608495a3718387a184a1a9819781a3819381a0819081408186718031)) = box17503_15_gram1060_run0 := by decide +kernel

private def box17503_15_gram1060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1060_run0.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a85198a098608495a3718387a184a1a981))).map Grid.toRows)
private def box17503_15_gram1060_run8 : Option (Grid 11) := box17503_15_gram1060_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1060_run8_eq : (box17503_15_gram1060_run0.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a85198a098608495a3718387a184a1a981)) = box17503_15_gram1060_run8 := by decide +kernel

private def box17503_15_gram1060_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1060_run8.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1060_run16 : Option (Grid 11) := box17503_15_gram1060_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1060_run16_eq : (box17503_15_gram1060_run8.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a8)) = box17503_15_gram1060_run16 := by decide +kernel

private def box17503_15_gram1060_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1060_run16.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a084906480))).map Grid.toRows)
private def box17503_15_gram1060_run24 : Option (Grid 11) := box17503_15_gram1060_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1060_run24_eq : (box17503_15_gram1060_run16.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a084906480)) = box17503_15_gram1060_run24 := by decide +kernel

private def box17503_15_gram1060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1060_run24.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571))).map Grid.toRows)
private def box17503_15_gram1060_run32 : Option (Grid 11) := box17503_15_gram1060_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1060_run32_eq : (box17503_15_gram1060_run24.bind (run row17503Orientation.signs 8 0x6094409364829062605242a1938143816081408186716571)) = box17503_15_gram1060_run32 := by decide +kernel

private def box17503_15_gram1060_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1060_run32.bind (run row17503Orientation.signs 4 0x6094409364829062))).map Grid.toRows)
private def box17503_15_gram1060_run40 : Option (Grid 11) := box17503_15_gram1060_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1060_run40_eq : (box17503_15_gram1060_run32.bind (run row17503Orientation.signs 4 0x6094409364829062)) = box17503_15_gram1060_run40 := by decide +kernel

private theorem box17503_15_gram1060_run : box17503_15_gram1058_right.bind (run row17503Orientation.signs 44 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a85198a098608495a3718387a184a1a9819781a3819381a0819081408186718031) = box17503_15_gram1060_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a85198a098608495a3718387a184a1a9819781a3819381a0819081408186718031 box17503_15_gram1060_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a85198a098608495a3718387a184a1a981 box17503_15_gram1060_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a8 box17503_15_gram1060_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a084906480 box17503_15_gram1060_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x6094409364829062605242a1938143816081408186716571 box17503_15_gram1060_run32_eq (box17503_15_gram1060_run40_eq)))))

def box17503_15_gram1060 : Tree 11 := .close 44 0x6094409364829062605242a1938143816081408186716571a271927182717261a25142a08490648021802150652061a975a891a851a850a85198a098608495a3718387a184a1a9819781a3819381a0819081408186718031
private theorem box17503_15_gram1060_checked : box17503_15_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1058_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1060_run (by decide +kernel)

def box17503_15_gram1058 : Tree 11 := .split 4 0x53a8605295a850a8 1 8 (117554285930045) box17503_15_gram1059 box17503_15_gram1060
private theorem box17503_15_gram1058_checked : box17503_15_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1056_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1058_run box17503_15_gram1058_left_eq box17503_15_gram1058_right_eq box17503_15_gram1059_checked box17503_15_gram1060_checked

def box17503_15_gram1056 : Tree 11 := .split 6 0x619464a961a984a1a371a941 8 10 (-164259653656738) box17503_15_gram1057 box17503_15_gram1058
private theorem box17503_15_gram1056_checked : box17503_15_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1055_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1056_run box17503_15_gram1056_left_eq box17503_15_gram1056_right_eq box17503_15_gram1057_checked box17503_15_gram1058_checked

private def box17503_15_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1055_right.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081a371a94121a064a975a853a891a891a451a4718387a184a140a1a081a371a941))).map Grid.toRows)
private def box17503_15_gram1061_run0 : Option (Grid 11) := box17503_15_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1061_run0_eq : (box17503_15_gram1055_right.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081a371a94121a064a975a853a891a891a451a4718387a184a140a1a081a371a941)) = box17503_15_gram1061_run0 := by decide +kernel

private def box17503_15_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1061_run0.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081a371a94121a064a975a853a891a891a4))).map Grid.toRows)
private def box17503_15_gram1061_run8 : Option (Grid 11) := box17503_15_gram1061_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1061_run8_eq : (box17503_15_gram1061_run0.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081a371a94121a064a975a853a891a891a4)) = box17503_15_gram1061_run8 := by decide +kernel

private def box17503_15_gram1061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1061_run8.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081))).map Grid.toRows)
private def box17503_15_gram1061_run16 : Option (Grid 11) := box17503_15_gram1061_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1061_run16_eq : (box17503_15_gram1061_run8.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081)) = box17503_15_gram1061_run16 := by decide +kernel

private def box17503_15_gram1061_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1061_run16.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194))).map Grid.toRows)
private def box17503_15_gram1061_run24 : Option (Grid 11) := box17503_15_gram1061_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1061_run24_eq : (box17503_15_gram1061_run16.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194)) = box17503_15_gram1061_run24 := by decide +kernel

private def box17503_15_gram1061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1061_run24.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a27192718271))).map Grid.toRows)
private def box17503_15_gram1061_run32 : Option (Grid 11) := box17503_15_gram1061_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1061_run32_eq : (box17503_15_gram1061_run24.bind (run row17503Orientation.signs 8 0x208682a5a2856094409360829062605240a1608186716571a27192718271)) = box17503_15_gram1061_run32 := by decide +kernel

private def box17503_15_gram1061_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1061_run32.bind (run row17503Orientation.signs 7 0x208682a5a2856094409360829062))).map Grid.toRows)
private def box17503_15_gram1061_run40 : Option (Grid 11) := box17503_15_gram1061_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1061_run40_eq : (box17503_15_gram1061_run32.bind (run row17503Orientation.signs 7 0x208682a5a2856094409360829062)) = box17503_15_gram1061_run40 := by decide +kernel

private theorem box17503_15_gram1061_run : box17503_15_gram1055_right.bind (run row17503Orientation.signs 47 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081a371a94121a064a975a853a891a891a451a4718387a184a140a1a081a371a941) = box17503_15_gram1061_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081a371a94121a064a975a853a891a891a451a4718387a184a140a1a081a371a941 box17503_15_gram1061_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081a371a94121a064a975a853a891a891a4 box17503_15_gram1061_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081 box17503_15_gram1061_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194 box17503_15_gram1061_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x208682a5a2856094409360829062605240a1608186716571a27192718271 box17503_15_gram1061_run32_eq (box17503_15_gram1061_run40_eq)))))

def box17503_15_gram1061 : Tree 11 := .close 47 0x208682a5a2856094409360829062605240a1608186716571a271927182717261218064a981a961a95198a0986194508495a354a397a154a1439193819081a371a94121a064a975a853a891a891a451a4718387a184a140a1a081a371a941
private theorem box17503_15_gram1061_checked : box17503_15_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1055_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1061_run (by decide +kernel)

def box17503_15_gram1055 : Tree 11 := .split 5 0x8490a098a08190818031 1 10 (139702372770378) box17503_15_gram1056 box17503_15_gram1061
private theorem box17503_15_gram1055_checked : box17503_15_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1054_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1055_run box17503_15_gram1055_left_eq box17503_15_gram1055_right_eq box17503_15_gram1056_checked box17503_15_gram1061_checked

private def box17503_15_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1054_right.bind (run row17503Orientation.signs 8 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a08190814081a6718671a941803164a981a961a953a891a8a398718387a1a981a3819381))).map Grid.toRows)
private def box17503_15_gram1062_run0 : Option (Grid 11) := box17503_15_gram1062_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1062_run0_eq : (box17503_15_gram1054_right.bind (run row17503Orientation.signs 8 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a08190814081a6718671a941803164a981a961a953a891a8a398718387a1a981a3819381)) = box17503_15_gram1062_run0 := by decide +kernel

private def box17503_15_gram1062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1062_run0.bind (run row17503Orientation.signs 8 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a08190814081a6718671a941803164a981a961a9))).map Grid.toRows)
private def box17503_15_gram1062_run8 : Option (Grid 11) := box17503_15_gram1062_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1062_run8_eq : (box17503_15_gram1062_run0.bind (run row17503Orientation.signs 8 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a08190814081a6718671a941803164a981a961a9)) = box17503_15_gram1062_run8 := by decide +kernel

private def box17503_15_gram1062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1062_run8.bind (run row17503Orientation.signs 8 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a0819081))).map Grid.toRows)
private def box17503_15_gram1062_run16 : Option (Grid 11) := box17503_15_gram1062_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1062_run16_eq : (box17503_15_gram1062_run8.bind (run row17503Orientation.signs 8 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a0819081)) = box17503_15_gram1062_run16 := by decide +kernel

private def box17503_15_gram1062_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1062_run16.bind (run row17503Orientation.signs 8 0x652121a0a250a21061a95198a098a1946194958465845084))).map Grid.toRows)
private def box17503_15_gram1062_run24 : Option (Grid 11) := box17503_15_gram1062_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1062_run24_eq : (box17503_15_gram1062_run16.bind (run row17503Orientation.signs 8 0x652121a0a250a21061a95198a098a1946194958465845084)) = box17503_15_gram1062_run24 := by decide +kernel

private def box17503_15_gram1062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1062_run24.bind (run row17503Orientation.signs 4 0x652121a0a250a210))).map Grid.toRows)
private def box17503_15_gram1062_run32 : Option (Grid 11) := box17503_15_gram1062_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1062_run32_eq : (box17503_15_gram1062_run24.bind (run row17503Orientation.signs 4 0x652121a0a250a210)) = box17503_15_gram1062_run32 := by decide +kernel

private theorem box17503_15_gram1062_run : box17503_15_gram1054_right.bind (run row17503Orientation.signs 36 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a08190814081a6718671a941803164a981a961a953a891a8a398718387a1a981a3819381) = box17503_15_gram1062_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a08190814081a6718671a941803164a981a961a953a891a8a398718387a1a981a3819381 box17503_15_gram1062_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a08190814081a6718671a941803164a981a961a9 box17503_15_gram1062_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a0819081 box17503_15_gram1062_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x652121a0a250a21061a95198a098a1946194958465845084 box17503_15_gram1062_run24_eq (box17503_15_gram1062_run32_eq))))

def box17503_15_gram1062 : Tree 11 := .close 36 0x652121a0a250a21061a95198a098a194619495846584508495a354a38491a39143919381a08190814081a6718671a941803164a981a961a953a891a8a398718387a1a981a3819381
private theorem box17503_15_gram1062_checked : box17503_15_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1054_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1062_run (by decide +kernel)

def box17503_15_gram1054 : Tree 11 := .split 2 0x903182a5 1 8 (129488755795221) box17503_15_gram1055 box17503_15_gram1062
private theorem box17503_15_gram1054_checked : box17503_15_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1052_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1054_run box17503_15_gram1054_left_eq box17503_15_gram1054_right_eq box17503_15_gram1055_checked box17503_15_gram1062_checked

def box17503_15_gram1052 : Tree 11 := .split 7 0x619464a9a94191a891a4718387a1 8 10 (-176538294099918) box17503_15_gram1053 box17503_15_gram1054
theorem box17503_15_gram1052_checked : box17503_15_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1020_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1052_run box17503_15_gram1052_left_eq box17503_15_gram1052_right_eq box17503_15_gram1053_checked box17503_15_gram1054_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
