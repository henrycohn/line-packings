module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_14_gram252_run : box18909_14_gram200_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram200_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram200_right

private def box18909_14_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram200_right 0 0 5 9 (102033775321981) false).map Grid.toRows)
private def box18909_14_gram252_left : Option (Grid 12) := box18909_14_gram252_leftRows.map Grid.ofRows
private theorem box18909_14_gram252_left_eq : splitChild? row18909Orientation.signs box18909_14_gram200_right 0 0 5 9 (102033775321981) false = box18909_14_gram252_left := by decide +kernel

private def box18909_14_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram200_right 0 0 5 9 (102033775321981) true).map Grid.toRows)
private def box18909_14_gram252_right : Option (Grid 12) := box18909_14_gram252_rightRows.map Grid.ofRows
private theorem box18909_14_gram252_right_eq : splitChild? row18909Orientation.signs box18909_14_gram200_right 0 0 5 9 (102033775321981) true = box18909_14_gram252_right := by decide +kernel

private def box18909_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram252_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_14_gram253_run0 : Option (Grid 12) := box18909_14_gram253_run0Rows.map Grid.ofRows
private theorem box18909_14_gram253_run0_eq : (box18909_14_gram252_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_14_gram253_run0 := by decide +kernel

private theorem box18909_14_gram253_run : box18909_14_gram252_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_14_gram253_run0 :=
  box18909_14_gram253_run0_eq

private def box18909_14_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram253_run0 0 0 1 9 (57458644422568) false).map Grid.toRows)
private def box18909_14_gram253_left : Option (Grid 12) := box18909_14_gram253_leftRows.map Grid.ofRows
private theorem box18909_14_gram253_left_eq : splitChild? row18909Orientation.signs box18909_14_gram253_run0 0 0 1 9 (57458644422568) false = box18909_14_gram253_left := by decide +kernel

private def box18909_14_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram253_run0 0 0 1 9 (57458644422568) true).map Grid.toRows)
private def box18909_14_gram253_right : Option (Grid 12) := box18909_14_gram253_rightRows.map Grid.ofRows
private theorem box18909_14_gram253_right_eq : splitChild? row18909Orientation.signs box18909_14_gram253_run0 0 0 1 9 (57458644422568) true = box18909_14_gram253_right := by decide +kernel

private def box18909_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram253_left.bind (run row18909Orientation.signs 32 0x619461926472915276917491729192519231423143802130321042962195619476936493729361936392953291329251425192316390213032102193329192519031))).map Grid.toRows)
private def box18909_14_gram254_run0 : Option (Grid 12) := box18909_14_gram254_run0Rows.map Grid.ofRows
private theorem box18909_14_gram254_run0_eq : (box18909_14_gram253_left.bind (run row18909Orientation.signs 32 0x619461926472915276917491729192519231423143802130321042962195619476936493729361936392953291329251425192316390213032102193329192519031)) = box18909_14_gram254_run0 := by decide +kernel

private def box18909_14_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram254_run0.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_14_gram254_run32 : Option (Grid 12) := box18909_14_gram254_run32Rows.map Grid.ofRows
private theorem box18909_14_gram254_run32_eq : (box18909_14_gram254_run0.bind (run row18909Orientation.signs 1 0x6194)) = box18909_14_gram254_run32 := by decide +kernel

private theorem box18909_14_gram254_run : box18909_14_gram253_left.bind (run row18909Orientation.signs 33 0x619461926472915276917491729192519231423143802130321042962195619476936493729361936392953291329251425192316390213032102193329192519031) = box18909_14_gram254_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x619461926472915276917491729192519231423143802130321042962195619476936493729361936392953291329251425192316390213032102193329192519031 box18909_14_gram254_run0_eq (box18909_14_gram254_run32_eq)

def box18909_14_gram254 : Tree 12 := .close 33 0x619461926472915276917491729192519231423143802130321042962195619476936493729361936392953291329251425192316390213032102193329192519031
private theorem box18909_14_gram254_checked : box18909_14_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram253_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram254_run (by decide +kernel)

private def box18909_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram253_right.bind (run row18909Orientation.signs 2 0x42515491))).map Grid.toRows)
private def box18909_14_gram255_run0 : Option (Grid 12) := box18909_14_gram255_run0Rows.map Grid.ofRows
private theorem box18909_14_gram255_run0_eq : (box18909_14_gram253_right.bind (run row18909Orientation.signs 2 0x42515491)) = box18909_14_gram255_run0 := by decide +kernel

private theorem box18909_14_gram255_run : box18909_14_gram253_right.bind (run row18909Orientation.signs 2 0x42515491) = box18909_14_gram255_run0 :=
  box18909_14_gram255_run0_eq

private def box18909_14_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram255_run0 0 0 3 9 (-51347244694185) false).map Grid.toRows)
private def box18909_14_gram255_left : Option (Grid 12) := box18909_14_gram255_leftRows.map Grid.ofRows
private theorem box18909_14_gram255_left_eq : splitChild? row18909Orientation.signs box18909_14_gram255_run0 0 0 3 9 (-51347244694185) false = box18909_14_gram255_left := by decide +kernel

private def box18909_14_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram255_run0 0 0 3 9 (-51347244694185) true).map Grid.toRows)
private def box18909_14_gram255_right : Option (Grid 12) := box18909_14_gram255_rightRows.map Grid.ofRows
private theorem box18909_14_gram255_right_eq : splitChild? row18909Orientation.signs box18909_14_gram255_run0 0 0 3 9 (-51347244694185) true = box18909_14_gram255_right := by decide +kernel

private def box18909_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram255_left.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_14_gram256_run0 : Option (Grid 12) := box18909_14_gram256_run0Rows.map Grid.ofRows
private theorem box18909_14_gram256_run0_eq : (box18909_14_gram255_left.bind (run row18909Orientation.signs 1 0x6390)) = box18909_14_gram256_run0 := by decide +kernel

private theorem box18909_14_gram256_run : box18909_14_gram255_left.bind (run row18909Orientation.signs 1 0x6390) = box18909_14_gram256_run0 :=
  box18909_14_gram256_run0_eq

private def box18909_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram256_run0 0 0 5 9 (86603111182232) false).map Grid.toRows)
private def box18909_14_gram256_left : Option (Grid 12) := box18909_14_gram256_leftRows.map Grid.ofRows
private theorem box18909_14_gram256_left_eq : splitChild? row18909Orientation.signs box18909_14_gram256_run0 0 0 5 9 (86603111182232) false = box18909_14_gram256_left := by decide +kernel

private def box18909_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram256_run0 0 0 5 9 (86603111182232) true).map Grid.toRows)
private def box18909_14_gram256_right : Option (Grid 12) := box18909_14_gram256_rightRows.map Grid.ofRows
private theorem box18909_14_gram256_right_eq : splitChild? row18909Orientation.signs box18909_14_gram256_run0 0 0 5 9 (86603111182232) true = box18909_14_gram256_right := by decide +kernel

private def box18909_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram256_left.bind (run row18909Orientation.signs 2 0x63954395))).map Grid.toRows)
private def box18909_14_gram257_run0 : Option (Grid 12) := box18909_14_gram257_run0Rows.map Grid.ofRows
private theorem box18909_14_gram257_run0_eq : (box18909_14_gram256_left.bind (run row18909Orientation.signs 2 0x63954395)) = box18909_14_gram257_run0 := by decide +kernel

private theorem box18909_14_gram257_run : box18909_14_gram256_left.bind (run row18909Orientation.signs 2 0x63954395) = box18909_14_gram257_run0 :=
  box18909_14_gram257_run0_eq

private def box18909_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram257_run0 0 0 1 9 (71798785504497) false).map Grid.toRows)
private def box18909_14_gram257_left : Option (Grid 12) := box18909_14_gram257_leftRows.map Grid.ofRows
private theorem box18909_14_gram257_left_eq : splitChild? row18909Orientation.signs box18909_14_gram257_run0 0 0 1 9 (71798785504497) false = box18909_14_gram257_left := by decide +kernel

private def box18909_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram257_run0 0 0 1 9 (71798785504497) true).map Grid.toRows)
private def box18909_14_gram257_right : Option (Grid 12) := box18909_14_gram257_rightRows.map Grid.ofRows
private theorem box18909_14_gram257_right_eq : splitChild? row18909Orientation.signs box18909_14_gram257_run0 0 0 1 9 (71798785504497) true = box18909_14_gram257_right := by decide +kernel

private def box18909_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram257_left.bind (run row18909Orientation.signs 24 0x916261526532639192312130321021966194649392536392615265329251639021303210659392532153539143919031))).map Grid.toRows)
private def box18909_14_gram258_run0 : Option (Grid 12) := box18909_14_gram258_run0Rows.map Grid.ofRows
private theorem box18909_14_gram258_run0_eq : (box18909_14_gram257_left.bind (run row18909Orientation.signs 24 0x916261526532639192312130321021966194649392536392615265329251639021303210659392532153539143919031)) = box18909_14_gram258_run0 := by decide +kernel

private theorem box18909_14_gram258_run : box18909_14_gram257_left.bind (run row18909Orientation.signs 24 0x916261526532639192312130321021966194649392536392615265329251639021303210659392532153539143919031) = box18909_14_gram258_run0 :=
  box18909_14_gram258_run0_eq

def box18909_14_gram258 : Tree 12 := .close 24 0x916261526532639192312130321021966194649392536392615265329251639021303210659392532153539143919031
private theorem box18909_14_gram258_checked : box18909_14_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram257_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram258_run (by decide +kernel)

private def box18909_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram257_right.bind (run row18909Orientation.signs 9 0x925361946593649363905491439190519031))).map Grid.toRows)
private def box18909_14_gram259_run0 : Option (Grid 12) := box18909_14_gram259_run0Rows.map Grid.ofRows
private theorem box18909_14_gram259_run0_eq : (box18909_14_gram257_right.bind (run row18909Orientation.signs 9 0x925361946593649363905491439190519031)) = box18909_14_gram259_run0 := by decide +kernel

private theorem box18909_14_gram259_run : box18909_14_gram257_right.bind (run row18909Orientation.signs 9 0x925361946593649363905491439190519031) = box18909_14_gram259_run0 :=
  box18909_14_gram259_run0_eq

private def box18909_14_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram259_run0 0 0 3 9 (-62631685911922) false).map Grid.toRows)
private def box18909_14_gram259_left : Option (Grid 12) := box18909_14_gram259_leftRows.map Grid.ofRows
private theorem box18909_14_gram259_left_eq : splitChild? row18909Orientation.signs box18909_14_gram259_run0 0 0 3 9 (-62631685911922) false = box18909_14_gram259_left := by decide +kernel

private def box18909_14_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram259_run0 0 0 3 9 (-62631685911922) true).map Grid.toRows)
private def box18909_14_gram259_right : Option (Grid 12) := box18909_14_gram259_rightRows.map Grid.ofRows
private theorem box18909_14_gram259_right_eq : splitChild? row18909Orientation.signs box18909_14_gram259_run0 0 0 3 9 (-62631685911922) true = box18909_14_gram259_right := by decide +kernel

private def box18909_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram259_left.bind (run row18909Orientation.signs 20 0x31202196619561946453925361526532639132906194645392536532639153914391903163903290))).map Grid.toRows)
private def box18909_14_gram260_run0 : Option (Grid 12) := box18909_14_gram260_run0Rows.map Grid.ofRows
private theorem box18909_14_gram260_run0_eq : (box18909_14_gram259_left.bind (run row18909Orientation.signs 20 0x31202196619561946453925361526532639132906194645392536532639153914391903163903290)) = box18909_14_gram260_run0 := by decide +kernel

private theorem box18909_14_gram260_run : box18909_14_gram259_left.bind (run row18909Orientation.signs 20 0x31202196619561946453925361526532639132906194645392536532639153914391903163903290) = box18909_14_gram260_run0 :=
  box18909_14_gram260_run0_eq

def box18909_14_gram260 : Tree 12 := .close 20 0x31202196619561946453925361526532639132906194645392536532639153914391903163903290
private theorem box18909_14_gram260_checked : box18909_14_gram260.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram259_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram260_run (by decide +kernel)

private def box18909_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram259_right.bind (run row18909Orientation.signs 17 0x31202196619561946453639261526532639163903210619464939253215353914391))).map Grid.toRows)
private def box18909_14_gram261_run0 : Option (Grid 12) := box18909_14_gram261_run0Rows.map Grid.ofRows
private theorem box18909_14_gram261_run0_eq : (box18909_14_gram259_right.bind (run row18909Orientation.signs 17 0x31202196619561946453639261526532639163903210619464939253215353914391)) = box18909_14_gram261_run0 := by decide +kernel

private theorem box18909_14_gram261_run : box18909_14_gram259_right.bind (run row18909Orientation.signs 17 0x31202196619561946453639261526532639163903210619464939253215353914391) = box18909_14_gram261_run0 :=
  box18909_14_gram261_run0_eq

def box18909_14_gram261 : Tree 12 := .close 17 0x31202196619561946453639261526532639163903210619464939253215353914391
private theorem box18909_14_gram261_checked : box18909_14_gram261.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram259_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram261_run (by decide +kernel)

def box18909_14_gram259 : Tree 12 := .split 9 0x925361946593649363905491439190519031 3 9 (-62631685911922) box18909_14_gram260 box18909_14_gram261
private theorem box18909_14_gram259_checked : box18909_14_gram259.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram257_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram259_run box18909_14_gram259_left_eq box18909_14_gram259_right_eq box18909_14_gram260_checked box18909_14_gram261_checked

def box18909_14_gram257 : Tree 12 := .split 2 0x63954395 1 9 (71798785504497) box18909_14_gram258 box18909_14_gram259
private theorem box18909_14_gram257_checked : box18909_14_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram256_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram257_run box18909_14_gram257_left_eq box18909_14_gram257_right_eq box18909_14_gram258_checked box18909_14_gram259_checked

private def box18909_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram256_right.bind (run row18909Orientation.signs 3 0x639543956593))).map Grid.toRows)
private def box18909_14_gram262_run0 : Option (Grid 12) := box18909_14_gram262_run0Rows.map Grid.ofRows
private theorem box18909_14_gram262_run0_eq : (box18909_14_gram256_right.bind (run row18909Orientation.signs 3 0x639543956593)) = box18909_14_gram262_run0 := by decide +kernel

private theorem box18909_14_gram262_run : box18909_14_gram256_right.bind (run row18909Orientation.signs 3 0x639543956593) = box18909_14_gram262_run0 :=
  box18909_14_gram262_run0_eq

private def box18909_14_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram262_run0 0 0 1 9 (71798785504497) false).map Grid.toRows)
private def box18909_14_gram262_left : Option (Grid 12) := box18909_14_gram262_leftRows.map Grid.ofRows
private theorem box18909_14_gram262_left_eq : splitChild? row18909Orientation.signs box18909_14_gram262_run0 0 0 1 9 (71798785504497) false = box18909_14_gram262_left := by decide +kernel

private def box18909_14_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram262_run0 0 0 1 9 (71798785504497) true).map Grid.toRows)
private def box18909_14_gram262_right : Option (Grid 12) := box18909_14_gram262_rightRows.map Grid.ofRows
private theorem box18909_14_gram262_right_eq : splitChild? row18909Orientation.signs box18909_14_gram262_run0 0 0 1 9 (71798785504497) true = box18909_14_gram262_right := by decide +kernel

private def box18909_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram262_left.bind (run row18909Orientation.signs 17 0x31202196619464936392619261526532925192316390213032102153539143919031))).map Grid.toRows)
private def box18909_14_gram263_run0 : Option (Grid 12) := box18909_14_gram263_run0Rows.map Grid.ofRows
private theorem box18909_14_gram263_run0_eq : (box18909_14_gram262_left.bind (run row18909Orientation.signs 17 0x31202196619464936392619261526532925192316390213032102153539143919031)) = box18909_14_gram263_run0 := by decide +kernel

private theorem box18909_14_gram263_run : box18909_14_gram262_left.bind (run row18909Orientation.signs 17 0x31202196619464936392619261526532925192316390213032102153539143919031) = box18909_14_gram263_run0 :=
  box18909_14_gram263_run0_eq

def box18909_14_gram263 : Tree 12 := .close 17 0x31202196619464936392619261526532925192316390213032102153539143919031
private theorem box18909_14_gram263_checked : box18909_14_gram263.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram262_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram263_run (by decide +kernel)

private def box18909_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram262_right.bind (run row18909Orientation.signs 32 0x6052604265914231603140316321432150212130321042962196639561956194925365326432639192614231213032104296219661946453925361526532639163902130321061946453215365326391905163902130321061946453215360526532502163902130321021536052905150212130321021535491539143919031))).map Grid.toRows)
private def box18909_14_gram264_run0 : Option (Grid 12) := box18909_14_gram264_run0Rows.map Grid.ofRows
private theorem box18909_14_gram264_run0_eq : (box18909_14_gram262_right.bind (run row18909Orientation.signs 32 0x6052604265914231603140316321432150212130321042962196639561956194925365326432639192614231213032104296219661946453925361526532639163902130321061946453215365326391905163902130321061946453215360526532502163902130321021536052905150212130321021535491539143919031)) = box18909_14_gram264_run0 := by decide +kernel

private def box18909_14_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram264_run0.bind (run row18909Orientation.signs 32 0x60526042659142316031403163214321502121303210429621966395619561949253653264326391926142312130321042962196619464539253615265326391))).map Grid.toRows)
private def box18909_14_gram264_run32 : Option (Grid 12) := box18909_14_gram264_run32Rows.map Grid.ofRows
private theorem box18909_14_gram264_run32_eq : (box18909_14_gram264_run0.bind (run row18909Orientation.signs 32 0x60526042659142316031403163214321502121303210429621966395619561949253653264326391926142312130321042962196619464539253615265326391)) = box18909_14_gram264_run32 := by decide +kernel

private theorem box18909_14_gram264_run : box18909_14_gram262_right.bind (run row18909Orientation.signs 64 0x6052604265914231603140316321432150212130321042962196639561956194925365326432639192614231213032104296219661946453925361526532639163902130321061946453215365326391905163902130321061946453215360526532502163902130321021536052905150212130321021535491539143919031) = box18909_14_gram264_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x6052604265914231603140316321432150212130321042962196639561956194925365326432639192614231213032104296219661946453925361526532639163902130321061946453215365326391905163902130321061946453215360526532502163902130321021536052905150212130321021535491539143919031 box18909_14_gram264_run0_eq (box18909_14_gram264_run32_eq)

def box18909_14_gram264 : Tree 12 := .close 64 0x6052604265914231603140316321432150212130321042962196639561956194925365326432639192614231213032104296219661946453925361526532639163902130321061946453215365326391905163902130321061946453215360526532502163902130321021536052905150212130321021535491539143919031
private theorem box18909_14_gram264_checked : box18909_14_gram264.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram262_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram264_run (by decide +kernel)

def box18909_14_gram262 : Tree 12 := .split 3 0x639543956593 1 9 (71798785504497) box18909_14_gram263 box18909_14_gram264
private theorem box18909_14_gram262_checked : box18909_14_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram256_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram262_run box18909_14_gram262_left_eq box18909_14_gram262_right_eq box18909_14_gram263_checked box18909_14_gram264_checked

def box18909_14_gram256 : Tree 12 := .split 1 0x6390 5 9 (86603111182232) box18909_14_gram257 box18909_14_gram262
private theorem box18909_14_gram256_checked : box18909_14_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram255_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram256_run box18909_14_gram256_left_eq box18909_14_gram256_right_eq box18909_14_gram257_checked box18909_14_gram262_checked

private def box18909_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram255_right.bind (run row18909Orientation.signs 30 0x429692436432639142314321213032104296619464932193925363929231639021303210219392536052439190515031502121303210439521535391))).map Grid.toRows)
private def box18909_14_gram265_run0 : Option (Grid 12) := box18909_14_gram265_run0Rows.map Grid.ofRows
private theorem box18909_14_gram265_run0_eq : (box18909_14_gram255_right.bind (run row18909Orientation.signs 30 0x429692436432639142314321213032104296619464932193925363929231639021303210219392536052439190515031502121303210439521535391)) = box18909_14_gram265_run0 := by decide +kernel

private theorem box18909_14_gram265_run : box18909_14_gram255_right.bind (run row18909Orientation.signs 30 0x429692436432639142314321213032104296619464932193925363929231639021303210219392536052439190515031502121303210439521535391) = box18909_14_gram265_run0 :=
  box18909_14_gram265_run0_eq

def box18909_14_gram265 : Tree 12 := .close 30 0x429692436432639142314321213032104296619464932193925363929231639021303210219392536052439190515031502121303210439521535391
private theorem box18909_14_gram265_checked : box18909_14_gram265.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram255_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram265_run (by decide +kernel)

def box18909_14_gram255 : Tree 12 := .split 2 0x42515491 3 9 (-51347244694185) box18909_14_gram256 box18909_14_gram265
private theorem box18909_14_gram255_checked : box18909_14_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram253_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram255_run box18909_14_gram255_left_eq box18909_14_gram255_right_eq box18909_14_gram256_checked box18909_14_gram265_checked

def box18909_14_gram253 : Tree 12 := .split 1 0x9051 1 9 (57458644422568) box18909_14_gram254 box18909_14_gram255
private theorem box18909_14_gram253_checked : box18909_14_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram252_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram253_run box18909_14_gram253_left_eq box18909_14_gram253_right_eq box18909_14_gram254_checked box18909_14_gram255_checked

private theorem box18909_14_gram266_run : box18909_14_gram252_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram252_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram252_right

private def box18909_14_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram252_right 0 0 1 9 (57458644422568) false).map Grid.toRows)
private def box18909_14_gram266_left : Option (Grid 12) := box18909_14_gram266_leftRows.map Grid.ofRows
private theorem box18909_14_gram266_left_eq : splitChild? row18909Orientation.signs box18909_14_gram252_right 0 0 1 9 (57458644422568) false = box18909_14_gram266_left := by decide +kernel

private def box18909_14_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram252_right 0 0 1 9 (57458644422568) true).map Grid.toRows)
private def box18909_14_gram266_right : Option (Grid 12) := box18909_14_gram266_rightRows.map Grid.ofRows
private theorem box18909_14_gram266_right_eq : splitChild? row18909Orientation.signs box18909_14_gram252_right 0 0 1 9 (57458644422568) true = box18909_14_gram266_right := by decide +kernel

private def box18909_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram266_left.bind (run row18909Orientation.signs 3 0x915292519231))).map Grid.toRows)
private def box18909_14_gram267_run0 : Option (Grid 12) := box18909_14_gram267_run0Rows.map Grid.ofRows
private theorem box18909_14_gram267_run0_eq : (box18909_14_gram266_left.bind (run row18909Orientation.signs 3 0x915292519231)) = box18909_14_gram267_run0 := by decide +kernel

private theorem box18909_14_gram267_run : box18909_14_gram266_left.bind (run row18909Orientation.signs 3 0x915292519231) = box18909_14_gram267_run0 :=
  box18909_14_gram267_run0_eq

def box18909_14_gram267 : Tree 12 := .close 3 0x915292519231
private theorem box18909_14_gram267_checked : box18909_14_gram267.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram266_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram267_run (by decide +kernel)

private def box18909_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram266_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_14_gram268_run0 : Option (Grid 12) := box18909_14_gram268_run0Rows.map Grid.ofRows
private theorem box18909_14_gram268_run0_eq : (box18909_14_gram266_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_14_gram268_run0 := by decide +kernel

private theorem box18909_14_gram268_run : box18909_14_gram266_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_14_gram268_run0 :=
  box18909_14_gram268_run0_eq

private def box18909_14_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram268_run0 0 0 3 9 (-51347244694185) false).map Grid.toRows)
private def box18909_14_gram268_left : Option (Grid 12) := box18909_14_gram268_leftRows.map Grid.ofRows
private theorem box18909_14_gram268_left_eq : splitChild? row18909Orientation.signs box18909_14_gram268_run0 0 0 3 9 (-51347244694185) false = box18909_14_gram268_left := by decide +kernel

private def box18909_14_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram268_run0 0 0 3 9 (-51347244694185) true).map Grid.toRows)
private def box18909_14_gram268_right : Option (Grid 12) := box18909_14_gram268_rightRows.map Grid.ofRows
private theorem box18909_14_gram268_right_eq : splitChild? row18909Orientation.signs box18909_14_gram268_run0 0 0 3 9 (-51347244694185) true = box18909_14_gram268_right := by decide +kernel

private def box18909_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram268_left.bind (run row18909Orientation.signs 32 0x219392519231213032102193925192312130321021939251923121303210219392519231213032102193925192312130321021303210219392512130321065932193439192519031))).map Grid.toRows)
private def box18909_14_gram269_run0 : Option (Grid 12) := box18909_14_gram269_run0Rows.map Grid.ofRows
private theorem box18909_14_gram269_run0_eq : (box18909_14_gram268_left.bind (run row18909Orientation.signs 32 0x219392519231213032102193925192312130321021939251923121303210219392519231213032102193925192312130321021303210219392512130321065932193439192519031)) = box18909_14_gram269_run0 := by decide +kernel

private def box18909_14_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram269_run0.bind (run row18909Orientation.signs 4 0x2193925192312130))).map Grid.toRows)
private def box18909_14_gram269_run32 : Option (Grid 12) := box18909_14_gram269_run32Rows.map Grid.ofRows
private theorem box18909_14_gram269_run32_eq : (box18909_14_gram269_run0.bind (run row18909Orientation.signs 4 0x2193925192312130)) = box18909_14_gram269_run32 := by decide +kernel

private theorem box18909_14_gram269_run : box18909_14_gram268_left.bind (run row18909Orientation.signs 36 0x219392519231213032102193925192312130321021939251923121303210219392519231213032102193925192312130321021303210219392512130321065932193439192519031) = box18909_14_gram269_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x219392519231213032102193925192312130321021939251923121303210219392519231213032102193925192312130321021303210219392512130321065932193439192519031 box18909_14_gram269_run0_eq (box18909_14_gram269_run32_eq)

private def box18909_14_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram269_run32 0 0 5 9 (117464439461730) false).map Grid.toRows)
private def box18909_14_gram269_left : Option (Grid 12) := box18909_14_gram269_leftRows.map Grid.ofRows
private theorem box18909_14_gram269_left_eq : splitChild? row18909Orientation.signs box18909_14_gram269_run32 0 0 5 9 (117464439461730) false = box18909_14_gram269_left := by decide +kernel

private def box18909_14_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram269_run32 0 0 5 9 (117464439461730) true).map Grid.toRows)
private def box18909_14_gram269_right : Option (Grid 12) := box18909_14_gram269_rightRows.map Grid.ofRows
private theorem box18909_14_gram269_right_eq : splitChild? row18909Orientation.signs box18909_14_gram269_run32 0 0 5 9 (117464439461730) true = box18909_14_gram269_right := by decide +kernel

private def box18909_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram269_left.bind (run row18909Orientation.signs 6 0x639543956052549190515021))).map Grid.toRows)
private def box18909_14_gram270_run0 : Option (Grid 12) := box18909_14_gram270_run0Rows.map Grid.ofRows
private theorem box18909_14_gram270_run0_eq : (box18909_14_gram269_left.bind (run row18909Orientation.signs 6 0x639543956052549190515021)) = box18909_14_gram270_run0 := by decide +kernel

private theorem box18909_14_gram270_run : box18909_14_gram269_left.bind (run row18909Orientation.signs 6 0x639543956052549190515021) = box18909_14_gram270_run0 :=
  box18909_14_gram270_run0_eq

private def box18909_14_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram270_run0 0 0 1 9 (71798785504497) false).map Grid.toRows)
private def box18909_14_gram270_left : Option (Grid 12) := box18909_14_gram270_leftRows.map Grid.ofRows
private theorem box18909_14_gram270_left_eq : splitChild? row18909Orientation.signs box18909_14_gram270_run0 0 0 1 9 (71798785504497) false = box18909_14_gram270_left := by decide +kernel

private def box18909_14_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram270_run0 0 0 1 9 (71798785504497) true).map Grid.toRows)
private def box18909_14_gram270_right : Option (Grid 12) := box18909_14_gram270_rightRows.map Grid.ofRows
private theorem box18909_14_gram270_right_eq : splitChild? row18909Orientation.signs box18909_14_gram270_run0 0 0 1 9 (71798785504497) true = box18909_14_gram270_right := by decide +kernel

private def box18909_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram270_left.bind (run row18909Orientation.signs 11 0x31202196619464936392619261526532439192316390))).map Grid.toRows)
private def box18909_14_gram271_run0 : Option (Grid 12) := box18909_14_gram271_run0Rows.map Grid.ofRows
private theorem box18909_14_gram271_run0_eq : (box18909_14_gram270_left.bind (run row18909Orientation.signs 11 0x31202196619464936392619261526532439192316390)) = box18909_14_gram271_run0 := by decide +kernel

private theorem box18909_14_gram271_run : box18909_14_gram270_left.bind (run row18909Orientation.signs 11 0x31202196619464936392619261526532439192316390) = box18909_14_gram271_run0 :=
  box18909_14_gram271_run0_eq

def box18909_14_gram271 : Tree 12 := .close 11 0x31202196619464936392619261526532439192316390
private theorem box18909_14_gram271_checked : box18909_14_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram270_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram271_run (by decide +kernel)

private def box18909_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram270_right.bind (run row18909Orientation.signs 32 0x91629231213032106194219392616451213032102196619492536152653264326391423163902130321042966194219364536052653254915391439142919251905190315021639021303210))).map Grid.toRows)
private def box18909_14_gram272_run0 : Option (Grid 12) := box18909_14_gram272_run0Rows.map Grid.ofRows
private theorem box18909_14_gram272_run0_eq : (box18909_14_gram270_right.bind (run row18909Orientation.signs 32 0x91629231213032106194219392616451213032102196619492536152653264326391423163902130321042966194219364536052653254915391439142919251905190315021639021303210)) = box18909_14_gram272_run0 := by decide +kernel

private def box18909_14_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram272_run0.bind (run row18909Orientation.signs 6 0x916292312130321061942193))).map Grid.toRows)
private def box18909_14_gram272_run32 : Option (Grid 12) := box18909_14_gram272_run32Rows.map Grid.ofRows
private theorem box18909_14_gram272_run32_eq : (box18909_14_gram272_run0.bind (run row18909Orientation.signs 6 0x916292312130321061942193)) = box18909_14_gram272_run32 := by decide +kernel

private theorem box18909_14_gram272_run : box18909_14_gram270_right.bind (run row18909Orientation.signs 38 0x91629231213032106194219392616451213032102196619492536152653264326391423163902130321042966194219364536052653254915391439142919251905190315021639021303210) = box18909_14_gram272_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x91629231213032106194219392616451213032102196619492536152653264326391423163902130321042966194219364536052653254915391439142919251905190315021639021303210 box18909_14_gram272_run0_eq (box18909_14_gram272_run32_eq)

def box18909_14_gram272 : Tree 12 := .close 38 0x91629231213032106194219392616451213032102196619492536152653264326391423163902130321042966194219364536052653254915391439142919251905190315021639021303210
private theorem box18909_14_gram272_checked : box18909_14_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram270_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram272_run (by decide +kernel)

def box18909_14_gram270 : Tree 12 := .split 6 0x639543956052549190515021 1 9 (71798785504497) box18909_14_gram271 box18909_14_gram272
private theorem box18909_14_gram270_checked : box18909_14_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram269_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram270_run box18909_14_gram270_left_eq box18909_14_gram270_right_eq box18909_14_gram271_checked box18909_14_gram272_checked

private def box18909_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram269_right.bind (run row18909Orientation.signs 32 0x943293419241923142314321213032104296219661944392619261526432913242919251923121303210429621936453639243926532913292514251923163902130321063952193605254915391925190519231502121303210))).map Grid.toRows)
private def box18909_14_gram273_run0 : Option (Grid 12) := box18909_14_gram273_run0Rows.map Grid.ofRows
private theorem box18909_14_gram273_run0_eq : (box18909_14_gram269_right.bind (run row18909Orientation.signs 32 0x943293419241923142314321213032104296219661944392619261526432913242919251923121303210429621936453639243926532913292514251923163902130321063952193605254915391925190519231502121303210)) = box18909_14_gram273_run0 := by decide +kernel

private def box18909_14_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram273_run0.bind (run row18909Orientation.signs 13 0x9432934192419231423143212130321042962196619443926192))).map Grid.toRows)
private def box18909_14_gram273_run32 : Option (Grid 12) := box18909_14_gram273_run32Rows.map Grid.ofRows
private theorem box18909_14_gram273_run32_eq : (box18909_14_gram273_run0.bind (run row18909Orientation.signs 13 0x9432934192419231423143212130321042962196619443926192)) = box18909_14_gram273_run32 := by decide +kernel

private theorem box18909_14_gram273_run : box18909_14_gram269_right.bind (run row18909Orientation.signs 45 0x943293419241923142314321213032104296219661944392619261526432913242919251923121303210429621936453639243926532913292514251923163902130321063952193605254915391925190519231502121303210) = box18909_14_gram273_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x943293419241923142314321213032104296219661944392619261526432913242919251923121303210429621936453639243926532913292514251923163902130321063952193605254915391925190519231502121303210 box18909_14_gram273_run0_eq (box18909_14_gram273_run32_eq)

def box18909_14_gram273 : Tree 12 := .close 45 0x943293419241923142314321213032104296219661944392619261526432913242919251923121303210429621936453639243926532913292514251923163902130321063952193605254915391925190519231502121303210
private theorem box18909_14_gram273_checked : box18909_14_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram269_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram273_run (by decide +kernel)

def box18909_14_gram269 : Tree 12 := .split 36 0x219392519231213032102193925192312130321021939251923121303210219392519231213032102193925192312130321021303210219392512130321065932193439192519031 5 9 (117464439461730) box18909_14_gram270 box18909_14_gram273
private theorem box18909_14_gram269_checked : box18909_14_gram269.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram268_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram269_run box18909_14_gram269_left_eq box18909_14_gram269_right_eq box18909_14_gram270_checked box18909_14_gram273_checked

private def box18909_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram268_right.bind (run row18909Orientation.signs 7 0x9152925192312130321021939253))).map Grid.toRows)
private def box18909_14_gram274_run0 : Option (Grid 12) := box18909_14_gram274_run0Rows.map Grid.ofRows
private theorem box18909_14_gram274_run0_eq : (box18909_14_gram268_right.bind (run row18909Orientation.signs 7 0x9152925192312130321021939253)) = box18909_14_gram274_run0 := by decide +kernel

private theorem box18909_14_gram274_run : box18909_14_gram268_right.bind (run row18909Orientation.signs 7 0x9152925192312130321021939253) = box18909_14_gram274_run0 :=
  box18909_14_gram274_run0_eq

def box18909_14_gram274 : Tree 12 := .close 7 0x9152925192312130321021939253
private theorem box18909_14_gram274_checked : box18909_14_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram268_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram274_run (by decide +kernel)

def box18909_14_gram268 : Tree 12 := .split 1 0x9051 3 9 (-51347244694185) box18909_14_gram269 box18909_14_gram274
private theorem box18909_14_gram268_checked : box18909_14_gram268.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram266_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram268_run box18909_14_gram268_left_eq box18909_14_gram268_right_eq box18909_14_gram269_checked box18909_14_gram274_checked

def box18909_14_gram266 : Tree 12 := .split 0 0x0 1 9 (57458644422568) box18909_14_gram267 box18909_14_gram268
private theorem box18909_14_gram266_checked : box18909_14_gram266.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram252_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram266_run box18909_14_gram266_left_eq box18909_14_gram266_right_eq box18909_14_gram267_checked box18909_14_gram268_checked

def box18909_14_gram252 : Tree 12 := .split 0 0x0 5 9 (102033775321981) box18909_14_gram253 box18909_14_gram266
theorem box18909_14_gram252_checked : box18909_14_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram200_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram252_run box18909_14_gram252_left_eq box18909_14_gram252_right_eq box18909_14_gram253_checked box18909_14_gram266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
