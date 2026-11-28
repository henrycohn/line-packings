module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box09.Bounds

/-! # Gram checks for row 10541 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram0_right.bind (run row10541Orientation.signs 2 0x43806073))).map Grid.toRows)
private def box10541_9_gram56_run0 : Option (Grid 12) := box10541_9_gram56_run0Rows.map Grid.ofRows
private theorem box10541_9_gram56_run0_eq : (box10541_9_gram0_right.bind (run row10541Orientation.signs 2 0x43806073)) = box10541_9_gram56_run0 := by decide +kernel

private theorem box10541_9_gram56_run : box10541_9_gram0_right.bind (run row10541Orientation.signs 2 0x43806073) = box10541_9_gram56_run0 :=
  box10541_9_gram56_run0_eq

private def box10541_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram56_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box10541_9_gram56_left : Option (Grid 12) := box10541_9_gram56_leftRows.map Grid.ofRows
private theorem box10541_9_gram56_left_eq : splitChild? row10541Orientation.signs box10541_9_gram56_run0 0 0 4 6 (-115399824534878) false = box10541_9_gram56_left := by decide +kernel

private def box10541_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram56_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box10541_9_gram56_right : Option (Grid 12) := box10541_9_gram56_rightRows.map Grid.ofRows
private theorem box10541_9_gram56_right_eq : splitChild? row10541Orientation.signs box10541_9_gram56_run0 0 0 4 6 (-115399824534878) true = box10541_9_gram56_right := by decide +kernel

private theorem box10541_9_gram57_run : box10541_9_gram56_left.bind (run row10541Orientation.signs 0 0x0) = box10541_9_gram56_left :=
  run_from_zero row10541Orientation.signs 0 box10541_9_gram56_left

private def box10541_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram56_left 0 0 3 4 (95465928584210) false).map Grid.toRows)
private def box10541_9_gram57_left : Option (Grid 12) := box10541_9_gram57_leftRows.map Grid.ofRows
private theorem box10541_9_gram57_left_eq : splitChild? row10541Orientation.signs box10541_9_gram56_left 0 0 3 4 (95465928584210) false = box10541_9_gram57_left := by decide +kernel

private def box10541_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram56_left 0 0 3 4 (95465928584210) true).map Grid.toRows)
private def box10541_9_gram57_right : Option (Grid 12) := box10541_9_gram57_rightRows.map Grid.ofRows
private theorem box10541_9_gram57_right_eq : splitChild? row10541Orientation.signs box10541_9_gram56_left 0 0 3 4 (95465928584210) true = box10541_9_gram57_right := by decide +kernel

private def box10541_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram57_left.bind (run row10541Orientation.signs 5 0x43804031438090414031))).map Grid.toRows)
private def box10541_9_gram58_run0 : Option (Grid 12) := box10541_9_gram58_run0Rows.map Grid.ofRows
private theorem box10541_9_gram58_run0_eq : (box10541_9_gram57_left.bind (run row10541Orientation.signs 5 0x43804031438090414031)) = box10541_9_gram58_run0 := by decide +kernel

private theorem box10541_9_gram58_run : box10541_9_gram57_left.bind (run row10541Orientation.signs 5 0x43804031438090414031) = box10541_9_gram58_run0 :=
  box10541_9_gram58_run0_eq

private def box10541_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram58_run0 0 0 3 6 (161441033371359) false).map Grid.toRows)
private def box10541_9_gram58_left : Option (Grid 12) := box10541_9_gram58_leftRows.map Grid.ofRows
private theorem box10541_9_gram58_left_eq : splitChild? row10541Orientation.signs box10541_9_gram58_run0 0 0 3 6 (161441033371359) false = box10541_9_gram58_left := by decide +kernel

private def box10541_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram58_run0 0 0 3 6 (161441033371359) true).map Grid.toRows)
private def box10541_9_gram58_right : Option (Grid 12) := box10541_9_gram58_rightRows.map Grid.ofRows
private theorem box10541_9_gram58_right_eq : splitChild? row10541Orientation.signs box10541_9_gram58_run0 0 0 3 6 (161441033371359) true = box10541_9_gram58_right := by decide +kernel

private def box10541_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram58_left.bind (run row10541Orientation.signs 1 0x7063))).map Grid.toRows)
private def box10541_9_gram59_run0 : Option (Grid 12) := box10541_9_gram59_run0Rows.map Grid.ofRows
private theorem box10541_9_gram59_run0_eq : (box10541_9_gram58_left.bind (run row10541Orientation.signs 1 0x7063)) = box10541_9_gram59_run0 := by decide +kernel

private theorem box10541_9_gram59_run : box10541_9_gram58_left.bind (run row10541Orientation.signs 1 0x7063) = box10541_9_gram59_run0 :=
  box10541_9_gram59_run0_eq

private def box10541_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram59_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box10541_9_gram59_left : Option (Grid 12) := box10541_9_gram59_leftRows.map Grid.ofRows
private theorem box10541_9_gram59_left_eq : splitChild? row10541Orientation.signs box10541_9_gram59_run0 0 0 4 6 (-161441033371360) false = box10541_9_gram59_left := by decide +kernel

private def box10541_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram59_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box10541_9_gram59_right : Option (Grid 12) := box10541_9_gram59_rightRows.map Grid.ofRows
private theorem box10541_9_gram59_right_eq : splitChild? row10541Orientation.signs box10541_9_gram59_run0 0 0 4 6 (-161441033371360) true = box10541_9_gram59_right := by decide +kernel

private def box10541_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram59_left.bind (run row10541Orientation.signs 3 0x98a4a964a694))).map Grid.toRows)
private def box10541_9_gram60_run0 : Option (Grid 12) := box10541_9_gram60_run0Rows.map Grid.ofRows
private theorem box10541_9_gram60_run0_eq : (box10541_9_gram59_left.bind (run row10541Orientation.signs 3 0x98a4a964a694)) = box10541_9_gram60_run0 := by decide +kernel

private theorem box10541_9_gram60_run : box10541_9_gram59_left.bind (run row10541Orientation.signs 3 0x98a4a964a694) = box10541_9_gram60_run0 :=
  box10541_9_gram60_run0_eq

private def box10541_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram60_run0 0 0 3 4 (72164008717866) false).map Grid.toRows)
private def box10541_9_gram60_left : Option (Grid 12) := box10541_9_gram60_leftRows.map Grid.ofRows
private theorem box10541_9_gram60_left_eq : splitChild? row10541Orientation.signs box10541_9_gram60_run0 0 0 3 4 (72164008717866) false = box10541_9_gram60_left := by decide +kernel

private def box10541_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram60_run0 0 0 3 4 (72164008717866) true).map Grid.toRows)
private def box10541_9_gram60_right : Option (Grid 12) := box10541_9_gram60_rightRows.map Grid.ofRows
private theorem box10541_9_gram60_right_eq : splitChild? row10541Orientation.signs box10541_9_gram60_run0 0 0 3 4 (72164008717866) true = box10541_9_gram60_right := by decide +kernel

private def box10541_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram60_left.bind (run row10541Orientation.signs 4 0x9084408380439341))).map Grid.toRows)
private def box10541_9_gram61_run0 : Option (Grid 12) := box10541_9_gram61_run0Rows.map Grid.ofRows
private theorem box10541_9_gram61_run0_eq : (box10541_9_gram60_left.bind (run row10541Orientation.signs 4 0x9084408380439341)) = box10541_9_gram61_run0 := by decide +kernel

private theorem box10541_9_gram61_run : box10541_9_gram60_left.bind (run row10541Orientation.signs 4 0x9084408380439341) = box10541_9_gram61_run0 :=
  box10541_9_gram61_run0_eq

private def box10541_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram61_run0 0 0 3 6 (138420428953118) false).map Grid.toRows)
private def box10541_9_gram61_left : Option (Grid 12) := box10541_9_gram61_leftRows.map Grid.ofRows
private theorem box10541_9_gram61_left_eq : splitChild? row10541Orientation.signs box10541_9_gram61_run0 0 0 3 6 (138420428953118) false = box10541_9_gram61_left := by decide +kernel

private def box10541_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram61_run0 0 0 3 6 (138420428953118) true).map Grid.toRows)
private def box10541_9_gram61_right : Option (Grid 12) := box10541_9_gram61_rightRows.map Grid.ofRows
private theorem box10541_9_gram61_right_eq : splitChild? row10541Orientation.signs box10541_9_gram61_run0 0 0 3 6 (138420428953118) true = box10541_9_gram61_right := by decide +kernel

private def box10541_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram61_left.bind (run row10541Orientation.signs 21 0x906292319031934093629062603292713240213072634263324042969271976421707430726370634380))).map Grid.toRows)
private def box10541_9_gram62_run0 : Option (Grid 12) := box10541_9_gram62_run0Rows.map Grid.ofRows
private theorem box10541_9_gram62_run0_eq : (box10541_9_gram61_left.bind (run row10541Orientation.signs 21 0x906292319031934093629062603292713240213072634263324042969271976421707430726370634380)) = box10541_9_gram62_run0 := by decide +kernel

private theorem box10541_9_gram62_run : box10541_9_gram61_left.bind (run row10541Orientation.signs 21 0x906292319031934093629062603292713240213072634263324042969271976421707430726370634380) = box10541_9_gram62_run0 :=
  box10541_9_gram62_run0_eq

def box10541_9_gram62 : Tree 12 := .close 21 0x906292319031934093629062603292713240213072634263324042969271976421707430726370634380
private theorem box10541_9_gram62_checked : box10541_9_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram62_run (by decide +kernel)

private def box10541_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram61_right.bind (run row10541Orientation.signs 19 0x8490984090849062927198a097649062927121707430a964a073607372637063a643a0434380))).map Grid.toRows)
private def box10541_9_gram63_run0 : Option (Grid 12) := box10541_9_gram63_run0Rows.map Grid.ofRows
private theorem box10541_9_gram63_run0_eq : (box10541_9_gram61_right.bind (run row10541Orientation.signs 19 0x8490984090849062927198a097649062927121707430a964a073607372637063a643a0434380)) = box10541_9_gram63_run0 := by decide +kernel

private theorem box10541_9_gram63_run : box10541_9_gram61_right.bind (run row10541Orientation.signs 19 0x8490984090849062927198a097649062927121707430a964a073607372637063a643a0434380) = box10541_9_gram63_run0 :=
  box10541_9_gram63_run0_eq

def box10541_9_gram63 : Tree 12 := .close 19 0x8490984090849062927198a097649062927121707430a964a073607372637063a643a0434380
private theorem box10541_9_gram63_checked : box10541_9_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram63_run (by decide +kernel)

def box10541_9_gram61 : Tree 12 := .split 4 0x9084408380439341 3 6 (138420428953118) box10541_9_gram62 box10541_9_gram63
private theorem box10541_9_gram61_checked : box10541_9_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram61_run box10541_9_gram61_left_eq box10541_9_gram61_right_eq box10541_9_gram62_checked box10541_9_gram63_checked

private def box10541_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram60_right.bind (run row10541Orientation.signs 5 0x9384a964a643a0434031))).map Grid.toRows)
private def box10541_9_gram64_run0 : Option (Grid 12) := box10541_9_gram64_run0Rows.map Grid.ofRows
private theorem box10541_9_gram64_run0_eq : (box10541_9_gram60_right.bind (run row10541Orientation.signs 5 0x9384a964a643a0434031)) = box10541_9_gram64_run0 := by decide +kernel

private theorem box10541_9_gram64_run : box10541_9_gram60_right.bind (run row10541Orientation.signs 5 0x9384a964a643a0434031) = box10541_9_gram64_run0 :=
  box10541_9_gram64_run0_eq

private def box10541_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram64_run0 0 0 3 6 (138420428953118) false).map Grid.toRows)
private def box10541_9_gram64_left : Option (Grid 12) := box10541_9_gram64_leftRows.map Grid.ofRows
private theorem box10541_9_gram64_left_eq : splitChild? row10541Orientation.signs box10541_9_gram64_run0 0 0 3 6 (138420428953118) false = box10541_9_gram64_left := by decide +kernel

private def box10541_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram64_run0 0 0 3 6 (138420428953118) true).map Grid.toRows)
private def box10541_9_gram64_right : Option (Grid 12) := box10541_9_gram64_rightRows.map Grid.ofRows
private theorem box10541_9_gram64_right_eq : splitChild? row10541Orientation.signs box10541_9_gram64_run0 0 0 3 6 (138420428953118) true = box10541_9_gram64_right := by decide +kernel

private def box10541_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram64_left.bind (run row10541Orientation.signs 32 0x9062923190319340324021402130429693849084924393629062927198a032402130429697647263426390627432603292713240213042967263426392713240213072634263324042969271217072634263321021707430a07372637063))).map Grid.toRows)
private def box10541_9_gram65_run0 : Option (Grid 12) := box10541_9_gram65_run0Rows.map Grid.ofRows
private theorem box10541_9_gram65_run0_eq : (box10541_9_gram64_left.bind (run row10541Orientation.signs 32 0x9062923190319340324021402130429693849084924393629062927198a032402130429697647263426390627432603292713240213042967263426392713240213072634263324042969271217072634263321021707430a07372637063)) = box10541_9_gram65_run0 := by decide +kernel

private def box10541_9_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram65_run0.bind (run row10541Orientation.signs 15 0x9062923190319340324021402130429693849084924393629062927198a0))).map Grid.toRows)
private def box10541_9_gram65_run32 : Option (Grid 12) := box10541_9_gram65_run32Rows.map Grid.ofRows
private theorem box10541_9_gram65_run32_eq : (box10541_9_gram65_run0.bind (run row10541Orientation.signs 15 0x9062923190319340324021402130429693849084924393629062927198a0)) = box10541_9_gram65_run32 := by decide +kernel

private theorem box10541_9_gram65_run : box10541_9_gram64_left.bind (run row10541Orientation.signs 47 0x9062923190319340324021402130429693849084924393629062927198a032402130429697647263426390627432603292713240213042967263426392713240213072634263324042969271217072634263321021707430a07372637063) = box10541_9_gram65_run32 :=
  run_from_eq row10541Orientation.signs 32 15 0x9062923190319340324021402130429693849084924393629062927198a032402130429697647263426390627432603292713240213042967263426392713240213072634263324042969271217072634263321021707430a07372637063 box10541_9_gram65_run0_eq (box10541_9_gram65_run32_eq)

def box10541_9_gram65 : Tree 12 := .close 47 0x9062923190319340324021402130429693849084924393629062927198a032402130429697647263426390627432603292713240213042967263426392713240213072634263324042969271217072634263321021707430a07372637063
private theorem box10541_9_gram65_checked : box10541_9_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram64_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram65_run (by decide +kernel)

private def box10541_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram64_right.bind (run row10541Orientation.signs 20 0x743074967096603297212170324090847263426398a032404296a073906292712170607372637063))).map Grid.toRows)
private def box10541_9_gram66_run0 : Option (Grid 12) := box10541_9_gram66_run0Rows.map Grid.ofRows
private theorem box10541_9_gram66_run0_eq : (box10541_9_gram64_right.bind (run row10541Orientation.signs 20 0x743074967096603297212170324090847263426398a032404296a073906292712170607372637063)) = box10541_9_gram66_run0 := by decide +kernel

private theorem box10541_9_gram66_run : box10541_9_gram64_right.bind (run row10541Orientation.signs 20 0x743074967096603297212170324090847263426398a032404296a073906292712170607372637063) = box10541_9_gram66_run0 :=
  box10541_9_gram66_run0_eq

def box10541_9_gram66 : Tree 12 := .close 20 0x743074967096603297212170324090847263426398a032404296a073906292712170607372637063
private theorem box10541_9_gram66_checked : box10541_9_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram66_run (by decide +kernel)

def box10541_9_gram64 : Tree 12 := .split 5 0x9384a964a643a0434031 3 6 (138420428953118) box10541_9_gram65 box10541_9_gram66
private theorem box10541_9_gram64_checked : box10541_9_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram64_run box10541_9_gram64_left_eq box10541_9_gram64_right_eq box10541_9_gram65_checked box10541_9_gram66_checked

def box10541_9_gram60 : Tree 12 := .split 3 0x98a4a964a694 3 4 (72164008717866) box10541_9_gram61 box10541_9_gram64
private theorem box10541_9_gram60_checked : box10541_9_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram60_run box10541_9_gram60_left_eq box10541_9_gram60_right_eq box10541_9_gram61_checked box10541_9_gram64_checked

private theorem box10541_9_gram67_run : box10541_9_gram59_right.bind (run row10541Orientation.signs 0 0x0) = box10541_9_gram59_right :=
  run_from_zero row10541Orientation.signs 0 box10541_9_gram59_right

private def box10541_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram59_right 0 0 3 4 (72164008717866) false).map Grid.toRows)
private def box10541_9_gram67_left : Option (Grid 12) := box10541_9_gram67_leftRows.map Grid.ofRows
private theorem box10541_9_gram67_left_eq : splitChild? row10541Orientation.signs box10541_9_gram59_right 0 0 3 4 (72164008717866) false = box10541_9_gram67_left := by decide +kernel

private def box10541_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram59_right 0 0 3 4 (72164008717866) true).map Grid.toRows)
private def box10541_9_gram67_right : Option (Grid 12) := box10541_9_gram67_rightRows.map Grid.ofRows
private theorem box10541_9_gram67_right_eq : splitChild? row10541Orientation.signs box10541_9_gram59_right 0 0 3 4 (72164008717866) true = box10541_9_gram67_right := by decide +kernel

private def box10541_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram67_left.bind (run row10541Orientation.signs 22 0x3190934093769084906298719271976161302130976472638143604343803260743040838043604393414031))).map Grid.toRows)
private def box10541_9_gram68_run0 : Option (Grid 12) := box10541_9_gram68_run0Rows.map Grid.ofRows
private theorem box10541_9_gram68_run0_eq : (box10541_9_gram67_left.bind (run row10541Orientation.signs 22 0x3190934093769084906298719271976161302130976472638143604343803260743040838043604393414031)) = box10541_9_gram68_run0 := by decide +kernel

private theorem box10541_9_gram68_run : box10541_9_gram67_left.bind (run row10541Orientation.signs 22 0x3190934093769084906298719271976161302130976472638143604343803260743040838043604393414031) = box10541_9_gram68_run0 :=
  box10541_9_gram68_run0_eq

def box10541_9_gram68 : Tree 12 := .close 22 0x3190934093769084906298719271976161302130976472638143604343803260743040838043604393414031
private theorem box10541_9_gram68_checked : box10541_9_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram68_run (by decide +kernel)

private def box10541_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram67_right.bind (run row10541Orientation.signs 5 0x97647430814390414031))).map Grid.toRows)
private def box10541_9_gram69_run0 : Option (Grid 12) := box10541_9_gram69_run0Rows.map Grid.ofRows
private theorem box10541_9_gram69_run0_eq : (box10541_9_gram67_right.bind (run row10541Orientation.signs 5 0x97647430814390414031)) = box10541_9_gram69_run0 := by decide +kernel

private theorem box10541_9_gram69_run : box10541_9_gram67_right.bind (run row10541Orientation.signs 5 0x97647430814390414031) = box10541_9_gram69_run0 :=
  box10541_9_gram69_run0_eq

private def box10541_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram69_run0 0 0 3 6 (138420428953118) false).map Grid.toRows)
private def box10541_9_gram69_left : Option (Grid 12) := box10541_9_gram69_leftRows.map Grid.ofRows
private theorem box10541_9_gram69_left_eq : splitChild? row10541Orientation.signs box10541_9_gram69_run0 0 0 3 6 (138420428953118) false = box10541_9_gram69_left := by decide +kernel

private def box10541_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram69_run0 0 0 3 6 (138420428953118) true).map Grid.toRows)
private def box10541_9_gram69_right : Option (Grid 12) := box10541_9_gram69_rightRows.map Grid.ofRows
private theorem box10541_9_gram69_right_eq : splitChild? row10541Orientation.signs box10541_9_gram69_run0 0 0 3 6 (138420428953118) true = box10541_9_gram69_right := by decide +kernel

private def box10541_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram69_left.bind (run row10541Orientation.signs 10 0x9084906298719271976121706130726370636043))).map Grid.toRows)
private def box10541_9_gram70_run0 : Option (Grid 12) := box10541_9_gram70_run0Rows.map Grid.ofRows
private theorem box10541_9_gram70_run0_eq : (box10541_9_gram69_left.bind (run row10541Orientation.signs 10 0x9084906298719271976121706130726370636043)) = box10541_9_gram70_run0 := by decide +kernel

private theorem box10541_9_gram70_run : box10541_9_gram69_left.bind (run row10541Orientation.signs 10 0x9084906298719271976121706130726370636043) = box10541_9_gram70_run0 :=
  box10541_9_gram70_run0_eq

def box10541_9_gram70 : Tree 12 := .close 10 0x9084906298719271976121706130726370636043
private theorem box10541_9_gram70_checked : box10541_9_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram70_run (by decide +kernel)

private def box10541_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram69_right.bind (run row10541Orientation.signs 20 0x93109384908493629062987192719761324061304296609497649062927121707430607372637063))).map Grid.toRows)
private def box10541_9_gram71_run0 : Option (Grid 12) := box10541_9_gram71_run0Rows.map Grid.ofRows
private theorem box10541_9_gram71_run0_eq : (box10541_9_gram69_right.bind (run row10541Orientation.signs 20 0x93109384908493629062987192719761324061304296609497649062927121707430607372637063)) = box10541_9_gram71_run0 := by decide +kernel

private theorem box10541_9_gram71_run : box10541_9_gram69_right.bind (run row10541Orientation.signs 20 0x93109384908493629062987192719761324061304296609497649062927121707430607372637063) = box10541_9_gram71_run0 :=
  box10541_9_gram71_run0_eq

def box10541_9_gram71 : Tree 12 := .close 20 0x93109384908493629062987192719761324061304296609497649062927121707430607372637063
private theorem box10541_9_gram71_checked : box10541_9_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram71_run (by decide +kernel)

def box10541_9_gram69 : Tree 12 := .split 5 0x97647430814390414031 3 6 (138420428953118) box10541_9_gram70 box10541_9_gram71
private theorem box10541_9_gram69_checked : box10541_9_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram69_run box10541_9_gram69_left_eq box10541_9_gram69_right_eq box10541_9_gram70_checked box10541_9_gram71_checked

def box10541_9_gram67 : Tree 12 := .split 0 0x0 3 4 (72164008717866) box10541_9_gram68 box10541_9_gram69
private theorem box10541_9_gram67_checked : box10541_9_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram67_run box10541_9_gram67_left_eq box10541_9_gram67_right_eq box10541_9_gram68_checked box10541_9_gram69_checked

def box10541_9_gram59 : Tree 12 := .split 1 0x7063 4 6 (-161441033371360) box10541_9_gram60 box10541_9_gram67
private theorem box10541_9_gram59_checked : box10541_9_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram59_run box10541_9_gram59_left_eq box10541_9_gram59_right_eq box10541_9_gram60_checked box10541_9_gram67_checked

private def box10541_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram58_right.bind (run row10541Orientation.signs 8 0x32108143213032102130327660737063))).map Grid.toRows)
private def box10541_9_gram72_run0 : Option (Grid 12) := box10541_9_gram72_run0Rows.map Grid.ofRows
private theorem box10541_9_gram72_run0_eq : (box10541_9_gram58_right.bind (run row10541Orientation.signs 8 0x32108143213032102130327660737063)) = box10541_9_gram72_run0 := by decide +kernel

private theorem box10541_9_gram72_run : box10541_9_gram58_right.bind (run row10541Orientation.signs 8 0x32108143213032102130327660737063) = box10541_9_gram72_run0 :=
  box10541_9_gram72_run0_eq

private def box10541_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram72_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box10541_9_gram72_left : Option (Grid 12) := box10541_9_gram72_leftRows.map Grid.ofRows
private theorem box10541_9_gram72_left_eq : splitChild? row10541Orientation.signs box10541_9_gram72_run0 0 0 4 6 (-161441033371360) false = box10541_9_gram72_left := by decide +kernel

private def box10541_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram72_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box10541_9_gram72_right : Option (Grid 12) := box10541_9_gram72_rightRows.map Grid.ofRows
private theorem box10541_9_gram72_right_eq : splitChild? row10541Orientation.signs box10541_9_gram72_run0 0 0 4 6 (-161441033371360) true = box10541_9_gram72_right := by decide +kernel

private def box10541_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram72_left.bind (run row10541Orientation.signs 6 0x824198a46194a9644263a643))).map Grid.toRows)
private def box10541_9_gram73_run0 : Option (Grid 12) := box10541_9_gram73_run0Rows.map Grid.ofRows
private theorem box10541_9_gram73_run0_eq : (box10541_9_gram72_left.bind (run row10541Orientation.signs 6 0x824198a46194a9644263a643)) = box10541_9_gram73_run0 := by decide +kernel

private theorem box10541_9_gram73_run : box10541_9_gram72_left.bind (run row10541Orientation.signs 6 0x824198a46194a9644263a643) = box10541_9_gram73_run0 :=
  box10541_9_gram73_run0_eq

private def box10541_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram73_run0 0 0 3 4 (72215733371969) false).map Grid.toRows)
private def box10541_9_gram73_left : Option (Grid 12) := box10541_9_gram73_leftRows.map Grid.ofRows
private theorem box10541_9_gram73_left_eq : splitChild? row10541Orientation.signs box10541_9_gram73_run0 0 0 3 4 (72215733371969) false = box10541_9_gram73_left := by decide +kernel

private def box10541_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram73_run0 0 0 3 4 (72215733371969) true).map Grid.toRows)
private def box10541_9_gram73_right : Option (Grid 12) := box10541_9_gram73_rightRows.map Grid.ofRows
private theorem box10541_9_gram73_right_eq : splitChild? row10541Orientation.signs box10541_9_gram73_run0 0 0 3 4 (72215733371969) true = box10541_9_gram73_right := by decide +kernel

private def box10541_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram73_left.bind (run row10541Orientation.signs 13 0x72a88231708380314380976487a3743081438043438040838043))).map Grid.toRows)
private def box10541_9_gram74_run0 : Option (Grid 12) := box10541_9_gram74_run0Rows.map Grid.ofRows
private theorem box10541_9_gram74_run0_eq : (box10541_9_gram73_left.bind (run row10541Orientation.signs 13 0x72a88231708380314380976487a3743081438043438040838043)) = box10541_9_gram74_run0 := by decide +kernel

private theorem box10541_9_gram74_run : box10541_9_gram73_left.bind (run row10541Orientation.signs 13 0x72a88231708380314380976487a3743081438043438040838043) = box10541_9_gram74_run0 :=
  box10541_9_gram74_run0_eq

private def box10541_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram74_run0 0 0 3 6 (184461637789600) false).map Grid.toRows)
private def box10541_9_gram74_left : Option (Grid 12) := box10541_9_gram74_leftRows.map Grid.ofRows
private theorem box10541_9_gram74_left_eq : splitChild? row10541Orientation.signs box10541_9_gram74_run0 0 0 3 6 (184461637789600) false = box10541_9_gram74_left := by decide +kernel

private def box10541_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram74_run0 0 0 3 6 (184461637789600) true).map Grid.toRows)
private def box10541_9_gram74_right : Option (Grid 12) := box10541_9_gram74_rightRows.map Grid.ofRows
private theorem box10541_9_gram74_right_eq : splitChild? row10541Orientation.signs box10541_9_gram74_run0 0 0 3 6 (184461637789600) true = box10541_9_gram74_right := by decide +kernel

private def box10541_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram74_left.bind (run row10541Orientation.signs 13 0x7291927197617261217061309764607372637063614343807430))).map Grid.toRows)
private def box10541_9_gram75_run0 : Option (Grid 12) := box10541_9_gram75_run0Rows.map Grid.ofRows
private theorem box10541_9_gram75_run0_eq : (box10541_9_gram74_left.bind (run row10541Orientation.signs 13 0x7291927197617261217061309764607372637063614343807430)) = box10541_9_gram75_run0 := by decide +kernel

private theorem box10541_9_gram75_run : box10541_9_gram74_left.bind (run row10541Orientation.signs 13 0x7291927197617261217061309764607372637063614343807430) = box10541_9_gram75_run0 :=
  box10541_9_gram75_run0_eq

def box10541_9_gram75 : Tree 12 := .close 13 0x7291927197617261217061309764607372637063614343807430
private theorem box10541_9_gram75_checked : box10541_9_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram75_run (by decide +kernel)

private def box10541_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram74_right.bind (run row10541Orientation.signs 6 0x908490629871927197616130))).map Grid.toRows)
private def box10541_9_gram76_run0 : Option (Grid 12) := box10541_9_gram76_run0Rows.map Grid.ofRows
private theorem box10541_9_gram76_run0_eq : (box10541_9_gram74_right.bind (run row10541Orientation.signs 6 0x908490629871927197616130)) = box10541_9_gram76_run0 := by decide +kernel

private theorem box10541_9_gram76_run : box10541_9_gram74_right.bind (run row10541Orientation.signs 6 0x908490629871927197616130) = box10541_9_gram76_run0 :=
  box10541_9_gram76_run0_eq

def box10541_9_gram76 : Tree 12 := .close 6 0x908490629871927197616130
private theorem box10541_9_gram76_checked : box10541_9_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram76_run (by decide +kernel)

def box10541_9_gram74 : Tree 12 := .split 13 0x72a88231708380314380976487a3743081438043438040838043 3 6 (184461637789600) box10541_9_gram75 box10541_9_gram76
private theorem box10541_9_gram74_checked : box10541_9_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram73_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram74_run box10541_9_gram74_left_eq box10541_9_gram74_right_eq box10541_9_gram75_checked box10541_9_gram76_checked

private def box10541_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram73_right.bind (run row10541Orientation.signs 16 0xa9809840a073906292717261217072637063613063a797a69084a643a0434031))).map Grid.toRows)
private def box10541_9_gram77_run0 : Option (Grid 12) := box10541_9_gram77_run0Rows.map Grid.ofRows
private theorem box10541_9_gram77_run0_eq : (box10541_9_gram73_right.bind (run row10541Orientation.signs 16 0xa9809840a073906292717261217072637063613063a797a69084a643a0434031)) = box10541_9_gram77_run0 := by decide +kernel

private theorem box10541_9_gram77_run : box10541_9_gram73_right.bind (run row10541Orientation.signs 16 0xa9809840a073906292717261217072637063613063a797a69084a643a0434031) = box10541_9_gram77_run0 :=
  box10541_9_gram77_run0_eq

def box10541_9_gram77 : Tree 12 := .close 16 0xa9809840a073906292717261217072637063613063a797a69084a643a0434031
private theorem box10541_9_gram77_checked : box10541_9_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram77_run (by decide +kernel)

def box10541_9_gram73 : Tree 12 := .split 6 0x824198a46194a9644263a643 3 4 (72215733371969) box10541_9_gram74 box10541_9_gram77
private theorem box10541_9_gram73_checked : box10541_9_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram73_run box10541_9_gram73_left_eq box10541_9_gram73_right_eq box10541_9_gram74_checked box10541_9_gram77_checked

private theorem box10541_9_gram78_run : box10541_9_gram72_right.bind (run row10541Orientation.signs 0 0x0) = box10541_9_gram72_right :=
  run_from_zero row10541Orientation.signs 0 box10541_9_gram72_right

private def box10541_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram72_right 0 0 3 4 (72215733371969) false).map Grid.toRows)
private def box10541_9_gram78_left : Option (Grid 12) := box10541_9_gram78_leftRows.map Grid.ofRows
private theorem box10541_9_gram78_left_eq : splitChild? row10541Orientation.signs box10541_9_gram72_right 0 0 3 4 (72215733371969) false = box10541_9_gram78_left := by decide +kernel

private def box10541_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram72_right 0 0 3 4 (72215733371969) true).map Grid.toRows)
private def box10541_9_gram78_right : Option (Grid 12) := box10541_9_gram78_rightRows.map Grid.ofRows
private theorem box10541_9_gram78_right_eq : splitChild? row10541Orientation.signs box10541_9_gram72_right 0 0 3 4 (72215733371969) true = box10541_9_gram78_right := by decide +kernel

private def box10541_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram78_left.bind (run row10541Orientation.signs 22 0x926161302130632061326032324021404296927172a897648231873074308143804382414380421040838043))).map Grid.toRows)
private def box10541_9_gram79_run0 : Option (Grid 12) := box10541_9_gram79_run0Rows.map Grid.ofRows
private theorem box10541_9_gram79_run0_eq : (box10541_9_gram78_left.bind (run row10541Orientation.signs 22 0x926161302130632061326032324021404296927172a897648231873074308143804382414380421040838043)) = box10541_9_gram79_run0 := by decide +kernel

private theorem box10541_9_gram79_run : box10541_9_gram78_left.bind (run row10541Orientation.signs 22 0x926161302130632061326032324021404296927172a897648231873074308143804382414380421040838043) = box10541_9_gram79_run0 :=
  box10541_9_gram79_run0_eq

def box10541_9_gram79 : Tree 12 := .close 22 0x926161302130632061326032324021404296927172a897648231873074308143804382414380421040838043
private theorem box10541_9_gram79_checked : box10541_9_gram79.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram79_run (by decide +kernel)

private def box10541_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram78_right.bind (run row10541Orientation.signs 4 0x9764743042104031))).map Grid.toRows)
private def box10541_9_gram80_run0 : Option (Grid 12) := box10541_9_gram80_run0Rows.map Grid.ofRows
private theorem box10541_9_gram80_run0_eq : (box10541_9_gram78_right.bind (run row10541Orientation.signs 4 0x9764743042104031)) = box10541_9_gram80_run0 := by decide +kernel

private theorem box10541_9_gram80_run : box10541_9_gram78_right.bind (run row10541Orientation.signs 4 0x9764743042104031) = box10541_9_gram80_run0 :=
  box10541_9_gram80_run0_eq

private def box10541_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram80_run0 0 0 3 6 (184461637789600) false).map Grid.toRows)
private def box10541_9_gram80_left : Option (Grid 12) := box10541_9_gram80_leftRows.map Grid.ofRows
private theorem box10541_9_gram80_left_eq : splitChild? row10541Orientation.signs box10541_9_gram80_run0 0 0 3 6 (184461637789600) false = box10541_9_gram80_left := by decide +kernel

private def box10541_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram80_run0 0 0 3 6 (184461637789600) true).map Grid.toRows)
private def box10541_9_gram80_right : Option (Grid 12) := box10541_9_gram80_rightRows.map Grid.ofRows
private theorem box10541_9_gram80_right_eq : splitChild? row10541Orientation.signs box10541_9_gram80_run0 0 0 3 6 (184461637789600) true = box10541_9_gram80_right := by decide +kernel

private def box10541_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram80_left.bind (run row10541Orientation.signs 13 0x9721217097407240743074204296726370639062927197616130))).map Grid.toRows)
private def box10541_9_gram81_run0 : Option (Grid 12) := box10541_9_gram81_run0Rows.map Grid.ofRows
private theorem box10541_9_gram81_run0_eq : (box10541_9_gram80_left.bind (run row10541Orientation.signs 13 0x9721217097407240743074204296726370639062927197616130)) = box10541_9_gram81_run0 := by decide +kernel

private theorem box10541_9_gram81_run : box10541_9_gram80_left.bind (run row10541Orientation.signs 13 0x9721217097407240743074204296726370639062927197616130) = box10541_9_gram81_run0 :=
  box10541_9_gram81_run0_eq

def box10541_9_gram81 : Tree 12 := .close 13 0x9721217097407240743074204296726370639062927197616130
private theorem box10541_9_gram81_checked : box10541_9_gram81.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram80_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram81_run (by decide +kernel)

private def box10541_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram80_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073))).map Grid.toRows)
private def box10541_9_gram82_run0 : Option (Grid 12) := box10541_9_gram82_run0Rows.map Grid.ofRows
private theorem box10541_9_gram82_run0_eq : (box10541_9_gram80_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073)) = box10541_9_gram82_run0 := by decide +kernel

private theorem box10541_9_gram82_run : box10541_9_gram80_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073) = box10541_9_gram82_run0 :=
  box10541_9_gram82_run0_eq

def box10541_9_gram82 : Tree 12 := .close 7 0x7291976172616130213032766073
private theorem box10541_9_gram82_checked : box10541_9_gram82.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram80_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram82_run (by decide +kernel)

def box10541_9_gram80 : Tree 12 := .split 4 0x9764743042104031 3 6 (184461637789600) box10541_9_gram81 box10541_9_gram82
private theorem box10541_9_gram80_checked : box10541_9_gram80.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram78_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram80_run box10541_9_gram80_left_eq box10541_9_gram80_right_eq box10541_9_gram81_checked box10541_9_gram82_checked

def box10541_9_gram78 : Tree 12 := .split 0 0x0 3 4 (72215733371969) box10541_9_gram79 box10541_9_gram80
private theorem box10541_9_gram78_checked : box10541_9_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram78_run box10541_9_gram78_left_eq box10541_9_gram78_right_eq box10541_9_gram79_checked box10541_9_gram80_checked

def box10541_9_gram72 : Tree 12 := .split 8 0x32108143213032102130327660737063 4 6 (-161441033371360) box10541_9_gram73 box10541_9_gram78
private theorem box10541_9_gram72_checked : box10541_9_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram72_run box10541_9_gram72_left_eq box10541_9_gram72_right_eq box10541_9_gram73_checked box10541_9_gram78_checked

def box10541_9_gram58 : Tree 12 := .split 5 0x43804031438090414031 3 6 (161441033371359) box10541_9_gram59 box10541_9_gram72
private theorem box10541_9_gram58_checked : box10541_9_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram58_run box10541_9_gram58_left_eq box10541_9_gram58_right_eq box10541_9_gram59_checked box10541_9_gram72_checked

private def box10541_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram57_right.bind (run row10541Orientation.signs 12 0x708380434310403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_9_gram83_run0 : Option (Grid 12) := box10541_9_gram83_run0Rows.map Grid.ofRows
private theorem box10541_9_gram83_run0_eq : (box10541_9_gram57_right.bind (run row10541Orientation.signs 12 0x708380434310403143104031431040314310403143104031)) = box10541_9_gram83_run0 := by decide +kernel

private theorem box10541_9_gram83_run : box10541_9_gram57_right.bind (run row10541Orientation.signs 12 0x708380434310403143104031431040314310403143104031) = box10541_9_gram83_run0 :=
  box10541_9_gram83_run0_eq

private def box10541_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram83_run0 0 0 3 6 (161441033371359) false).map Grid.toRows)
private def box10541_9_gram83_left : Option (Grid 12) := box10541_9_gram83_leftRows.map Grid.ofRows
private theorem box10541_9_gram83_left_eq : splitChild? row10541Orientation.signs box10541_9_gram83_run0 0 0 3 6 (161441033371359) false = box10541_9_gram83_left := by decide +kernel

private def box10541_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram83_run0 0 0 3 6 (161441033371359) true).map Grid.toRows)
private def box10541_9_gram83_right : Option (Grid 12) := box10541_9_gram83_rightRows.map Grid.ofRows
private theorem box10541_9_gram83_right_eq : splitChild? row10541Orientation.signs box10541_9_gram83_run0 0 0 3 6 (161441033371359) true = box10541_9_gram83_right := by decide +kernel

private def box10541_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram83_left.bind (run row10541Orientation.signs 8 0xa0439041403174306073726370638143))).map Grid.toRows)
private def box10541_9_gram84_run0 : Option (Grid 12) := box10541_9_gram84_run0Rows.map Grid.ofRows
private theorem box10541_9_gram84_run0_eq : (box10541_9_gram83_left.bind (run row10541Orientation.signs 8 0xa0439041403174306073726370638143)) = box10541_9_gram84_run0 := by decide +kernel

private theorem box10541_9_gram84_run : box10541_9_gram83_left.bind (run row10541Orientation.signs 8 0xa0439041403174306073726370638143) = box10541_9_gram84_run0 :=
  box10541_9_gram84_run0_eq

private def box10541_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram84_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box10541_9_gram84_left : Option (Grid 12) := box10541_9_gram84_leftRows.map Grid.ofRows
private theorem box10541_9_gram84_left_eq : splitChild? row10541Orientation.signs box10541_9_gram84_run0 0 0 4 6 (-161441033371360) false = box10541_9_gram84_left := by decide +kernel

private def box10541_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram84_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box10541_9_gram84_right : Option (Grid 12) := box10541_9_gram84_rightRows.map Grid.ofRows
private theorem box10541_9_gram84_right_eq : splitChild? row10541Orientation.signs box10541_9_gram84_run0 0 0 4 6 (-161441033371360) true = box10541_9_gram84_right := by decide +kernel

private def box10541_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram84_left.bind (run row10541Orientation.signs 7 0xa39493849764749698a4a964a643))).map Grid.toRows)
private def box10541_9_gram85_run0 : Option (Grid 12) := box10541_9_gram85_run0Rows.map Grid.ofRows
private theorem box10541_9_gram85_run0_eq : (box10541_9_gram84_left.bind (run row10541Orientation.signs 7 0xa39493849764749698a4a964a643)) = box10541_9_gram85_run0 := by decide +kernel

private theorem box10541_9_gram85_run : box10541_9_gram84_left.bind (run row10541Orientation.signs 7 0xa39493849764749698a4a964a643) = box10541_9_gram85_run0 :=
  box10541_9_gram85_run0_eq

private def box10541_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram85_run0 0 0 3 6 (138420428953118) false).map Grid.toRows)
private def box10541_9_gram85_left : Option (Grid 12) := box10541_9_gram85_leftRows.map Grid.ofRows
private theorem box10541_9_gram85_left_eq : splitChild? row10541Orientation.signs box10541_9_gram85_run0 0 0 3 6 (138420428953118) false = box10541_9_gram85_left := by decide +kernel

private def box10541_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram85_run0 0 0 3 6 (138420428953118) true).map Grid.toRows)
private def box10541_9_gram85_right : Option (Grid 12) := box10541_9_gram85_rightRows.map Grid.ofRows
private theorem box10541_9_gram85_right_eq : splitChild? row10541Orientation.signs box10541_9_gram85_run0 0 0 3 6 (138420428953118) true = box10541_9_gram85_right := by decide +kernel

private def box10541_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram85_left.bind (run row10541Orientation.signs 18 0x8490984090849062927198a02140976474a290629271427021707430a073726342637063))).map Grid.toRows)
private def box10541_9_gram86_run0 : Option (Grid 12) := box10541_9_gram86_run0Rows.map Grid.ofRows
private theorem box10541_9_gram86_run0_eq : (box10541_9_gram85_left.bind (run row10541Orientation.signs 18 0x8490984090849062927198a02140976474a290629271427021707430a073726342637063)) = box10541_9_gram86_run0 := by decide +kernel

private theorem box10541_9_gram86_run : box10541_9_gram85_left.bind (run row10541Orientation.signs 18 0x8490984090849062927198a02140976474a290629271427021707430a073726342637063) = box10541_9_gram86_run0 :=
  box10541_9_gram86_run0_eq

def box10541_9_gram86 : Tree 12 := .close 18 0x8490984090849062927198a02140976474a290629271427021707430a073726342637063
private theorem box10541_9_gram86_checked : box10541_9_gram86.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram86_run (by decide +kernel)

private def box10541_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram85_right.bind (run row10541Orientation.signs 9 0x90849062987192719761613097a66073a643))).map Grid.toRows)
private def box10541_9_gram87_run0 : Option (Grid 12) := box10541_9_gram87_run0Rows.map Grid.ofRows
private theorem box10541_9_gram87_run0_eq : (box10541_9_gram85_right.bind (run row10541Orientation.signs 9 0x90849062987192719761613097a66073a643)) = box10541_9_gram87_run0 := by decide +kernel

private theorem box10541_9_gram87_run : box10541_9_gram85_right.bind (run row10541Orientation.signs 9 0x90849062987192719761613097a66073a643) = box10541_9_gram87_run0 :=
  box10541_9_gram87_run0_eq

def box10541_9_gram87 : Tree 12 := .close 9 0x90849062987192719761613097a66073a643
private theorem box10541_9_gram87_checked : box10541_9_gram87.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram87_run (by decide +kernel)

def box10541_9_gram85 : Tree 12 := .split 7 0xa39493849764749698a4a964a643 3 6 (138420428953118) box10541_9_gram86 box10541_9_gram87
private theorem box10541_9_gram85_checked : box10541_9_gram85.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram85_run box10541_9_gram85_left_eq box10541_9_gram85_right_eq box10541_9_gram86_checked box10541_9_gram87_checked

private def box10541_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram84_right.bind (run row10541Orientation.signs 23 0x90629231936021306094938491849084906298719271976132406140214061304296609490849062987192719764))).map Grid.toRows)
private def box10541_9_gram88_run0 : Option (Grid 12) := box10541_9_gram88_run0Rows.map Grid.ofRows
private theorem box10541_9_gram88_run0_eq : (box10541_9_gram84_right.bind (run row10541Orientation.signs 23 0x90629231936021306094938491849084906298719271976132406140214061304296609490849062987192719764)) = box10541_9_gram88_run0 := by decide +kernel

private theorem box10541_9_gram88_run : box10541_9_gram84_right.bind (run row10541Orientation.signs 23 0x90629231936021306094938491849084906298719271976132406140214061304296609490849062987192719764) = box10541_9_gram88_run0 :=
  box10541_9_gram88_run0_eq

def box10541_9_gram88 : Tree 12 := .close 23 0x90629231936021306094938491849084906298719271976132406140214061304296609490849062987192719764
private theorem box10541_9_gram88_checked : box10541_9_gram88.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram88_run (by decide +kernel)

def box10541_9_gram84 : Tree 12 := .split 8 0xa0439041403174306073726370638143 4 6 (-161441033371360) box10541_9_gram85 box10541_9_gram88
private theorem box10541_9_gram84_checked : box10541_9_gram84.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram84_run box10541_9_gram84_left_eq box10541_9_gram84_right_eq box10541_9_gram85_checked box10541_9_gram88_checked

private def box10541_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram83_right.bind (run row10541Orientation.signs 13 0x4320429692717261403121707260614064306130327660737063))).map Grid.toRows)
private def box10541_9_gram89_run0 : Option (Grid 12) := box10541_9_gram89_run0Rows.map Grid.ofRows
private theorem box10541_9_gram89_run0_eq : (box10541_9_gram83_right.bind (run row10541Orientation.signs 13 0x4320429692717261403121707260614064306130327660737063)) = box10541_9_gram89_run0 := by decide +kernel

private theorem box10541_9_gram89_run : box10541_9_gram83_right.bind (run row10541Orientation.signs 13 0x4320429692717261403121707260614064306130327660737063) = box10541_9_gram89_run0 :=
  box10541_9_gram89_run0_eq

def box10541_9_gram89 : Tree 12 := .close 13 0x4320429692717261403121707260614064306130327660737063
private theorem box10541_9_gram89_checked : box10541_9_gram89.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram83_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram89_run (by decide +kernel)

def box10541_9_gram83 : Tree 12 := .split 12 0x708380434310403143104031431040314310403143104031 3 6 (161441033371359) box10541_9_gram84 box10541_9_gram89
private theorem box10541_9_gram83_checked : box10541_9_gram83.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram83_run box10541_9_gram83_left_eq box10541_9_gram83_right_eq box10541_9_gram84_checked box10541_9_gram89_checked

def box10541_9_gram57 : Tree 12 := .split 0 0x0 3 4 (95465928584210) box10541_9_gram58 box10541_9_gram83
private theorem box10541_9_gram57_checked : box10541_9_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram57_run box10541_9_gram57_left_eq box10541_9_gram57_right_eq box10541_9_gram58_checked box10541_9_gram83_checked

private theorem box10541_9_gram90_run : box10541_9_gram56_right.bind (run row10541Orientation.signs 0 0x0) = box10541_9_gram56_right :=
  run_from_zero row10541Orientation.signs 0 box10541_9_gram56_right

private def box10541_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram56_right 0 0 3 4 (95465928584210) false).map Grid.toRows)
private def box10541_9_gram90_left : Option (Grid 12) := box10541_9_gram90_leftRows.map Grid.ofRows
private theorem box10541_9_gram90_left_eq : splitChild? row10541Orientation.signs box10541_9_gram56_right 0 0 3 4 (95465928584210) false = box10541_9_gram90_left := by decide +kernel

private def box10541_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram56_right 0 0 3 4 (95465928584210) true).map Grid.toRows)
private def box10541_9_gram90_right : Option (Grid 12) := box10541_9_gram90_rightRows.map Grid.ofRows
private theorem box10541_9_gram90_right_eq : splitChild? row10541Orientation.signs box10541_9_gram56_right 0 0 3 4 (95465928584210) true = box10541_9_gram90_right := by decide +kernel

private def box10541_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram90_left.bind (run row10541Orientation.signs 12 0x403143804031438081434031438040314380403143804031))).map Grid.toRows)
private def box10541_9_gram91_run0 : Option (Grid 12) := box10541_9_gram91_run0Rows.map Grid.ofRows
private theorem box10541_9_gram91_run0_eq : (box10541_9_gram90_left.bind (run row10541Orientation.signs 12 0x403143804031438081434031438040314380403143804031)) = box10541_9_gram91_run0 := by decide +kernel

private theorem box10541_9_gram91_run : box10541_9_gram90_left.bind (run row10541Orientation.signs 12 0x403143804031438081434031438040314380403143804031) = box10541_9_gram91_run0 :=
  box10541_9_gram91_run0_eq

private def box10541_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram91_run0 0 0 3 6 (161441033371359) false).map Grid.toRows)
private def box10541_9_gram91_left : Option (Grid 12) := box10541_9_gram91_leftRows.map Grid.ofRows
private theorem box10541_9_gram91_left_eq : splitChild? row10541Orientation.signs box10541_9_gram91_run0 0 0 3 6 (161441033371359) false = box10541_9_gram91_left := by decide +kernel

private def box10541_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram91_run0 0 0 3 6 (161441033371359) true).map Grid.toRows)
private def box10541_9_gram91_right : Option (Grid 12) := box10541_9_gram91_rightRows.map Grid.ofRows
private theorem box10541_9_gram91_right_eq : splitChild? row10541Orientation.signs box10541_9_gram91_run0 0 0 3 6 (161441033371359) true = box10541_9_gram91_right := by decide +kernel

private def box10541_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram91_left.bind (run row10541Orientation.signs 31 0x9720971090847263706390629871927197612170634032406130421042969764726370636043927121703260634074306430726370636043326063406043))).map Grid.toRows)
private def box10541_9_gram92_run0 : Option (Grid 12) := box10541_9_gram92_run0Rows.map Grid.ofRows
private theorem box10541_9_gram92_run0_eq : (box10541_9_gram91_left.bind (run row10541Orientation.signs 31 0x9720971090847263706390629871927197612170634032406130421042969764726370636043927121703260634074306430726370636043326063406043)) = box10541_9_gram92_run0 := by decide +kernel

private theorem box10541_9_gram92_run : box10541_9_gram91_left.bind (run row10541Orientation.signs 31 0x9720971090847263706390629871927197612170634032406130421042969764726370636043927121703260634074306430726370636043326063406043) = box10541_9_gram92_run0 :=
  box10541_9_gram92_run0_eq

def box10541_9_gram92 : Tree 12 := .close 31 0x9720971090847263706390629871927197612170634032406130421042969764726370636043927121703260634074306430726370636043326063406043
private theorem box10541_9_gram92_checked : box10541_9_gram92.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram92_run (by decide +kernel)

private def box10541_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram91_right.bind (run row10541Orientation.signs 7 0x2130321072602130327660737063))).map Grid.toRows)
private def box10541_9_gram93_run0 : Option (Grid 12) := box10541_9_gram93_run0Rows.map Grid.ofRows
private theorem box10541_9_gram93_run0_eq : (box10541_9_gram91_right.bind (run row10541Orientation.signs 7 0x2130321072602130327660737063)) = box10541_9_gram93_run0 := by decide +kernel

private theorem box10541_9_gram93_run : box10541_9_gram91_right.bind (run row10541Orientation.signs 7 0x2130321072602130327660737063) = box10541_9_gram93_run0 :=
  box10541_9_gram93_run0_eq

private def box10541_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram93_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box10541_9_gram93_left : Option (Grid 12) := box10541_9_gram93_leftRows.map Grid.ofRows
private theorem box10541_9_gram93_left_eq : splitChild? row10541Orientation.signs box10541_9_gram93_run0 0 0 4 6 (-69358615698396) false = box10541_9_gram93_left := by decide +kernel

private def box10541_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram93_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box10541_9_gram93_right : Option (Grid 12) := box10541_9_gram93_rightRows.map Grid.ofRows
private theorem box10541_9_gram93_right_eq : splitChild? row10541Orientation.signs box10541_9_gram93_run0 0 0 4 6 (-69358615698396) true = box10541_9_gram93_right := by decide +kernel

private def box10541_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram93_left.bind (run row10541Orientation.signs 1 0x4276))).map Grid.toRows)
private def box10541_9_gram94_run0 : Option (Grid 12) := box10541_9_gram94_run0Rows.map Grid.ofRows
private theorem box10541_9_gram94_run0_eq : (box10541_9_gram93_left.bind (run row10541Orientation.signs 1 0x4276)) = box10541_9_gram94_run0 := by decide +kernel

private theorem box10541_9_gram94_run : box10541_9_gram93_left.bind (run row10541Orientation.signs 1 0x4276) = box10541_9_gram94_run0 :=
  box10541_9_gram94_run0_eq

private def box10541_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram94_run0 0 0 3 4 (72215733371969) false).map Grid.toRows)
private def box10541_9_gram94_left : Option (Grid 12) := box10541_9_gram94_leftRows.map Grid.ofRows
private theorem box10541_9_gram94_left_eq : splitChild? row10541Orientation.signs box10541_9_gram94_run0 0 0 3 4 (72215733371969) false = box10541_9_gram94_left := by decide +kernel

private def box10541_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram94_run0 0 0 3 4 (72215733371969) true).map Grid.toRows)
private def box10541_9_gram94_right : Option (Grid 12) := box10541_9_gram94_rightRows.map Grid.ofRows
private theorem box10541_9_gram94_right_eq : splitChild? row10541Orientation.signs box10541_9_gram94_run0 0 0 3 4 (72215733371969) true = box10541_9_gram94_right := by decide +kernel

private def box10541_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram94_left.bind (run row10541Orientation.signs 17 0x43204296327692717261618072608640634061304210408386438143804360434031))).map Grid.toRows)
private def box10541_9_gram95_run0 : Option (Grid 12) := box10541_9_gram95_run0Rows.map Grid.ofRows
private theorem box10541_9_gram95_run0_eq : (box10541_9_gram94_left.bind (run row10541Orientation.signs 17 0x43204296327692717261618072608640634061304210408386438143804360434031)) = box10541_9_gram95_run0 := by decide +kernel

private theorem box10541_9_gram95_run : box10541_9_gram94_left.bind (run row10541Orientation.signs 17 0x43204296327692717261618072608640634061304210408386438143804360434031) = box10541_9_gram95_run0 :=
  box10541_9_gram95_run0_eq

def box10541_9_gram95 : Tree 12 := .close 17 0x43204296327692717261618072608640634061304210408386438143804360434031
private theorem box10541_9_gram95_checked : box10541_9_gram95.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram95_run (by decide +kernel)

private def box10541_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram94_right.bind (run row10541Orientation.signs 31 0x429692717261426061302130642072a8427674a26042823132404230427674a24231324021304276976474a2423132402130824142313240743042104031))).map Grid.toRows)
private def box10541_9_gram96_run0 : Option (Grid 12) := box10541_9_gram96_run0Rows.map Grid.ofRows
private theorem box10541_9_gram96_run0_eq : (box10541_9_gram94_right.bind (run row10541Orientation.signs 31 0x429692717261426061302130642072a8427674a26042823132404230427674a24231324021304276976474a2423132402130824142313240743042104031)) = box10541_9_gram96_run0 := by decide +kernel

private theorem box10541_9_gram96_run : box10541_9_gram94_right.bind (run row10541Orientation.signs 31 0x429692717261426061302130642072a8427674a26042823132404230427674a24231324021304276976474a2423132402130824142313240743042104031) = box10541_9_gram96_run0 :=
  box10541_9_gram96_run0_eq

def box10541_9_gram96 : Tree 12 := .close 31 0x429692717261426061302130642072a8427674a26042823132404230427674a24231324021304276976474a2423132402130824142313240743042104031
private theorem box10541_9_gram96_checked : box10541_9_gram96.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram96_run (by decide +kernel)

def box10541_9_gram94 : Tree 12 := .split 1 0x4276 3 4 (72215733371969) box10541_9_gram95 box10541_9_gram96
private theorem box10541_9_gram94_checked : box10541_9_gram94.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram93_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram94_run box10541_9_gram94_left_eq box10541_9_gram94_right_eq box10541_9_gram95_checked box10541_9_gram96_checked

private def box10541_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram93_right.bind (run row10541Orientation.signs 7 0x3064406360434031436063406043))).map Grid.toRows)
private def box10541_9_gram97_run0 : Option (Grid 12) := box10541_9_gram97_run0Rows.map Grid.ofRows
private theorem box10541_9_gram97_run0_eq : (box10541_9_gram93_right.bind (run row10541Orientation.signs 7 0x3064406360434031436063406043)) = box10541_9_gram97_run0 := by decide +kernel

private theorem box10541_9_gram97_run : box10541_9_gram93_right.bind (run row10541Orientation.signs 7 0x3064406360434031436063406043) = box10541_9_gram97_run0 :=
  box10541_9_gram97_run0_eq

def box10541_9_gram97 : Tree 12 := .close 7 0x3064406360434031436063406043
private theorem box10541_9_gram97_checked : box10541_9_gram97.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram93_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram97_run (by decide +kernel)

def box10541_9_gram93 : Tree 12 := .split 7 0x2130321072602130327660737063 4 6 (-69358615698396) box10541_9_gram94 box10541_9_gram97
private theorem box10541_9_gram93_checked : box10541_9_gram93.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram93_run box10541_9_gram93_left_eq box10541_9_gram93_right_eq box10541_9_gram94_checked box10541_9_gram97_checked

def box10541_9_gram91 : Tree 12 := .split 12 0x403143804031438081434031438040314380403143804031 3 6 (161441033371359) box10541_9_gram92 box10541_9_gram93
private theorem box10541_9_gram91_checked : box10541_9_gram91.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram90_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram91_run box10541_9_gram91_left_eq box10541_9_gram91_right_eq box10541_9_gram92_checked box10541_9_gram93_checked

private def box10541_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram90_right.bind (run row10541Orientation.signs 32 0x6073634070836073804340316340431070836073804363406073403163404310708360738043403163404310708360738043403163404310607370838043403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_9_gram98_run0 : Option (Grid 12) := box10541_9_gram98_run0Rows.map Grid.ofRows
private theorem box10541_9_gram98_run0_eq : (box10541_9_gram90_right.bind (run row10541Orientation.signs 32 0x6073634070836073804340316340431070836073804363406073403163404310708360738043403163404310708360738043403163404310607370838043403143104031431040314310403143104031)) = box10541_9_gram98_run0 := by decide +kernel

private def box10541_9_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram98_run0.bind (run row10541Orientation.signs 8 0x60736340708360738043403163404310))).map Grid.toRows)
private def box10541_9_gram98_run32 : Option (Grid 12) := box10541_9_gram98_run32Rows.map Grid.ofRows
private theorem box10541_9_gram98_run32_eq : (box10541_9_gram98_run0.bind (run row10541Orientation.signs 8 0x60736340708360738043403163404310)) = box10541_9_gram98_run32 := by decide +kernel

private theorem box10541_9_gram98_run : box10541_9_gram90_right.bind (run row10541Orientation.signs 40 0x6073634070836073804340316340431070836073804363406073403163404310708360738043403163404310708360738043403163404310607370838043403143104031431040314310403143104031) = box10541_9_gram98_run32 :=
  run_from_eq row10541Orientation.signs 32 8 0x6073634070836073804340316340431070836073804363406073403163404310708360738043403163404310708360738043403163404310607370838043403143104031431040314310403143104031 box10541_9_gram98_run0_eq (box10541_9_gram98_run32_eq)

private def box10541_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram98_run32 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box10541_9_gram98_left : Option (Grid 12) := box10541_9_gram98_leftRows.map Grid.ofRows
private theorem box10541_9_gram98_left_eq : splitChild? row10541Orientation.signs box10541_9_gram98_run32 0 0 4 6 (-69358615698396) false = box10541_9_gram98_left := by decide +kernel

private def box10541_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram98_run32 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box10541_9_gram98_right : Option (Grid 12) := box10541_9_gram98_rightRows.map Grid.ofRows
private theorem box10541_9_gram98_right_eq : splitChild? row10541Orientation.signs box10541_9_gram98_run32 0 0 4 6 (-69358615698396) true = box10541_9_gram98_right := by decide +kernel

private def box10541_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram98_left.bind (run row10541Orientation.signs 32 0x60736340607363406073634060736340607363406073634060736340607363406073634074304310708360738043403163404310708360738043403163404310708360738043403163404310))).map Grid.toRows)
private def box10541_9_gram99_run0 : Option (Grid 12) := box10541_9_gram99_run0Rows.map Grid.ofRows
private theorem box10541_9_gram99_run0_eq : (box10541_9_gram98_left.bind (run row10541Orientation.signs 32 0x60736340607363406073634060736340607363406073634060736340607363406073634074304310708360738043403163404310708360738043403163404310708360738043403163404310)) = box10541_9_gram99_run0 := by decide +kernel

private def box10541_9_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram99_run0.bind (run row10541Orientation.signs 6 0x607363406073634060736340))).map Grid.toRows)
private def box10541_9_gram99_run32 : Option (Grid 12) := box10541_9_gram99_run32Rows.map Grid.ofRows
private theorem box10541_9_gram99_run32_eq : (box10541_9_gram99_run0.bind (run row10541Orientation.signs 6 0x607363406073634060736340)) = box10541_9_gram99_run32 := by decide +kernel

private theorem box10541_9_gram99_run : box10541_9_gram98_left.bind (run row10541Orientation.signs 38 0x60736340607363406073634060736340607363406073634060736340607363406073634074304310708360738043403163404310708360738043403163404310708360738043403163404310) = box10541_9_gram99_run32 :=
  run_from_eq row10541Orientation.signs 32 6 0x60736340607363406073634060736340607363406073634060736340607363406073634074304310708360738043403163404310708360738043403163404310708360738043403163404310 box10541_9_gram99_run0_eq (box10541_9_gram99_run32_eq)

private def box10541_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram99_run32 0 0 3 6 (169824596383790) false).map Grid.toRows)
private def box10541_9_gram99_left : Option (Grid 12) := box10541_9_gram99_leftRows.map Grid.ofRows
private theorem box10541_9_gram99_left_eq : splitChild? row10541Orientation.signs box10541_9_gram99_run32 0 0 3 6 (169824596383790) false = box10541_9_gram99_left := by decide +kernel

private def box10541_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram99_run32 0 0 3 6 (169824596383790) true).map Grid.toRows)
private def box10541_9_gram99_right : Option (Grid 12) := box10541_9_gram99_rightRows.map Grid.ofRows
private theorem box10541_9_gram99_right_eq : splitChild? row10541Orientation.signs box10541_9_gram99_run32 0 0 3 6 (169824596383790) true = box10541_9_gram99_right := by decide +kernel

private def box10541_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram99_left.bind (run row10541Orientation.signs 3 0x431040636340))).map Grid.toRows)
private def box10541_9_gram100_run0 : Option (Grid 12) := box10541_9_gram100_run0Rows.map Grid.ofRows
private theorem box10541_9_gram100_run0_eq : (box10541_9_gram99_left.bind (run row10541Orientation.signs 3 0x431040636340)) = box10541_9_gram100_run0 := by decide +kernel

private theorem box10541_9_gram100_run : box10541_9_gram99_left.bind (run row10541Orientation.signs 3 0x431040636340) = box10541_9_gram100_run0 :=
  box10541_9_gram100_run0_eq

def box10541_9_gram100 : Tree 12 := .close 3 0x431040636340
private theorem box10541_9_gram100_checked : box10541_9_gram100.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box10541_9_gram100_run (by decide +kernel)

private def box10541_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram99_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063))).map Grid.toRows)
private def box10541_9_gram101_run0 : Option (Grid 12) := box10541_9_gram101_run0Rows.map Grid.ofRows
private theorem box10541_9_gram101_run0_eq : (box10541_9_gram99_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063)) = box10541_9_gram101_run0 := by decide +kernel

private theorem box10541_9_gram101_run : box10541_9_gram99_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063) = box10541_9_gram101_run0 :=
  box10541_9_gram101_run0_eq

def box10541_9_gram101 : Tree 12 := .close 10 0x9761972161702170726061407130706460737063
private theorem box10541_9_gram101_checked : box10541_9_gram101.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram101_run (by decide +kernel)

def box10541_9_gram99 : Tree 12 := .split 38 0x60736340607363406073634060736340607363406073634060736340607363406073634074304310708360738043403163404310708360738043403163404310708360738043403163404310 3 6 (169824596383790) box10541_9_gram100 box10541_9_gram101
private theorem box10541_9_gram99_checked : box10541_9_gram99.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram98_left = true :=
  Tree.checkToFrom_split_eq box10541_9_gram99_run box10541_9_gram99_left_eq box10541_9_gram99_right_eq box10541_9_gram100_checked box10541_9_gram101_checked

private def box10541_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_gram98_right.bind (run row10541Orientation.signs 3 0x406360436340))).map Grid.toRows)
private def box10541_9_gram102_run0 : Option (Grid 12) := box10541_9_gram102_run0Rows.map Grid.ofRows
private theorem box10541_9_gram102_run0_eq : (box10541_9_gram98_right.bind (run row10541Orientation.signs 3 0x406360436340)) = box10541_9_gram102_run0 := by decide +kernel

private theorem box10541_9_gram102_run : box10541_9_gram98_right.bind (run row10541Orientation.signs 3 0x406360436340) = box10541_9_gram102_run0 :=
  box10541_9_gram102_run0_eq

def box10541_9_gram102 : Tree 12 := .close 3 0x406360436340
private theorem box10541_9_gram102_checked : box10541_9_gram102.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box10541_9_gram102_run (by decide +kernel)

def box10541_9_gram98 : Tree 12 := .split 40 0x6073634070836073804340316340431070836073804363406073403163404310708360738043403163404310708360738043403163404310607370838043403143104031431040314310403143104031 4 6 (-69358615698396) box10541_9_gram99 box10541_9_gram102
private theorem box10541_9_gram98_checked : box10541_9_gram98.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram90_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram98_run box10541_9_gram98_left_eq box10541_9_gram98_right_eq box10541_9_gram99_checked box10541_9_gram102_checked

def box10541_9_gram90 : Tree 12 := .split 0 0x0 3 4 (95465928584210) box10541_9_gram91 box10541_9_gram98
private theorem box10541_9_gram90_checked : box10541_9_gram90.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram90_run box10541_9_gram90_left_eq box10541_9_gram90_right_eq box10541_9_gram91_checked box10541_9_gram98_checked

def box10541_9_gram56 : Tree 12 := .split 2 0x43806073 4 6 (-115399824534878) box10541_9_gram57 box10541_9_gram90
theorem box10541_9_gram56_checked : box10541_9_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_9_gram56_run box10541_9_gram56_left_eq box10541_9_gram56_right_eq box10541_9_gram57_checked box10541_9_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
