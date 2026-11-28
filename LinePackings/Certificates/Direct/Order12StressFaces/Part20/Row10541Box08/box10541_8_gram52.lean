module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box08.Bounds

/-! # Gram checks for row 10541 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram0_right.bind (run row10541Orientation.signs 13 0x4031438043104031438043104031438043104031438060734031))).map Grid.toRows)
private def box10541_8_gram52_run0 : Option (Grid 12) := box10541_8_gram52_run0Rows.map Grid.ofRows
private theorem box10541_8_gram52_run0_eq : (box10541_8_gram0_right.bind (run row10541Orientation.signs 13 0x4031438043104031438043104031438043104031438060734031)) = box10541_8_gram52_run0 := by decide +kernel

private theorem box10541_8_gram52_run : box10541_8_gram0_right.bind (run row10541Orientation.signs 13 0x4031438043104031438043104031438043104031438060734031) = box10541_8_gram52_run0 :=
  box10541_8_gram52_run0_eq

private def box10541_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram52_run0 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box10541_8_gram52_left : Option (Grid 12) := box10541_8_gram52_leftRows.map Grid.ofRows
private theorem box10541_8_gram52_left_eq : splitChild? row10541Orientation.signs box10541_8_gram52_run0 0 0 4 6 (-114671920349500) false = box10541_8_gram52_left := by decide +kernel

private def box10541_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram52_run0 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box10541_8_gram52_right : Option (Grid 12) := box10541_8_gram52_rightRows.map Grid.ofRows
private theorem box10541_8_gram52_right_eq : splitChild? row10541Orientation.signs box10541_8_gram52_run0 0 0 4 6 (-114671920349500) true = box10541_8_gram52_right := by decide +kernel

private theorem box10541_8_gram53_run : box10541_8_gram52_left.bind (run row10541Orientation.signs 0 0x0) = box10541_8_gram52_left :=
  run_from_zero row10541Orientation.signs 0 box10541_8_gram52_left

private def box10541_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram52_left 0 0 3 4 (94565613716769) false).map Grid.toRows)
private def box10541_8_gram53_left : Option (Grid 12) := box10541_8_gram53_leftRows.map Grid.ofRows
private theorem box10541_8_gram53_left_eq : splitChild? row10541Orientation.signs box10541_8_gram52_left 0 0 3 4 (94565613716769) false = box10541_8_gram53_left := by decide +kernel

private def box10541_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram52_left 0 0 3 4 (94565613716769) true).map Grid.toRows)
private def box10541_8_gram53_right : Option (Grid 12) := box10541_8_gram53_rightRows.map Grid.ofRows
private theorem box10541_8_gram53_right_eq : splitChild? row10541Orientation.signs box10541_8_gram52_left 0 0 3 4 (94565613716769) true = box10541_8_gram53_right := by decide +kernel

private def box10541_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram53_left.bind (run row10541Orientation.signs 5 0x43804031438090414031))).map Grid.toRows)
private def box10541_8_gram54_run0 : Option (Grid 12) := box10541_8_gram54_run0Rows.map Grid.ofRows
private theorem box10541_8_gram54_run0_eq : (box10541_8_gram53_left.bind (run row10541Orientation.signs 5 0x43804031438090414031)) = box10541_8_gram54_run0 := by decide +kernel

private theorem box10541_8_gram54_run : box10541_8_gram53_left.bind (run row10541Orientation.signs 5 0x43804031438090414031) = box10541_8_gram54_run0 :=
  box10541_8_gram54_run0_eq

private def box10541_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram54_run0 0 0 3 6 (160892363325204) false).map Grid.toRows)
private def box10541_8_gram54_left : Option (Grid 12) := box10541_8_gram54_leftRows.map Grid.ofRows
private theorem box10541_8_gram54_left_eq : splitChild? row10541Orientation.signs box10541_8_gram54_run0 0 0 3 6 (160892363325204) false = box10541_8_gram54_left := by decide +kernel

private def box10541_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram54_run0 0 0 3 6 (160892363325204) true).map Grid.toRows)
private def box10541_8_gram54_right : Option (Grid 12) := box10541_8_gram54_rightRows.map Grid.ofRows
private theorem box10541_8_gram54_right_eq : splitChild? row10541Orientation.signs box10541_8_gram54_run0 0 0 3 6 (160892363325204) true = box10541_8_gram54_right := by decide +kernel

private def box10541_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram54_left.bind (run row10541Orientation.signs 1 0x7063))).map Grid.toRows)
private def box10541_8_gram55_run0 : Option (Grid 12) := box10541_8_gram55_run0Rows.map Grid.ofRows
private theorem box10541_8_gram55_run0_eq : (box10541_8_gram54_left.bind (run row10541Orientation.signs 1 0x7063)) = box10541_8_gram55_run0 := by decide +kernel

private theorem box10541_8_gram55_run : box10541_8_gram54_left.bind (run row10541Orientation.signs 1 0x7063) = box10541_8_gram55_run0 :=
  box10541_8_gram55_run0_eq

private def box10541_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram55_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box10541_8_gram55_left : Option (Grid 12) := box10541_8_gram55_leftRows.map Grid.ofRows
private theorem box10541_8_gram55_left_eq : splitChild? row10541Orientation.signs box10541_8_gram55_run0 0 0 4 6 (-160892363325204) false = box10541_8_gram55_left := by decide +kernel

private def box10541_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram55_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box10541_8_gram55_right : Option (Grid 12) := box10541_8_gram55_rightRows.map Grid.ofRows
private theorem box10541_8_gram55_right_eq : splitChild? row10541Orientation.signs box10541_8_gram55_run0 0 0 4 6 (-160892363325204) true = box10541_8_gram55_right := by decide +kernel

private theorem box10541_8_gram56_run : box10541_8_gram55_left.bind (run row10541Orientation.signs 0 0x0) = box10541_8_gram55_left :=
  run_from_zero row10541Orientation.signs 0 box10541_8_gram55_left

private def box10541_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram55_left 0 0 3 4 (71353858593527) false).map Grid.toRows)
private def box10541_8_gram56_left : Option (Grid 12) := box10541_8_gram56_leftRows.map Grid.ofRows
private theorem box10541_8_gram56_left_eq : splitChild? row10541Orientation.signs box10541_8_gram55_left 0 0 3 4 (71353858593527) false = box10541_8_gram56_left := by decide +kernel

private def box10541_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram55_left 0 0 3 4 (71353858593527) true).map Grid.toRows)
private def box10541_8_gram56_right : Option (Grid 12) := box10541_8_gram56_rightRows.map Grid.ofRows
private theorem box10541_8_gram56_right_eq : splitChild? row10541Orientation.signs box10541_8_gram55_left 0 0 3 4 (71353858593527) true = box10541_8_gram56_right := by decide +kernel

private def box10541_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram56_left.bind (run row10541Orientation.signs 5 0x80434380408380439341))).map Grid.toRows)
private def box10541_8_gram57_run0 : Option (Grid 12) := box10541_8_gram57_run0Rows.map Grid.ofRows
private theorem box10541_8_gram57_run0_eq : (box10541_8_gram56_left.bind (run row10541Orientation.signs 5 0x80434380408380439341)) = box10541_8_gram57_run0 := by decide +kernel

private theorem box10541_8_gram57_run : box10541_8_gram56_left.bind (run row10541Orientation.signs 5 0x80434380408380439341) = box10541_8_gram57_run0 :=
  box10541_8_gram57_run0_eq

private def box10541_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram57_run0 0 0 3 6 (137782141837352) false).map Grid.toRows)
private def box10541_8_gram57_left : Option (Grid 12) := box10541_8_gram57_leftRows.map Grid.ofRows
private theorem box10541_8_gram57_left_eq : splitChild? row10541Orientation.signs box10541_8_gram57_run0 0 0 3 6 (137782141837352) false = box10541_8_gram57_left := by decide +kernel

private def box10541_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram57_run0 0 0 3 6 (137782141837352) true).map Grid.toRows)
private def box10541_8_gram57_right : Option (Grid 12) := box10541_8_gram57_rightRows.map Grid.ofRows
private theorem box10541_8_gram57_right_eq : splitChild? row10541Orientation.signs box10541_8_gram57_run0 0 0 3 6 (137782141837352) true = box10541_8_gram57_right := by decide +kernel

private def box10541_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram57_left.bind (run row10541Orientation.signs 26 0x91309310904393629062603292713240213042967263426392712170324042967263927142103210976421707430726370634380))).map Grid.toRows)
private def box10541_8_gram58_run0 : Option (Grid 12) := box10541_8_gram58_run0Rows.map Grid.ofRows
private theorem box10541_8_gram58_run0_eq : (box10541_8_gram57_left.bind (run row10541Orientation.signs 26 0x91309310904393629062603292713240213042967263426392712170324042967263927142103210976421707430726370634380)) = box10541_8_gram58_run0 := by decide +kernel

private theorem box10541_8_gram58_run : box10541_8_gram57_left.bind (run row10541Orientation.signs 26 0x91309310904393629062603292713240213042967263426392712170324042967263927142103210976421707430726370634380) = box10541_8_gram58_run0 :=
  box10541_8_gram58_run0_eq

def box10541_8_gram58 : Tree 12 := .close 26 0x91309310904393629062603292713240213042967263426392712170324042967263927142103210976421707430726370634380
private theorem box10541_8_gram58_checked : box10541_8_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram58_run (by decide +kernel)

private def box10541_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram57_right.bind (run row10541Orientation.signs 17 0x984090849062927198a097649062927121707430a964a073607372637063a643a043))).map Grid.toRows)
private def box10541_8_gram59_run0 : Option (Grid 12) := box10541_8_gram59_run0Rows.map Grid.ofRows
private theorem box10541_8_gram59_run0_eq : (box10541_8_gram57_right.bind (run row10541Orientation.signs 17 0x984090849062927198a097649062927121707430a964a073607372637063a643a043)) = box10541_8_gram59_run0 := by decide +kernel

private theorem box10541_8_gram59_run : box10541_8_gram57_right.bind (run row10541Orientation.signs 17 0x984090849062927198a097649062927121707430a964a073607372637063a643a043) = box10541_8_gram59_run0 :=
  box10541_8_gram59_run0_eq

def box10541_8_gram59 : Tree 12 := .close 17 0x984090849062927198a097649062927121707430a964a073607372637063a643a043
private theorem box10541_8_gram59_checked : box10541_8_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram59_run (by decide +kernel)

def box10541_8_gram57 : Tree 12 := .split 5 0x80434380408380439341 3 6 (137782141837352) box10541_8_gram58 box10541_8_gram59
private theorem box10541_8_gram57_checked : box10541_8_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram57_run box10541_8_gram57_left_eq box10541_8_gram57_right_eq box10541_8_gram58_checked box10541_8_gram59_checked

private def box10541_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram56_right.bind (run row10541Orientation.signs 3 0x8143a0434031))).map Grid.toRows)
private def box10541_8_gram60_run0 : Option (Grid 12) := box10541_8_gram60_run0Rows.map Grid.ofRows
private theorem box10541_8_gram60_run0_eq : (box10541_8_gram56_right.bind (run row10541Orientation.signs 3 0x8143a0434031)) = box10541_8_gram60_run0 := by decide +kernel

private theorem box10541_8_gram60_run : box10541_8_gram56_right.bind (run row10541Orientation.signs 3 0x8143a0434031) = box10541_8_gram60_run0 :=
  box10541_8_gram60_run0_eq

private def box10541_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram60_run0 0 0 3 6 (137782141837352) false).map Grid.toRows)
private def box10541_8_gram60_left : Option (Grid 12) := box10541_8_gram60_leftRows.map Grid.ofRows
private theorem box10541_8_gram60_left_eq : splitChild? row10541Orientation.signs box10541_8_gram60_run0 0 0 3 6 (137782141837352) false = box10541_8_gram60_left := by decide +kernel

private def box10541_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram60_run0 0 0 3 6 (137782141837352) true).map Grid.toRows)
private def box10541_8_gram60_right : Option (Grid 12) := box10541_8_gram60_rightRows.map Grid.ofRows
private theorem box10541_8_gram60_right_eq : splitChild? row10541Orientation.signs box10541_8_gram60_run0 0 0 3 6 (137782141837352) true = box10541_8_gram60_right := by decide +kernel

private def box10541_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram60_left.bind (run row10541Orientation.signs 32 0x90849062987192719761613097647263743261326032324021304296726342639271324021307263426332404296927121707263426332102170743072637063))).map Grid.toRows)
private def box10541_8_gram61_run0 : Option (Grid 12) := box10541_8_gram61_run0Rows.map Grid.ofRows
private theorem box10541_8_gram61_run0_eq : (box10541_8_gram60_left.bind (run row10541Orientation.signs 32 0x90849062987192719761613097647263743261326032324021304296726342639271324021307263426332404296927121707263426332102170743072637063)) = box10541_8_gram61_run0 := by decide +kernel

private theorem box10541_8_gram61_run : box10541_8_gram60_left.bind (run row10541Orientation.signs 32 0x90849062987192719761613097647263743261326032324021304296726342639271324021307263426332404296927121707263426332102170743072637063) = box10541_8_gram61_run0 :=
  box10541_8_gram61_run0_eq

def box10541_8_gram61 : Tree 12 := .close 32 0x90849062987192719761613097647263743261326032324021304296726342639271324021307263426332404296927121707263426332102170743072637063
private theorem box10541_8_gram61_checked : box10541_8_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram61_run (by decide +kernel)

private def box10541_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram60_right.bind (run row10541Orientation.signs 19 0x8094906292719764726398a03240742042969062927121707430a964a073607372637063a643))).map Grid.toRows)
private def box10541_8_gram62_run0 : Option (Grid 12) := box10541_8_gram62_run0Rows.map Grid.ofRows
private theorem box10541_8_gram62_run0_eq : (box10541_8_gram60_right.bind (run row10541Orientation.signs 19 0x8094906292719764726398a03240742042969062927121707430a964a073607372637063a643)) = box10541_8_gram62_run0 := by decide +kernel

private theorem box10541_8_gram62_run : box10541_8_gram60_right.bind (run row10541Orientation.signs 19 0x8094906292719764726398a03240742042969062927121707430a964a073607372637063a643) = box10541_8_gram62_run0 :=
  box10541_8_gram62_run0_eq

def box10541_8_gram62 : Tree 12 := .close 19 0x8094906292719764726398a03240742042969062927121707430a964a073607372637063a643
private theorem box10541_8_gram62_checked : box10541_8_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram62_run (by decide +kernel)

def box10541_8_gram60 : Tree 12 := .split 3 0x8143a0434031 3 6 (137782141837352) box10541_8_gram61 box10541_8_gram62
private theorem box10541_8_gram60_checked : box10541_8_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram60_run box10541_8_gram60_left_eq box10541_8_gram60_right_eq box10541_8_gram61_checked box10541_8_gram62_checked

def box10541_8_gram56 : Tree 12 := .split 0 0x0 3 4 (71353858593527) box10541_8_gram57 box10541_8_gram60
private theorem box10541_8_gram56_checked : box10541_8_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram56_run box10541_8_gram56_left_eq box10541_8_gram56_right_eq box10541_8_gram57_checked box10541_8_gram60_checked

private def box10541_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram55_right.bind (run row10541Orientation.signs 1 0xa964))).map Grid.toRows)
private def box10541_8_gram63_run0 : Option (Grid 12) := box10541_8_gram63_run0Rows.map Grid.ofRows
private theorem box10541_8_gram63_run0_eq : (box10541_8_gram55_right.bind (run row10541Orientation.signs 1 0xa964)) = box10541_8_gram63_run0 := by decide +kernel

private theorem box10541_8_gram63_run : box10541_8_gram55_right.bind (run row10541Orientation.signs 1 0xa964) = box10541_8_gram63_run0 :=
  box10541_8_gram63_run0_eq

private def box10541_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram63_run0 0 0 3 4 (71353858593527) false).map Grid.toRows)
private def box10541_8_gram63_left : Option (Grid 12) := box10541_8_gram63_leftRows.map Grid.ofRows
private theorem box10541_8_gram63_left_eq : splitChild? row10541Orientation.signs box10541_8_gram63_run0 0 0 3 4 (71353858593527) false = box10541_8_gram63_left := by decide +kernel

private def box10541_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram63_run0 0 0 3 4 (71353858593527) true).map Grid.toRows)
private def box10541_8_gram63_right : Option (Grid 12) := box10541_8_gram63_rightRows.map Grid.ofRows
private theorem box10541_8_gram63_right_eq : splitChild? row10541Orientation.signs box10541_8_gram63_run0 0 0 3 4 (71353858593527) true = box10541_8_gram63_right := by decide +kernel

private def box10541_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram63_left.bind (run row10541Orientation.signs 18 0x809490629871927197616130213097647263814360434380326074304083804360434031))).map Grid.toRows)
private def box10541_8_gram64_run0 : Option (Grid 12) := box10541_8_gram64_run0Rows.map Grid.ofRows
private theorem box10541_8_gram64_run0_eq : (box10541_8_gram63_left.bind (run row10541Orientation.signs 18 0x809490629871927197616130213097647263814360434380326074304083804360434031)) = box10541_8_gram64_run0 := by decide +kernel

private theorem box10541_8_gram64_run : box10541_8_gram63_left.bind (run row10541Orientation.signs 18 0x809490629871927197616130213097647263814360434380326074304083804360434031) = box10541_8_gram64_run0 :=
  box10541_8_gram64_run0_eq

def box10541_8_gram64 : Tree 12 := .close 18 0x809490629871927197616130213097647263814360434380326074304083804360434031
private theorem box10541_8_gram64_checked : box10541_8_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram64_run (by decide +kernel)

private def box10541_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram63_right.bind (run row10541Orientation.signs 6 0x976474308143a04390414031))).map Grid.toRows)
private def box10541_8_gram65_run0 : Option (Grid 12) := box10541_8_gram65_run0Rows.map Grid.ofRows
private theorem box10541_8_gram65_run0_eq : (box10541_8_gram63_right.bind (run row10541Orientation.signs 6 0x976474308143a04390414031)) = box10541_8_gram65_run0 := by decide +kernel

private theorem box10541_8_gram65_run : box10541_8_gram63_right.bind (run row10541Orientation.signs 6 0x976474308143a04390414031) = box10541_8_gram65_run0 :=
  box10541_8_gram65_run0_eq

private def box10541_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram65_run0 0 0 3 6 (137782141837352) false).map Grid.toRows)
private def box10541_8_gram65_left : Option (Grid 12) := box10541_8_gram65_leftRows.map Grid.ofRows
private theorem box10541_8_gram65_left_eq : splitChild? row10541Orientation.signs box10541_8_gram65_run0 0 0 3 6 (137782141837352) false = box10541_8_gram65_left := by decide +kernel

private def box10541_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram65_run0 0 0 3 6 (137782141837352) true).map Grid.toRows)
private def box10541_8_gram65_right : Option (Grid 12) := box10541_8_gram65_rightRows.map Grid.ofRows
private theorem box10541_8_gram65_right_eq : splitChild? row10541Orientation.signs box10541_8_gram65_run0 0 0 3 6 (137782141837352) true = box10541_8_gram65_right := by decide +kernel

private def box10541_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram65_left.bind (run row10541Orientation.signs 8 0x90849062987192719761613072636043))).map Grid.toRows)
private def box10541_8_gram66_run0 : Option (Grid 12) := box10541_8_gram66_run0Rows.map Grid.ofRows
private theorem box10541_8_gram66_run0_eq : (box10541_8_gram65_left.bind (run row10541Orientation.signs 8 0x90849062987192719761613072636043)) = box10541_8_gram66_run0 := by decide +kernel

private theorem box10541_8_gram66_run : box10541_8_gram65_left.bind (run row10541Orientation.signs 8 0x90849062987192719761613072636043) = box10541_8_gram66_run0 :=
  box10541_8_gram66_run0_eq

def box10541_8_gram66 : Tree 12 := .close 8 0x90849062987192719761613072636043
private theorem box10541_8_gram66_checked : box10541_8_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram65_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram66_run (by decide +kernel)

private def box10541_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram65_right.bind (run row10541Orientation.signs 10 0xa890a9809840906292712170a073607372637063))).map Grid.toRows)
private def box10541_8_gram67_run0 : Option (Grid 12) := box10541_8_gram67_run0Rows.map Grid.ofRows
private theorem box10541_8_gram67_run0_eq : (box10541_8_gram65_right.bind (run row10541Orientation.signs 10 0xa890a9809840906292712170a073607372637063)) = box10541_8_gram67_run0 := by decide +kernel

private theorem box10541_8_gram67_run : box10541_8_gram65_right.bind (run row10541Orientation.signs 10 0xa890a9809840906292712170a073607372637063) = box10541_8_gram67_run0 :=
  box10541_8_gram67_run0_eq

def box10541_8_gram67 : Tree 12 := .close 10 0xa890a9809840906292712170a073607372637063
private theorem box10541_8_gram67_checked : box10541_8_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram67_run (by decide +kernel)

def box10541_8_gram65 : Tree 12 := .split 6 0x976474308143a04390414031 3 6 (137782141837352) box10541_8_gram66 box10541_8_gram67
private theorem box10541_8_gram65_checked : box10541_8_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram65_run box10541_8_gram65_left_eq box10541_8_gram65_right_eq box10541_8_gram66_checked box10541_8_gram67_checked

def box10541_8_gram63 : Tree 12 := .split 1 0xa964 3 4 (71353858593527) box10541_8_gram64 box10541_8_gram65
private theorem box10541_8_gram63_checked : box10541_8_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram63_run box10541_8_gram63_left_eq box10541_8_gram63_right_eq box10541_8_gram64_checked box10541_8_gram65_checked

def box10541_8_gram55 : Tree 12 := .split 1 0x7063 4 6 (-160892363325204) box10541_8_gram56 box10541_8_gram63
private theorem box10541_8_gram55_checked : box10541_8_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram55_run box10541_8_gram55_left_eq box10541_8_gram55_right_eq box10541_8_gram56_checked box10541_8_gram63_checked

private def box10541_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram54_right.bind (run row10541Orientation.signs 8 0x21303210213032102130327660737063))).map Grid.toRows)
private def box10541_8_gram68_run0 : Option (Grid 12) := box10541_8_gram68_run0Rows.map Grid.ofRows
private theorem box10541_8_gram68_run0_eq : (box10541_8_gram54_right.bind (run row10541Orientation.signs 8 0x21303210213032102130327660737063)) = box10541_8_gram68_run0 := by decide +kernel

private theorem box10541_8_gram68_run : box10541_8_gram54_right.bind (run row10541Orientation.signs 8 0x21303210213032102130327660737063) = box10541_8_gram68_run0 :=
  box10541_8_gram68_run0_eq

private def box10541_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram68_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box10541_8_gram68_left : Option (Grid 12) := box10541_8_gram68_leftRows.map Grid.ofRows
private theorem box10541_8_gram68_left_eq : splitChild? row10541Orientation.signs box10541_8_gram68_run0 0 0 4 6 (-160892363325204) false = box10541_8_gram68_left := by decide +kernel

private def box10541_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram68_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box10541_8_gram68_right : Option (Grid 12) := box10541_8_gram68_rightRows.map Grid.ofRows
private theorem box10541_8_gram68_right_eq : splitChild? row10541Orientation.signs box10541_8_gram68_run0 0 0 4 6 (-160892363325204) true = box10541_8_gram68_right := by decide +kernel

private def box10541_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram68_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_8_gram69_run0 : Option (Grid 12) := box10541_8_gram69_run0Rows.map Grid.ofRows
private theorem box10541_8_gram69_run0_eq : (box10541_8_gram68_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_8_gram69_run0 := by decide +kernel

private theorem box10541_8_gram69_run : box10541_8_gram68_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_8_gram69_run0 :=
  box10541_8_gram69_run0_eq

private def box10541_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram69_run0 0 0 3 4 (71389205495936) false).map Grid.toRows)
private def box10541_8_gram69_left : Option (Grid 12) := box10541_8_gram69_leftRows.map Grid.ofRows
private theorem box10541_8_gram69_left_eq : splitChild? row10541Orientation.signs box10541_8_gram69_run0 0 0 3 4 (71389205495936) false = box10541_8_gram69_left := by decide +kernel

private def box10541_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram69_run0 0 0 3 4 (71389205495936) true).map Grid.toRows)
private def box10541_8_gram69_right : Option (Grid 12) := box10541_8_gram69_rightRows.map Grid.ofRows
private theorem box10541_8_gram69_right_eq : splitChild? row10541Orientation.signs box10541_8_gram69_run0 0 0 3 4 (71389205495936) true = box10541_8_gram69_right := by decide +kernel

private def box10541_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram69_left.bind (run row10541Orientation.signs 7 0x8031976481437430438040838043))).map Grid.toRows)
private def box10541_8_gram70_run0 : Option (Grid 12) := box10541_8_gram70_run0Rows.map Grid.ofRows
private theorem box10541_8_gram70_run0_eq : (box10541_8_gram69_left.bind (run row10541Orientation.signs 7 0x8031976481437430438040838043)) = box10541_8_gram70_run0 := by decide +kernel

private theorem box10541_8_gram70_run : box10541_8_gram69_left.bind (run row10541Orientation.signs 7 0x8031976481437430438040838043) = box10541_8_gram70_run0 :=
  box10541_8_gram70_run0_eq

private def box10541_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram70_run0 0 0 3 6 (184002584813056) false).map Grid.toRows)
private def box10541_8_gram70_left : Option (Grid 12) := box10541_8_gram70_leftRows.map Grid.ofRows
private theorem box10541_8_gram70_left_eq : splitChild? row10541Orientation.signs box10541_8_gram70_run0 0 0 3 6 (184002584813056) false = box10541_8_gram70_left := by decide +kernel

private def box10541_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram70_run0 0 0 3 6 (184002584813056) true).map Grid.toRows)
private def box10541_8_gram70_right : Option (Grid 12) := box10541_8_gram70_rightRows.map Grid.ofRows
private theorem box10541_8_gram70_right_eq : splitChild? row10541Orientation.signs box10541_8_gram70_run0 0 0 3 6 (184002584813056) true = box10541_8_gram70_right := by decide +kernel

private def box10541_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram70_left.bind (run row10541Orientation.signs 11 0x72919271976172612170613060737263706361434380))).map Grid.toRows)
private def box10541_8_gram71_run0 : Option (Grid 12) := box10541_8_gram71_run0Rows.map Grid.ofRows
private theorem box10541_8_gram71_run0_eq : (box10541_8_gram70_left.bind (run row10541Orientation.signs 11 0x72919271976172612170613060737263706361434380)) = box10541_8_gram71_run0 := by decide +kernel

private theorem box10541_8_gram71_run : box10541_8_gram70_left.bind (run row10541Orientation.signs 11 0x72919271976172612170613060737263706361434380) = box10541_8_gram71_run0 :=
  box10541_8_gram71_run0_eq

def box10541_8_gram71 : Tree 12 := .close 11 0x72919271976172612170613060737263706361434380
private theorem box10541_8_gram71_checked : box10541_8_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram71_run (by decide +kernel)

private def box10541_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram70_right.bind (run row10541Orientation.signs 6 0x908490629871927197616130))).map Grid.toRows)
private def box10541_8_gram72_run0 : Option (Grid 12) := box10541_8_gram72_run0Rows.map Grid.ofRows
private theorem box10541_8_gram72_run0_eq : (box10541_8_gram70_right.bind (run row10541Orientation.signs 6 0x908490629871927197616130)) = box10541_8_gram72_run0 := by decide +kernel

private theorem box10541_8_gram72_run : box10541_8_gram70_right.bind (run row10541Orientation.signs 6 0x908490629871927197616130) = box10541_8_gram72_run0 :=
  box10541_8_gram72_run0_eq

def box10541_8_gram72 : Tree 12 := .close 6 0x908490629871927197616130
private theorem box10541_8_gram72_checked : box10541_8_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram72_run (by decide +kernel)

def box10541_8_gram70 : Tree 12 := .split 7 0x8031976481437430438040838043 3 6 (184002584813056) box10541_8_gram71 box10541_8_gram72
private theorem box10541_8_gram70_checked : box10541_8_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram69_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram70_run box10541_8_gram70_left_eq box10541_8_gram70_right_eq box10541_8_gram71_checked box10541_8_gram72_checked

private def box10541_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram69_right.bind (run row10541Orientation.signs 19 0x426343623240423032104296219692717261427021707430613072634263706363a7a6434031))).map Grid.toRows)
private def box10541_8_gram73_run0 : Option (Grid 12) := box10541_8_gram73_run0Rows.map Grid.ofRows
private theorem box10541_8_gram73_run0_eq : (box10541_8_gram69_right.bind (run row10541Orientation.signs 19 0x426343623240423032104296219692717261427021707430613072634263706363a7a6434031)) = box10541_8_gram73_run0 := by decide +kernel

private theorem box10541_8_gram73_run : box10541_8_gram69_right.bind (run row10541Orientation.signs 19 0x426343623240423032104296219692717261427021707430613072634263706363a7a6434031) = box10541_8_gram73_run0 :=
  box10541_8_gram73_run0_eq

def box10541_8_gram73 : Tree 12 := .close 19 0x426343623240423032104296219692717261427021707430613072634263706363a7a6434031
private theorem box10541_8_gram73_checked : box10541_8_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram73_run (by decide +kernel)

def box10541_8_gram69 : Tree 12 := .split 1 0x6194 3 4 (71389205495936) box10541_8_gram70 box10541_8_gram73
private theorem box10541_8_gram69_checked : box10541_8_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram68_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram69_run box10541_8_gram69_left_eq box10541_8_gram69_right_eq box10541_8_gram70_checked box10541_8_gram73_checked

private theorem box10541_8_gram74_run : box10541_8_gram68_right.bind (run row10541Orientation.signs 0 0x0) = box10541_8_gram68_right :=
  run_from_zero row10541Orientation.signs 0 box10541_8_gram68_right

private def box10541_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram68_right 0 0 3 4 (71389205495936) false).map Grid.toRows)
private def box10541_8_gram74_left : Option (Grid 12) := box10541_8_gram74_leftRows.map Grid.ofRows
private theorem box10541_8_gram74_left_eq : splitChild? row10541Orientation.signs box10541_8_gram68_right 0 0 3 4 (71389205495936) false = box10541_8_gram74_left := by decide +kernel

private def box10541_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram68_right 0 0 3 4 (71389205495936) true).map Grid.toRows)
private def box10541_8_gram74_right : Option (Grid 12) := box10541_8_gram74_rightRows.map Grid.ofRows
private theorem box10541_8_gram74_right_eq : splitChild? row10541Orientation.signs box10541_8_gram68_right 0 0 3 4 (71389205495936) true = box10541_8_gram74_right := by decide +kernel

private def box10541_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram74_left.bind (run row10541Orientation.signs 20 0x4320429640836420432042969271438072a897648231803187307430824143804210408381438043))).map Grid.toRows)
private def box10541_8_gram75_run0 : Option (Grid 12) := box10541_8_gram75_run0Rows.map Grid.ofRows
private theorem box10541_8_gram75_run0_eq : (box10541_8_gram74_left.bind (run row10541Orientation.signs 20 0x4320429640836420432042969271438072a897648231803187307430824143804210408381438043)) = box10541_8_gram75_run0 := by decide +kernel

private theorem box10541_8_gram75_run : box10541_8_gram74_left.bind (run row10541Orientation.signs 20 0x4320429640836420432042969271438072a897648231803187307430824143804210408381438043) = box10541_8_gram75_run0 :=
  box10541_8_gram75_run0_eq

def box10541_8_gram75 : Tree 12 := .close 20 0x4320429640836420432042969271438072a897648231803187307430824143804210408381438043
private theorem box10541_8_gram75_checked : box10541_8_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram75_run (by decide +kernel)

private def box10541_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram74_right.bind (run row10541Orientation.signs 3 0x976474304031))).map Grid.toRows)
private def box10541_8_gram76_run0 : Option (Grid 12) := box10541_8_gram76_run0Rows.map Grid.ofRows
private theorem box10541_8_gram76_run0_eq : (box10541_8_gram74_right.bind (run row10541Orientation.signs 3 0x976474304031)) = box10541_8_gram76_run0 := by decide +kernel

private theorem box10541_8_gram76_run : box10541_8_gram74_right.bind (run row10541Orientation.signs 3 0x976474304031) = box10541_8_gram76_run0 :=
  box10541_8_gram76_run0_eq

private def box10541_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram76_run0 0 0 3 6 (184002584813056) false).map Grid.toRows)
private def box10541_8_gram76_left : Option (Grid 12) := box10541_8_gram76_leftRows.map Grid.ofRows
private theorem box10541_8_gram76_left_eq : splitChild? row10541Orientation.signs box10541_8_gram76_run0 0 0 3 6 (184002584813056) false = box10541_8_gram76_left := by decide +kernel

private def box10541_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram76_run0 0 0 3 6 (184002584813056) true).map Grid.toRows)
private def box10541_8_gram76_right : Option (Grid 12) := box10541_8_gram76_rightRows.map Grid.ofRows
private theorem box10541_8_gram76_right_eq : splitChild? row10541Orientation.signs box10541_8_gram76_run0 0 0 3 6 (184002584813056) true = box10541_8_gram76_right := by decide +kernel

private def box10541_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram76_left.bind (run row10541Orientation.signs 5 0x43204296927197616130))).map Grid.toRows)
private def box10541_8_gram77_run0 : Option (Grid 12) := box10541_8_gram77_run0Rows.map Grid.ofRows
private theorem box10541_8_gram77_run0_eq : (box10541_8_gram76_left.bind (run row10541Orientation.signs 5 0x43204296927197616130)) = box10541_8_gram77_run0 := by decide +kernel

private theorem box10541_8_gram77_run : box10541_8_gram76_left.bind (run row10541Orientation.signs 5 0x43204296927197616130) = box10541_8_gram77_run0 :=
  box10541_8_gram77_run0_eq

def box10541_8_gram77 : Tree 12 := .close 5 0x43204296927197616130
private theorem box10541_8_gram77_checked : box10541_8_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram77_run (by decide +kernel)

private def box10541_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram76_right.bind (run row10541Orientation.signs 8 0x62919271976172616130213032766073))).map Grid.toRows)
private def box10541_8_gram78_run0 : Option (Grid 12) := box10541_8_gram78_run0Rows.map Grid.ofRows
private theorem box10541_8_gram78_run0_eq : (box10541_8_gram76_right.bind (run row10541Orientation.signs 8 0x62919271976172616130213032766073)) = box10541_8_gram78_run0 := by decide +kernel

private theorem box10541_8_gram78_run : box10541_8_gram76_right.bind (run row10541Orientation.signs 8 0x62919271976172616130213032766073) = box10541_8_gram78_run0 :=
  box10541_8_gram78_run0_eq

def box10541_8_gram78 : Tree 12 := .close 8 0x62919271976172616130213032766073
private theorem box10541_8_gram78_checked : box10541_8_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram78_run (by decide +kernel)

def box10541_8_gram76 : Tree 12 := .split 3 0x976474304031 3 6 (184002584813056) box10541_8_gram77 box10541_8_gram78
private theorem box10541_8_gram76_checked : box10541_8_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram74_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram76_run box10541_8_gram76_left_eq box10541_8_gram76_right_eq box10541_8_gram77_checked box10541_8_gram78_checked

def box10541_8_gram74 : Tree 12 := .split 0 0x0 3 4 (71389205495936) box10541_8_gram75 box10541_8_gram76
private theorem box10541_8_gram74_checked : box10541_8_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram68_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram74_run box10541_8_gram74_left_eq box10541_8_gram74_right_eq box10541_8_gram75_checked box10541_8_gram76_checked

def box10541_8_gram68 : Tree 12 := .split 8 0x21303210213032102130327660737063 4 6 (-160892363325204) box10541_8_gram69 box10541_8_gram74
private theorem box10541_8_gram68_checked : box10541_8_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram54_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram68_run box10541_8_gram68_left_eq box10541_8_gram68_right_eq box10541_8_gram69_checked box10541_8_gram74_checked

def box10541_8_gram54 : Tree 12 := .split 5 0x43804031438090414031 3 6 (160892363325204) box10541_8_gram55 box10541_8_gram68
private theorem box10541_8_gram54_checked : box10541_8_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram54_run box10541_8_gram54_left_eq box10541_8_gram54_right_eq box10541_8_gram55_checked box10541_8_gram68_checked

private def box10541_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram53_right.bind (run row10541Orientation.signs 9 0x708380434031431040314310403143104031))).map Grid.toRows)
private def box10541_8_gram79_run0 : Option (Grid 12) := box10541_8_gram79_run0Rows.map Grid.ofRows
private theorem box10541_8_gram79_run0_eq : (box10541_8_gram53_right.bind (run row10541Orientation.signs 9 0x708380434031431040314310403143104031)) = box10541_8_gram79_run0 := by decide +kernel

private theorem box10541_8_gram79_run : box10541_8_gram53_right.bind (run row10541Orientation.signs 9 0x708380434031431040314310403143104031) = box10541_8_gram79_run0 :=
  box10541_8_gram79_run0_eq

private def box10541_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram79_run0 0 0 3 6 (160892363325204) false).map Grid.toRows)
private def box10541_8_gram79_left : Option (Grid 12) := box10541_8_gram79_leftRows.map Grid.ofRows
private theorem box10541_8_gram79_left_eq : splitChild? row10541Orientation.signs box10541_8_gram79_run0 0 0 3 6 (160892363325204) false = box10541_8_gram79_left := by decide +kernel

private def box10541_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram79_run0 0 0 3 6 (160892363325204) true).map Grid.toRows)
private def box10541_8_gram79_right : Option (Grid 12) := box10541_8_gram79_rightRows.map Grid.ofRows
private theorem box10541_8_gram79_right_eq : splitChild? row10541Orientation.signs box10541_8_gram79_run0 0 0 3 6 (160892363325204) true = box10541_8_gram79_right := by decide +kernel

private def box10541_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram79_left.bind (run row10541Orientation.signs 16 0x6130607370838143a04380439041403143104031743043107263706340314310))).map Grid.toRows)
private def box10541_8_gram80_run0 : Option (Grid 12) := box10541_8_gram80_run0Rows.map Grid.ofRows
private theorem box10541_8_gram80_run0_eq : (box10541_8_gram79_left.bind (run row10541Orientation.signs 16 0x6130607370838143a04380439041403143104031743043107263706340314310)) = box10541_8_gram80_run0 := by decide +kernel

private theorem box10541_8_gram80_run : box10541_8_gram79_left.bind (run row10541Orientation.signs 16 0x6130607370838143a04380439041403143104031743043107263706340314310) = box10541_8_gram80_run0 :=
  box10541_8_gram80_run0_eq

private def box10541_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram80_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box10541_8_gram80_left : Option (Grid 12) := box10541_8_gram80_leftRows.map Grid.ofRows
private theorem box10541_8_gram80_left_eq : splitChild? row10541Orientation.signs box10541_8_gram80_run0 0 0 4 6 (-160892363325204) false = box10541_8_gram80_left := by decide +kernel

private def box10541_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram80_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box10541_8_gram80_right : Option (Grid 12) := box10541_8_gram80_rightRows.map Grid.ofRows
private theorem box10541_8_gram80_right_eq : splitChild? row10541Orientation.signs box10541_8_gram80_run0 0 0 4 6 (-160892363325204) true = box10541_8_gram80_right := by decide +kernel

private def box10541_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram80_left.bind (run row10541Orientation.signs 6 0xa394938497647496a964a643))).map Grid.toRows)
private def box10541_8_gram81_run0 : Option (Grid 12) := box10541_8_gram81_run0Rows.map Grid.ofRows
private theorem box10541_8_gram81_run0_eq : (box10541_8_gram80_left.bind (run row10541Orientation.signs 6 0xa394938497647496a964a643)) = box10541_8_gram81_run0 := by decide +kernel

private theorem box10541_8_gram81_run : box10541_8_gram80_left.bind (run row10541Orientation.signs 6 0xa394938497647496a964a643) = box10541_8_gram81_run0 :=
  box10541_8_gram81_run0_eq

private def box10541_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram81_run0 0 0 3 6 (137782141837352) false).map Grid.toRows)
private def box10541_8_gram81_left : Option (Grid 12) := box10541_8_gram81_leftRows.map Grid.ofRows
private theorem box10541_8_gram81_left_eq : splitChild? row10541Orientation.signs box10541_8_gram81_run0 0 0 3 6 (137782141837352) false = box10541_8_gram81_left := by decide +kernel

private def box10541_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram81_run0 0 0 3 6 (137782141837352) true).map Grid.toRows)
private def box10541_8_gram81_right : Option (Grid 12) := box10541_8_gram81_rightRows.map Grid.ofRows
private theorem box10541_8_gram81_right_eq : splitChild? row10541Orientation.signs box10541_8_gram81_run0 0 0 3 6 (137782141837352) true = box10541_8_gram81_right := by decide +kernel

private def box10541_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram81_left.bind (run row10541Orientation.signs 17 0x90849062927198a072404296976474a290629271427021707430a073726342637063))).map Grid.toRows)
private def box10541_8_gram82_run0 : Option (Grid 12) := box10541_8_gram82_run0Rows.map Grid.ofRows
private theorem box10541_8_gram82_run0_eq : (box10541_8_gram81_left.bind (run row10541Orientation.signs 17 0x90849062927198a072404296976474a290629271427021707430a073726342637063)) = box10541_8_gram82_run0 := by decide +kernel

private theorem box10541_8_gram82_run : box10541_8_gram81_left.bind (run row10541Orientation.signs 17 0x90849062927198a072404296976474a290629271427021707430a073726342637063) = box10541_8_gram82_run0 :=
  box10541_8_gram82_run0_eq

def box10541_8_gram82 : Tree 12 := .close 17 0x90849062927198a072404296976474a290629271427021707430a073726342637063
private theorem box10541_8_gram82_checked : box10541_8_gram82.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram81_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram82_run (by decide +kernel)

private def box10541_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram81_right.bind (run row10541Orientation.signs 10 0x90849062987192719761613097a66073a6436143))).map Grid.toRows)
private def box10541_8_gram83_run0 : Option (Grid 12) := box10541_8_gram83_run0Rows.map Grid.ofRows
private theorem box10541_8_gram83_run0_eq : (box10541_8_gram81_right.bind (run row10541Orientation.signs 10 0x90849062987192719761613097a66073a6436143)) = box10541_8_gram83_run0 := by decide +kernel

private theorem box10541_8_gram83_run : box10541_8_gram81_right.bind (run row10541Orientation.signs 10 0x90849062987192719761613097a66073a6436143) = box10541_8_gram83_run0 :=
  box10541_8_gram83_run0_eq

def box10541_8_gram83 : Tree 12 := .close 10 0x90849062987192719761613097a66073a6436143
private theorem box10541_8_gram83_checked : box10541_8_gram83.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram81_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram83_run (by decide +kernel)

def box10541_8_gram81 : Tree 12 := .split 6 0xa394938497647496a964a643 3 6 (137782141837352) box10541_8_gram82 box10541_8_gram83
private theorem box10541_8_gram81_checked : box10541_8_gram81.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram80_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram81_run box10541_8_gram81_left_eq box10541_8_gram81_right_eq box10541_8_gram82_checked box10541_8_gram83_checked

private def box10541_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram80_right.bind (run row10541Orientation.signs 17 0x90629271976172606140214061304296609491849084906298719271976197646140))).map Grid.toRows)
private def box10541_8_gram84_run0 : Option (Grid 12) := box10541_8_gram84_run0Rows.map Grid.ofRows
private theorem box10541_8_gram84_run0_eq : (box10541_8_gram80_right.bind (run row10541Orientation.signs 17 0x90629271976172606140214061304296609491849084906298719271976197646140)) = box10541_8_gram84_run0 := by decide +kernel

private theorem box10541_8_gram84_run : box10541_8_gram80_right.bind (run row10541Orientation.signs 17 0x90629271976172606140214061304296609491849084906298719271976197646140) = box10541_8_gram84_run0 :=
  box10541_8_gram84_run0_eq

def box10541_8_gram84 : Tree 12 := .close 17 0x90629271976172606140214061304296609491849084906298719271976197646140
private theorem box10541_8_gram84_checked : box10541_8_gram84.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram84_run (by decide +kernel)

def box10541_8_gram80 : Tree 12 := .split 16 0x6130607370838143a04380439041403143104031743043107263706340314310 4 6 (-160892363325204) box10541_8_gram81 box10541_8_gram84
private theorem box10541_8_gram80_checked : box10541_8_gram80.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram80_run box10541_8_gram80_left_eq box10541_8_gram80_right_eq box10541_8_gram81_checked box10541_8_gram84_checked

private def box10541_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram79_right.bind (run row10541Orientation.signs 14 0x43204296927172614031217072606140643061304310327660737063))).map Grid.toRows)
private def box10541_8_gram85_run0 : Option (Grid 12) := box10541_8_gram85_run0Rows.map Grid.ofRows
private theorem box10541_8_gram85_run0_eq : (box10541_8_gram79_right.bind (run row10541Orientation.signs 14 0x43204296927172614031217072606140643061304310327660737063)) = box10541_8_gram85_run0 := by decide +kernel

private theorem box10541_8_gram85_run : box10541_8_gram79_right.bind (run row10541Orientation.signs 14 0x43204296927172614031217072606140643061304310327660737063) = box10541_8_gram85_run0 :=
  box10541_8_gram85_run0_eq

def box10541_8_gram85 : Tree 12 := .close 14 0x43204296927172614031217072606140643061304310327660737063
private theorem box10541_8_gram85_checked : box10541_8_gram85.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram85_run (by decide +kernel)

def box10541_8_gram79 : Tree 12 := .split 9 0x708380434031431040314310403143104031 3 6 (160892363325204) box10541_8_gram80 box10541_8_gram85
private theorem box10541_8_gram79_checked : box10541_8_gram79.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram79_run box10541_8_gram79_left_eq box10541_8_gram79_right_eq box10541_8_gram80_checked box10541_8_gram85_checked

def box10541_8_gram53 : Tree 12 := .split 0 0x0 3 4 (94565613716769) box10541_8_gram54 box10541_8_gram79
private theorem box10541_8_gram53_checked : box10541_8_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram53_run box10541_8_gram53_left_eq box10541_8_gram53_right_eq box10541_8_gram54_checked box10541_8_gram79_checked

private def box10541_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram52_right.bind (run row10541Orientation.signs 3 0x403143804310))).map Grid.toRows)
private def box10541_8_gram86_run0 : Option (Grid 12) := box10541_8_gram86_run0Rows.map Grid.ofRows
private theorem box10541_8_gram86_run0_eq : (box10541_8_gram52_right.bind (run row10541Orientation.signs 3 0x403143804310)) = box10541_8_gram86_run0 := by decide +kernel

private theorem box10541_8_gram86_run : box10541_8_gram52_right.bind (run row10541Orientation.signs 3 0x403143804310) = box10541_8_gram86_run0 :=
  box10541_8_gram86_run0_eq

private def box10541_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram86_run0 0 0 3 4 (94565613716769) false).map Grid.toRows)
private def box10541_8_gram86_left : Option (Grid 12) := box10541_8_gram86_leftRows.map Grid.ofRows
private theorem box10541_8_gram86_left_eq : splitChild? row10541Orientation.signs box10541_8_gram86_run0 0 0 3 4 (94565613716769) false = box10541_8_gram86_left := by decide +kernel

private def box10541_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram86_run0 0 0 3 4 (94565613716769) true).map Grid.toRows)
private def box10541_8_gram86_right : Option (Grid 12) := box10541_8_gram86_rightRows.map Grid.ofRows
private theorem box10541_8_gram86_right_eq : splitChild? row10541Orientation.signs box10541_8_gram86_run0 0 0 3 4 (94565613716769) true = box10541_8_gram86_right := by decide +kernel

private def box10541_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram86_left.bind (run row10541Orientation.signs 8 0x40314380803140318143438040314380))).map Grid.toRows)
private def box10541_8_gram87_run0 : Option (Grid 12) := box10541_8_gram87_run0Rows.map Grid.ofRows
private theorem box10541_8_gram87_run0_eq : (box10541_8_gram86_left.bind (run row10541Orientation.signs 8 0x40314380803140318143438040314380)) = box10541_8_gram87_run0 := by decide +kernel

private theorem box10541_8_gram87_run : box10541_8_gram86_left.bind (run row10541Orientation.signs 8 0x40314380803140318143438040314380) = box10541_8_gram87_run0 :=
  box10541_8_gram87_run0_eq

private def box10541_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram87_run0 0 0 3 6 (160892363325204) false).map Grid.toRows)
private def box10541_8_gram87_left : Option (Grid 12) := box10541_8_gram87_leftRows.map Grid.ofRows
private theorem box10541_8_gram87_left_eq : splitChild? row10541Orientation.signs box10541_8_gram87_run0 0 0 3 6 (160892363325204) false = box10541_8_gram87_left := by decide +kernel

private def box10541_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram87_run0 0 0 3 6 (160892363325204) true).map Grid.toRows)
private def box10541_8_gram87_right : Option (Grid 12) := box10541_8_gram87_rightRows.map Grid.ofRows
private theorem box10541_8_gram87_right_eq : splitChild? row10541Orientation.signs box10541_8_gram87_run0 0 0 3 6 (160892363325204) true = box10541_8_gram87_right := by decide +kernel

private def box10541_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram87_left.bind (run row10541Orientation.signs 18 0x809440639062987192719761217063406130976472637063604332606340743064306043))).map Grid.toRows)
private def box10541_8_gram88_run0 : Option (Grid 12) := box10541_8_gram88_run0Rows.map Grid.ofRows
private theorem box10541_8_gram88_run0_eq : (box10541_8_gram87_left.bind (run row10541Orientation.signs 18 0x809440639062987192719761217063406130976472637063604332606340743064306043)) = box10541_8_gram88_run0 := by decide +kernel

private theorem box10541_8_gram88_run : box10541_8_gram87_left.bind (run row10541Orientation.signs 18 0x809440639062987192719761217063406130976472637063604332606340743064306043) = box10541_8_gram88_run0 :=
  box10541_8_gram88_run0_eq

def box10541_8_gram88 : Tree 12 := .close 18 0x809440639062987192719761217063406130976472637063604332606340743064306043
private theorem box10541_8_gram88_checked : box10541_8_gram88.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram88_run (by decide +kernel)

private def box10541_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram87_right.bind (run row10541Orientation.signs 6 0x321072602130327660737063))).map Grid.toRows)
private def box10541_8_gram89_run0 : Option (Grid 12) := box10541_8_gram89_run0Rows.map Grid.ofRows
private theorem box10541_8_gram89_run0_eq : (box10541_8_gram87_right.bind (run row10541Orientation.signs 6 0x321072602130327660737063)) = box10541_8_gram89_run0 := by decide +kernel

private theorem box10541_8_gram89_run : box10541_8_gram87_right.bind (run row10541Orientation.signs 6 0x321072602130327660737063) = box10541_8_gram89_run0 :=
  box10541_8_gram89_run0_eq

private def box10541_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram89_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box10541_8_gram89_left : Option (Grid 12) := box10541_8_gram89_leftRows.map Grid.ofRows
private theorem box10541_8_gram89_left_eq : splitChild? row10541Orientation.signs box10541_8_gram89_run0 0 0 4 6 (-68451477373796) false = box10541_8_gram89_left := by decide +kernel

private def box10541_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram89_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box10541_8_gram89_right : Option (Grid 12) := box10541_8_gram89_rightRows.map Grid.ofRows
private theorem box10541_8_gram89_right_eq : splitChild? row10541Orientation.signs box10541_8_gram89_run0 0 0 4 6 (-68451477373796) true = box10541_8_gram89_right := by decide +kernel

private def box10541_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram89_left.bind (run row10541Orientation.signs 1 0x4276))).map Grid.toRows)
private def box10541_8_gram90_run0 : Option (Grid 12) := box10541_8_gram90_run0Rows.map Grid.ofRows
private theorem box10541_8_gram90_run0_eq : (box10541_8_gram89_left.bind (run row10541Orientation.signs 1 0x4276)) = box10541_8_gram90_run0 := by decide +kernel

private theorem box10541_8_gram90_run : box10541_8_gram89_left.bind (run row10541Orientation.signs 1 0x4276) = box10541_8_gram90_run0 :=
  box10541_8_gram90_run0_eq

private def box10541_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram90_run0 0 0 3 4 (71389205495936) false).map Grid.toRows)
private def box10541_8_gram90_left : Option (Grid 12) := box10541_8_gram90_leftRows.map Grid.ofRows
private theorem box10541_8_gram90_left_eq : splitChild? row10541Orientation.signs box10541_8_gram90_run0 0 0 3 4 (71389205495936) false = box10541_8_gram90_left := by decide +kernel

private def box10541_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_8_gram90_run0 0 0 3 4 (71389205495936) true).map Grid.toRows)
private def box10541_8_gram90_right : Option (Grid 12) := box10541_8_gram90_rightRows.map Grid.ofRows
private theorem box10541_8_gram90_right_eq : splitChild? row10541Orientation.signs box10541_8_gram90_run0 0 0 3 4 (71389205495936) true = box10541_8_gram90_right := by decide +kernel

private def box10541_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram90_left.bind (run row10541Orientation.signs 12 0x432042963276927172617260634061304210408360434031))).map Grid.toRows)
private def box10541_8_gram91_run0 : Option (Grid 12) := box10541_8_gram91_run0Rows.map Grid.ofRows
private theorem box10541_8_gram91_run0_eq : (box10541_8_gram90_left.bind (run row10541Orientation.signs 12 0x432042963276927172617260634061304210408360434031)) = box10541_8_gram91_run0 := by decide +kernel

private theorem box10541_8_gram91_run : box10541_8_gram90_left.bind (run row10541Orientation.signs 12 0x432042963276927172617260634061304210408360434031) = box10541_8_gram91_run0 :=
  box10541_8_gram91_run0_eq

def box10541_8_gram91 : Tree 12 := .close 12 0x432042963276927172617260634061304210408360434031
private theorem box10541_8_gram91_checked : box10541_8_gram91.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box10541_8_gram91_run (by decide +kernel)

private def box10541_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram90_right.bind (run row10541Orientation.signs 24 0x429692717261426061302130642042769764726374a2604232404230427674a242313240213042313240743042104031))).map Grid.toRows)
private def box10541_8_gram92_run0 : Option (Grid 12) := box10541_8_gram92_run0Rows.map Grid.ofRows
private theorem box10541_8_gram92_run0_eq : (box10541_8_gram90_right.bind (run row10541Orientation.signs 24 0x429692717261426061302130642042769764726374a2604232404230427674a242313240213042313240743042104031)) = box10541_8_gram92_run0 := by decide +kernel

private theorem box10541_8_gram92_run : box10541_8_gram90_right.bind (run row10541Orientation.signs 24 0x429692717261426061302130642042769764726374a2604232404230427674a242313240213042313240743042104031) = box10541_8_gram92_run0 :=
  box10541_8_gram92_run0_eq

def box10541_8_gram92 : Tree 12 := .close 24 0x429692717261426061302130642042769764726374a2604232404230427674a242313240213042313240743042104031
private theorem box10541_8_gram92_checked : box10541_8_gram92.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram90_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram92_run (by decide +kernel)

def box10541_8_gram90 : Tree 12 := .split 1 0x4276 3 4 (71389205495936) box10541_8_gram91 box10541_8_gram92
private theorem box10541_8_gram90_checked : box10541_8_gram90.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram89_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram90_run box10541_8_gram90_left_eq box10541_8_gram90_right_eq box10541_8_gram91_checked box10541_8_gram92_checked

private def box10541_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram89_right.bind (run row10541Orientation.signs 5 0x60434031436063406043))).map Grid.toRows)
private def box10541_8_gram93_run0 : Option (Grid 12) := box10541_8_gram93_run0Rows.map Grid.ofRows
private theorem box10541_8_gram93_run0_eq : (box10541_8_gram89_right.bind (run row10541Orientation.signs 5 0x60434031436063406043)) = box10541_8_gram93_run0 := by decide +kernel

private theorem box10541_8_gram93_run : box10541_8_gram89_right.bind (run row10541Orientation.signs 5 0x60434031436063406043) = box10541_8_gram93_run0 :=
  box10541_8_gram93_run0_eq

def box10541_8_gram93 : Tree 12 := .close 5 0x60434031436063406043
private theorem box10541_8_gram93_checked : box10541_8_gram93.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram89_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram93_run (by decide +kernel)

def box10541_8_gram89 : Tree 12 := .split 6 0x321072602130327660737063 4 6 (-68451477373796) box10541_8_gram90 box10541_8_gram93
private theorem box10541_8_gram89_checked : box10541_8_gram89.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram87_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram89_run box10541_8_gram89_left_eq box10541_8_gram89_right_eq box10541_8_gram90_checked box10541_8_gram93_checked

def box10541_8_gram87 : Tree 12 := .split 8 0x40314380803140318143438040314380 3 6 (160892363325204) box10541_8_gram88 box10541_8_gram89
private theorem box10541_8_gram87_checked : box10541_8_gram87.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box10541_8_gram87_run box10541_8_gram87_left_eq box10541_8_gram87_right_eq box10541_8_gram88_checked box10541_8_gram89_checked

private def box10541_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram86_right.bind (run row10541Orientation.signs 32 0x2096609490649062604292719041423132402130642072a842769764607374a28231423140316340324021306420431042766073814374a24231634032407430213070836073a243804342314031634032408230213043107083607380434231403132404310421070838043403143104031431040314310427640317430))).map Grid.toRows)
private def box10541_8_gram94_run0 : Option (Grid 12) := box10541_8_gram94_run0Rows.map Grid.ofRows
private theorem box10541_8_gram94_run0_eq : (box10541_8_gram86_right.bind (run row10541Orientation.signs 32 0x2096609490649062604292719041423132402130642072a842769764607374a28231423140316340324021306420431042766073814374a24231634032407430213070836073a243804342314031634032408230213043107083607380434231403132404310421070838043403143104031431040314310427640317430)) = box10541_8_gram94_run0 := by decide +kernel

private def box10541_8_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_8_gram94_run0.bind (run row10541Orientation.signs 31 0x2096609490649062604292719041423132402130642072a842769764607374a28231423140316340324021306420431042766073814374a2423163403240))).map Grid.toRows)
private def box10541_8_gram94_run32 : Option (Grid 12) := box10541_8_gram94_run32Rows.map Grid.ofRows
private theorem box10541_8_gram94_run32_eq : (box10541_8_gram94_run0.bind (run row10541Orientation.signs 31 0x2096609490649062604292719041423132402130642072a842769764607374a28231423140316340324021306420431042766073814374a2423163403240)) = box10541_8_gram94_run32 := by decide +kernel

private theorem box10541_8_gram94_run : box10541_8_gram86_right.bind (run row10541Orientation.signs 63 0x2096609490649062604292719041423132402130642072a842769764607374a28231423140316340324021306420431042766073814374a24231634032407430213070836073a243804342314031634032408230213043107083607380434231403132404310421070838043403143104031431040314310427640317430) = box10541_8_gram94_run32 :=
  run_from_eq row10541Orientation.signs 32 31 0x2096609490649062604292719041423132402130642072a842769764607374a28231423140316340324021306420431042766073814374a24231634032407430213070836073a243804342314031634032408230213043107083607380434231403132404310421070838043403143104031431040314310427640317430 box10541_8_gram94_run0_eq (box10541_8_gram94_run32_eq)

def box10541_8_gram94 : Tree 12 := .close 63 0x2096609490649062604292719041423132402130642072a842769764607374a28231423140316340324021306420431042766073814374a24231634032407430213070836073a243804342314031634032408230213043107083607380434231403132404310421070838043403143104031431040314310427640317430
private theorem box10541_8_gram94_checked : box10541_8_gram94.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram86_right = true :=
  Tree.checkToFrom_close_eq box10541_8_gram94_run (by decide +kernel)

def box10541_8_gram86 : Tree 12 := .split 3 0x403143804310 3 4 (94565613716769) box10541_8_gram87 box10541_8_gram94
private theorem box10541_8_gram86_checked : box10541_8_gram86.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram86_run box10541_8_gram86_left_eq box10541_8_gram86_right_eq box10541_8_gram87_checked box10541_8_gram94_checked

def box10541_8_gram52 : Tree 12 := .split 13 0x4031438043104031438043104031438043104031438060734031 4 6 (-114671920349500) box10541_8_gram53 box10541_8_gram86
theorem box10541_8_gram52_checked : box10541_8_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_8_gram52_run box10541_8_gram52_left_eq box10541_8_gram52_right_eq box10541_8_gram53_checked box10541_8_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
