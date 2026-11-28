module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.Bounds

/-! # Gram checks for row 26365 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_2_gram46_run : box26365_2_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram0_right

private def box26365_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram0_right 0 0 2 4 (-110917998122334) false).map Grid.toRows)
private def box26365_2_gram46_left : Option (Grid 12) := box26365_2_gram46_leftRows.map Grid.ofRows
private theorem box26365_2_gram46_left_eq : splitChild? row26365Orientation.signs box26365_2_gram0_right 0 0 2 4 (-110917998122334) false = box26365_2_gram46_left := by decide +kernel

private def box26365_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram0_right 0 0 2 4 (-110917998122334) true).map Grid.toRows)
private def box26365_2_gram46_right : Option (Grid 12) := box26365_2_gram46_rightRows.map Grid.ofRows
private theorem box26365_2_gram46_right_eq : splitChild? row26365Orientation.signs box26365_2_gram0_right 0 0 2 4 (-110917998122334) true = box26365_2_gram46_right := by decide +kernel

private def box26365_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram46_left.bind (run row26365Orientation.signs 32 0xa186a16565a1a261a821a186a16565a1a821a16565a1a261a186a16565a1a821a16565a1a261a186a821a16565a1a261a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140))).map Grid.toRows)
private def box26365_2_gram47_run0 : Option (Grid 12) := box26365_2_gram47_run0Rows.map Grid.ofRows
private theorem box26365_2_gram47_run0_eq : (box26365_2_gram46_left.bind (run row26365Orientation.signs 32 0xa186a16565a1a261a821a186a16565a1a821a16565a1a261a186a16565a1a821a16565a1a261a186a821a16565a1a261a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140)) = box26365_2_gram47_run0 := by decide +kernel

private def box26365_2_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram47_run0.bind (run row26365Orientation.signs 9 0xa186a16565a1a261a821a186a16565a1a821))).map Grid.toRows)
private def box26365_2_gram47_run32 : Option (Grid 12) := box26365_2_gram47_run32Rows.map Grid.ofRows
private theorem box26365_2_gram47_run32_eq : (box26365_2_gram47_run0.bind (run row26365Orientation.signs 9 0xa186a16565a1a261a821a186a16565a1a821)) = box26365_2_gram47_run32 := by decide +kernel

private theorem box26365_2_gram47_run : box26365_2_gram46_left.bind (run row26365Orientation.signs 41 0xa186a16565a1a261a821a186a16565a1a821a16565a1a261a186a16565a1a821a16565a1a261a186a821a16565a1a261a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140) = box26365_2_gram47_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0xa186a16565a1a261a821a186a16565a1a821a16565a1a261a186a16565a1a821a16565a1a261a186a821a16565a1a261a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140 box26365_2_gram47_run0_eq (box26365_2_gram47_run32_eq)

private def box26365_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram47_run32 0 0 2 9 (-68206379677274) false).map Grid.toRows)
private def box26365_2_gram47_left : Option (Grid 12) := box26365_2_gram47_leftRows.map Grid.ofRows
private theorem box26365_2_gram47_left_eq : splitChild? row26365Orientation.signs box26365_2_gram47_run32 0 0 2 9 (-68206379677274) false = box26365_2_gram47_left := by decide +kernel

private def box26365_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram47_run32 0 0 2 9 (-68206379677274) true).map Grid.toRows)
private def box26365_2_gram47_right : Option (Grid 12) := box26365_2_gram47_rightRows.map Grid.ofRows
private theorem box26365_2_gram47_right_eq : splitChild? row26365Orientation.signs box26365_2_gram47_run32 0 0 2 9 (-68206379677274) true = box26365_2_gram47_right := by decide +kernel

private def box26365_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram47_left.bind (run row26365Orientation.signs 32 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251a0414231a821964063403210a18621a5a16552936092964265a1a251a8213210a18621a5a165529365a1a251a8213290a18621a5a1655293904265a1a2514231a8213290a18621a5a165904265a1a2514231a821a18621a5a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a8213290))).map Grid.toRows)
private def box26365_2_gram48_run0 : Option (Grid 12) := box26365_2_gram48_run0Rows.map Grid.ofRows
private theorem box26365_2_gram48_run0_eq : (box26365_2_gram47_left.bind (run row26365Orientation.signs 32 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251a0414231a821964063403210a18621a5a16552936092964265a1a251a8213210a18621a5a165529365a1a251a8213290a18621a5a1655293904265a1a2514231a8213290a18621a5a165904265a1a2514231a821a18621a5a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a8213290)) = box26365_2_gram48_run0 := by decide +kernel

private def box26365_2_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram48_run0.bind (run row26365Orientation.signs 32 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251a0414231a821964063403210a18621a5a16552936092964265a1a251a8213210a18621a5a165529365a1a251a8213290a18621a5a1655293904265a1a2514231))).map Grid.toRows)
private def box26365_2_gram48_run32 : Option (Grid 12) := box26365_2_gram48_run32Rows.map Grid.ofRows
private theorem box26365_2_gram48_run32_eq : (box26365_2_gram48_run0.bind (run row26365Orientation.signs 32 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251a0414231a821964063403210a18621a5a16552936092964265a1a251a8213210a18621a5a165529365a1a251a8213290a18621a5a1655293904265a1a2514231)) = box26365_2_gram48_run32 := by decide +kernel

private def box26365_2_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram48_run32.bind (run row26365Orientation.signs 32 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251))).map Grid.toRows)
private def box26365_2_gram48_run64 : Option (Grid 12) := box26365_2_gram48_run64Rows.map Grid.ofRows
private theorem box26365_2_gram48_run64_eq : (box26365_2_gram48_run32.bind (run row26365Orientation.signs 32 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251)) = box26365_2_gram48_run64 := by decide +kernel

private def box26365_2_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram48_run64.bind (run row26365Orientation.signs 2 0x74212130))).map Grid.toRows)
private def box26365_2_gram48_run96 : Option (Grid 12) := box26365_2_gram48_run96Rows.map Grid.ofRows
private theorem box26365_2_gram48_run96_eq : (box26365_2_gram48_run64.bind (run row26365Orientation.signs 2 0x74212130)) = box26365_2_gram48_run96 := by decide +kernel

private theorem box26365_2_gram48_run : box26365_2_gram47_left.bind (run row26365Orientation.signs 98 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251a0414231a821964063403210a18621a5a16552936092964265a1a251a8213210a18621a5a165529365a1a251a8213290a18621a5a1655293904265a1a2514231a8213290a18621a5a165904265a1a2514231a821a18621a5a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a8213290) = box26365_2_gram48_run96 :=
  run_from_eq row26365Orientation.signs 32 66 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251a0414231a821964063403210a18621a5a16552936092964265a1a251a8213210a18621a5a165529365a1a251a8213290a18621a5a1655293904265a1a2514231a8213290a18621a5a165904265a1a2514231a821a18621a5a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a8213290 box26365_2_gram48_run0_eq (run_from_eq row26365Orientation.signs 32 34 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251a0414231a821964063403210a18621a5a16552936092964265a1a251a8213210a18621a5a165529365a1a251a8213290a18621a5a1655293904265a1a2514231 box26365_2_gram48_run32_eq (run_from_eq row26365Orientation.signs 32 2 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251 box26365_2_gram48_run64_eq (box26365_2_gram48_run96_eq)))

def box26365_2_gram48 : Tree 12 := .close 98 0x74212130742071204210321074a9709621a55293a953769274926092a962a76296429042a2514231a32153219640a3103210a386a18621a552936392609296428132a251a0414231a821964063403210a18621a5a16552936092964265a1a251a8213210a18621a5a165529365a1a251a8213290a18621a5a1655293904265a1a2514231a8213290a18621a5a165904265a1a2514231a821a18621a5a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a8213290
private theorem box26365_2_gram48_checked : box26365_2_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram48_run (by decide +kernel)

private def box26365_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram47_right.bind (run row26365Orientation.signs 20 0x21a6a296a18661a56593a293a362a951329096409340634091406310a38663926092964290424290))).map Grid.toRows)
private def box26365_2_gram49_run0 : Option (Grid 12) := box26365_2_gram49_run0Rows.map Grid.ofRows
private theorem box26365_2_gram49_run0_eq : (box26365_2_gram47_right.bind (run row26365Orientation.signs 20 0x21a6a296a18661a56593a293a362a951329096409340634091406310a38663926092964290424290)) = box26365_2_gram49_run0 := by decide +kernel

private theorem box26365_2_gram49_run : box26365_2_gram47_right.bind (run row26365Orientation.signs 20 0x21a6a296a18661a56593a293a362a951329096409340634091406310a38663926092964290424290) = box26365_2_gram49_run0 :=
  box26365_2_gram49_run0_eq

def box26365_2_gram49 : Tree 12 := .close 20 0x21a6a296a18661a56593a293a362a951329096409340634091406310a38663926092964290424290
private theorem box26365_2_gram49_checked : box26365_2_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram49_run (by decide +kernel)

def box26365_2_gram47 : Tree 12 := .split 41 0xa186a16565a1a261a821a186a16565a1a821a16565a1a261a186a16565a1a821a16565a1a261a186a821a16565a1a261a186a16565a1a821a16565a1a261a186a8219240a165904190429132423132402140 2 9 (-68206379677274) box26365_2_gram48 box26365_2_gram49
private theorem box26365_2_gram47_checked : box26365_2_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram46_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram47_run box26365_2_gram47_left_eq box26365_2_gram47_right_eq box26365_2_gram48_checked box26365_2_gram49_checked

private def box26365_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram46_right.bind (run row26365Orientation.signs 5 0xa186a165a84232808462))).map Grid.toRows)
private def box26365_2_gram50_run0 : Option (Grid 12) := box26365_2_gram50_run0Rows.map Grid.ofRows
private theorem box26365_2_gram50_run0_eq : (box26365_2_gram46_right.bind (run row26365Orientation.signs 5 0xa186a165a84232808462)) = box26365_2_gram50_run0 := by decide +kernel

private theorem box26365_2_gram50_run : box26365_2_gram46_right.bind (run row26365Orientation.signs 5 0xa186a165a84232808462) = box26365_2_gram50_run0 :=
  box26365_2_gram50_run0_eq

private def box26365_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram50_run0 0 0 2 9 (-63039195157743) false).map Grid.toRows)
private def box26365_2_gram50_left : Option (Grid 12) := box26365_2_gram50_leftRows.map Grid.ofRows
private theorem box26365_2_gram50_left_eq : splitChild? row26365Orientation.signs box26365_2_gram50_run0 0 0 2 9 (-63039195157743) false = box26365_2_gram50_left := by decide +kernel

private def box26365_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram50_run0 0 0 2 9 (-63039195157743) true).map Grid.toRows)
private def box26365_2_gram50_right : Option (Grid 12) := box26365_2_gram50_rightRows.map Grid.ofRows
private theorem box26365_2_gram50_right_eq : splitChild? row26365Orientation.signs box26365_2_gram50_run0 0 0 2 9 (-63039195157743) true = box26365_2_gram50_right := by decide +kernel

private theorem box26365_2_gram51_run : box26365_2_gram50_left.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram50_left :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram50_left

private def box26365_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram50_left 0 0 2 4 (-65701857739637) false).map Grid.toRows)
private def box26365_2_gram51_left : Option (Grid 12) := box26365_2_gram51_leftRows.map Grid.ofRows
private theorem box26365_2_gram51_left_eq : splitChild? row26365Orientation.signs box26365_2_gram50_left 0 0 2 4 (-65701857739637) false = box26365_2_gram51_left := by decide +kernel

private def box26365_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram50_left 0 0 2 4 (-65701857739637) true).map Grid.toRows)
private def box26365_2_gram51_right : Option (Grid 12) := box26365_2_gram51_rightRows.map Grid.ofRows
private theorem box26365_2_gram51_right_eq : splitChild? row26365Orientation.signs box26365_2_gram50_left 0 0 2 4 (-65701857739637) true = box26365_2_gram51_right := by decide +kernel

private def box26365_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram51_left.bind (run row26365Orientation.signs 6 0x906221609640609296429042))).map Grid.toRows)
private def box26365_2_gram52_run0 : Option (Grid 12) := box26365_2_gram52_run0Rows.map Grid.ofRows
private theorem box26365_2_gram52_run0_eq : (box26365_2_gram51_left.bind (run row26365Orientation.signs 6 0x906221609640609296429042)) = box26365_2_gram52_run0 := by decide +kernel

private theorem box26365_2_gram52_run : box26365_2_gram51_left.bind (run row26365Orientation.signs 6 0x906221609640609296429042) = box26365_2_gram52_run0 :=
  box26365_2_gram52_run0_eq

private def box26365_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram52_run0 0 0 2 9 (-86682027774671) false).map Grid.toRows)
private def box26365_2_gram52_left : Option (Grid 12) := box26365_2_gram52_leftRows.map Grid.ofRows
private theorem box26365_2_gram52_left_eq : splitChild? row26365Orientation.signs box26365_2_gram52_run0 0 0 2 9 (-86682027774671) false = box26365_2_gram52_left := by decide +kernel

private def box26365_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram52_run0 0 0 2 9 (-86682027774671) true).map Grid.toRows)
private def box26365_2_gram52_right : Option (Grid 12) := box26365_2_gram52_rightRows.map Grid.ofRows
private theorem box26365_2_gram52_right_eq : splitChild? row26365Orientation.signs box26365_2_gram52_run0 0 0 2 9 (-86682027774671) true = box26365_2_gram52_right := by decide +kernel

private def box26365_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram52_left.bind (run row26365Orientation.signs 9 0x924090727096706476927492609296429042))).map Grid.toRows)
private def box26365_2_gram53_run0 : Option (Grid 12) := box26365_2_gram53_run0Rows.map Grid.ofRows
private theorem box26365_2_gram53_run0_eq : (box26365_2_gram52_left.bind (run row26365Orientation.signs 9 0x924090727096706476927492609296429042)) = box26365_2_gram53_run0 := by decide +kernel

private theorem box26365_2_gram53_run : box26365_2_gram52_left.bind (run row26365Orientation.signs 9 0x924090727096706476927492609296429042) = box26365_2_gram53_run0 :=
  box26365_2_gram53_run0_eq

def box26365_2_gram53 : Tree 12 := .close 9 0x924090727096706476927492609296429042
private theorem box26365_2_gram53_checked : box26365_2_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram53_run (by decide +kernel)

private def box26365_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram52_right.bind (run row26365Orientation.signs 20 0xa15252a1a25121402130a186529381432143a8428432324061403210219460929062964291323290))).map Grid.toRows)
private def box26365_2_gram54_run0 : Option (Grid 12) := box26365_2_gram54_run0Rows.map Grid.ofRows
private theorem box26365_2_gram54_run0_eq : (box26365_2_gram52_right.bind (run row26365Orientation.signs 20 0xa15252a1a25121402130a186529381432143a8428432324061403210219460929062964291323290)) = box26365_2_gram54_run0 := by decide +kernel

private theorem box26365_2_gram54_run : box26365_2_gram52_right.bind (run row26365Orientation.signs 20 0xa15252a1a25121402130a186529381432143a8428432324061403210219460929062964291323290) = box26365_2_gram54_run0 :=
  box26365_2_gram54_run0_eq

def box26365_2_gram54 : Tree 12 := .close 20 0xa15252a1a25121402130a186529381432143a8428432324061403210219460929062964291323290
private theorem box26365_2_gram54_checked : box26365_2_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram52_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram54_run (by decide +kernel)

def box26365_2_gram52 : Tree 12 := .split 6 0x906221609640609296429042 2 9 (-86682027774671) box26365_2_gram53 box26365_2_gram54
private theorem box26365_2_gram52_checked : box26365_2_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram52_run box26365_2_gram52_left_eq box26365_2_gram52_right_eq box26365_2_gram53_checked box26365_2_gram54_checked

private def box26365_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram51_right.bind (run row26365Orientation.signs 5 0x84208410804384628042))).map Grid.toRows)
private def box26365_2_gram55_run0 : Option (Grid 12) := box26365_2_gram55_run0Rows.map Grid.ofRows
private theorem box26365_2_gram55_run0_eq : (box26365_2_gram51_right.bind (run row26365Orientation.signs 5 0x84208410804384628042)) = box26365_2_gram55_run0 := by decide +kernel

private theorem box26365_2_gram55_run : box26365_2_gram51_right.bind (run row26365Orientation.signs 5 0x84208410804384628042) = box26365_2_gram55_run0 :=
  box26365_2_gram55_run0_eq

def box26365_2_gram55 : Tree 12 := .close 5 0x84208410804384628042
private theorem box26365_2_gram55_checked : box26365_2_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram55_run (by decide +kernel)

def box26365_2_gram51 : Tree 12 := .split 0 0x0 2 4 (-65701857739637) box26365_2_gram52 box26365_2_gram55
private theorem box26365_2_gram51_checked : box26365_2_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram51_run box26365_2_gram51_left_eq box26365_2_gram51_right_eq box26365_2_gram52_checked box26365_2_gram55_checked

private def box26365_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram50_right.bind (run row26365Orientation.signs 26 0x21a55293a25132402140213042103210a18621945293a84284329132a25142313240213021948493529398329132329098729062))).map Grid.toRows)
private def box26365_2_gram56_run0 : Option (Grid 12) := box26365_2_gram56_run0Rows.map Grid.ofRows
private theorem box26365_2_gram56_run0_eq : (box26365_2_gram50_right.bind (run row26365Orientation.signs 26 0x21a55293a25132402140213042103210a18621945293a84284329132a25142313240213021948493529398329132329098729062)) = box26365_2_gram56_run0 := by decide +kernel

private theorem box26365_2_gram56_run : box26365_2_gram50_right.bind (run row26365Orientation.signs 26 0x21a55293a25132402140213042103210a18621945293a84284329132a25142313240213021948493529398329132329098729062) = box26365_2_gram56_run0 :=
  box26365_2_gram56_run0_eq

def box26365_2_gram56 : Tree 12 := .close 26 0x21a55293a25132402140213042103210a18621945293a84284329132a25142313240213021948493529398329132329098729062
private theorem box26365_2_gram56_checked : box26365_2_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram56_run (by decide +kernel)

def box26365_2_gram50 : Tree 12 := .split 5 0xa186a165a84232808462 2 9 (-63039195157743) box26365_2_gram51 box26365_2_gram56
private theorem box26365_2_gram50_checked : box26365_2_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram46_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram50_run box26365_2_gram50_left_eq box26365_2_gram50_right_eq box26365_2_gram51_checked box26365_2_gram56_checked

def box26365_2_gram46 : Tree 12 := .split 0 0x0 2 4 (-110917998122334) box26365_2_gram47 box26365_2_gram50
theorem box26365_2_gram46_checked : box26365_2_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram46_run box26365_2_gram46_left_eq box26365_2_gram46_right_eq box26365_2_gram47_checked box26365_2_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
