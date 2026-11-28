module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box17629_9_start : Option (Grid 12) := box17629_9_startRows.map Grid.ofRows
private theorem box17629_9_start_eq : (some (angleStart row17629Pattern row17629Cuts (207851678114774, 208221114021707))) = box17629_9_start := by decide +kernel

private def box17629_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_start.bind (run row17629Orientation.signs 14 0x324040314321324043214320321021644062745242b5427561b476b2))).map Grid.toRows)
private def box17629_9_gram0_run0 : Option (Grid 12) := box17629_9_gram0_run0Rows.map Grid.ofRows
private theorem box17629_9_gram0_run0_eq : (box17629_9_start.bind (run row17629Orientation.signs 14 0x324040314321324043214320321021644062745242b5427561b476b2)) = box17629_9_gram0_run0 := by decide +kernel

private theorem box17629_9_gram0_run : box17629_9_start.bind (run row17629Orientation.signs 14 0x324040314321324043214320321021644062745242b5427561b476b2) = box17629_9_gram0_run0 :=
  box17629_9_gram0_run0_eq

private def box17629_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram0_run0 0 0 4 7 (-124655921413121) false).map Grid.toRows)
private def box17629_9_gram0_left : Option (Grid 12) := box17629_9_gram0_leftRows.map Grid.ofRows
private theorem box17629_9_gram0_left_eq : splitChild? row17629Orientation.signs box17629_9_gram0_run0 0 0 4 7 (-124655921413121) false = box17629_9_gram0_left := by decide +kernel

private def box17629_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram0_run0 0 0 4 7 (-124655921413121) true).map Grid.toRows)
private def box17629_9_gram0_right : Option (Grid 12) := box17629_9_gram0_rightRows.map Grid.ofRows
private theorem box17629_9_gram0_right_eq : splitChild? row17629Orientation.signs box17629_9_gram0_run0 0 0 4 7 (-124655921413121) true = box17629_9_gram0_right := by decide +kernel

private def box17629_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram0_left.bind (run row17629Orientation.signs 9 0xb34263426142432121303240403143212130))).map Grid.toRows)
private def box17629_9_gram1_run0 : Option (Grid 12) := box17629_9_gram1_run0Rows.map Grid.ofRows
private theorem box17629_9_gram1_run0_eq : (box17629_9_gram0_left.bind (run row17629Orientation.signs 9 0xb34263426142432121303240403143212130)) = box17629_9_gram1_run0 := by decide +kernel

private theorem box17629_9_gram1_run : box17629_9_gram0_left.bind (run row17629Orientation.signs 9 0xb34263426142432121303240403143212130) = box17629_9_gram1_run0 :=
  box17629_9_gram1_run0_eq

private def box17629_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram1_run0 0 0 4 7 (-157300584929940) false).map Grid.toRows)
private def box17629_9_gram1_left : Option (Grid 12) := box17629_9_gram1_leftRows.map Grid.ofRows
private theorem box17629_9_gram1_left_eq : splitChild? row17629Orientation.signs box17629_9_gram1_run0 0 0 4 7 (-157300584929940) false = box17629_9_gram1_left := by decide +kernel

private def box17629_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram1_run0 0 0 4 7 (-157300584929940) true).map Grid.toRows)
private def box17629_9_gram1_right : Option (Grid 12) := box17629_9_gram1_rightRows.map Grid.ofRows
private theorem box17629_9_gram1_right_eq : splitChild? row17629Orientation.signs box17629_9_gram1_run0 0 0 4 7 (-157300584929940) true = box17629_9_gram1_right := by decide +kernel

private def box17629_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram1_left.bind (run row17629Orientation.signs 20 0xa1b782b4843240314321213032404031b76571a497a58475a1b4b7a4ba7471647452b74276427542))).map Grid.toRows)
private def box17629_9_gram2_run0 : Option (Grid 12) := box17629_9_gram2_run0Rows.map Grid.ofRows
private theorem box17629_9_gram2_run0_eq : (box17629_9_gram1_left.bind (run row17629Orientation.signs 20 0xa1b782b4843240314321213032404031b76571a497a58475a1b4b7a4ba7471647452b74276427542)) = box17629_9_gram2_run0 := by decide +kernel

private theorem box17629_9_gram2_run : box17629_9_gram1_left.bind (run row17629Orientation.signs 20 0xa1b782b4843240314321213032404031b76571a497a58475a1b4b7a4ba7471647452b74276427542) = box17629_9_gram2_run0 :=
  box17629_9_gram2_run0_eq

private def box17629_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram2_run0 0 0 4 7 (-172867190109271) false).map Grid.toRows)
private def box17629_9_gram2_left : Option (Grid 12) := box17629_9_gram2_leftRows.map Grid.ofRows
private theorem box17629_9_gram2_left_eq : splitChild? row17629Orientation.signs box17629_9_gram2_run0 0 0 4 7 (-172867190109271) false = box17629_9_gram2_left := by decide +kernel

private def box17629_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram2_run0 0 0 4 7 (-172867190109271) true).map Grid.toRows)
private def box17629_9_gram2_right : Option (Grid 12) := box17629_9_gram2_rightRows.map Grid.ofRows
private theorem box17629_9_gram2_right_eq : splitChild? row17629Orientation.signs box17629_9_gram2_run0 0 0 4 7 (-172867190109271) true = box17629_9_gram2_right := by decide +kernel

private def box17629_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram2_left.bind (run row17629Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17629_9_gram3_run0 : Option (Grid 12) := box17629_9_gram3_run0Rows.map Grid.ofRows
private theorem box17629_9_gram3_run0_eq : (box17629_9_gram2_left.bind (run row17629Orientation.signs 1 0x7042)) = box17629_9_gram3_run0 := by decide +kernel

private theorem box17629_9_gram3_run : box17629_9_gram2_left.bind (run row17629Orientation.signs 1 0x7042) = box17629_9_gram3_run0 :=
  box17629_9_gram3_run0_eq

def box17629_9_gram3 : Tree 12 := .close 1 0x7042
private theorem box17629_9_gram3_checked : box17629_9_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box17629_9_gram3_run (by decide +kernel)

private def box17629_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram2_right.bind (run row17629Orientation.signs 32 0x907297427042943240324321924032402130432094a77096409697a43294926460424061946094a797a4604240619760946094a7709697a4704260424061976094607096947597a461427042604240614031432197609460213032107096947597a4217476b261427042604240314321946021302187947582b4b7a471a47642604284323240))).map Grid.toRows)
private def box17629_9_gram4_run0 : Option (Grid 12) := box17629_9_gram4_run0Rows.map Grid.ofRows
private theorem box17629_9_gram4_run0_eq : (box17629_9_gram2_right.bind (run row17629Orientation.signs 32 0x907297427042943240324321924032402130432094a77096409697a43294926460424061946094a797a4604240619760946094a7709697a4704260424061976094607096947597a461427042604240614031432197609460213032107096947597a4217476b261427042604240314321946021302187947582b4b7a471a47642604284323240)) = box17629_9_gram4_run0 := by decide +kernel

private def box17629_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram4_run0.bind (run row17629Orientation.signs 32 0x907297427042943240324321924032402130432094a77096409697a43294926460424061946094a797a4604240619760946094a7709697a47042604240619760946070969475))).map Grid.toRows)
private def box17629_9_gram4_run32 : Option (Grid 12) := box17629_9_gram4_run32Rows.map Grid.ofRows
private theorem box17629_9_gram4_run32_eq : (box17629_9_gram4_run0.bind (run row17629Orientation.signs 32 0x907297427042943240324321924032402130432094a77096409697a43294926460424061946094a797a4604240619760946094a7709697a47042604240619760946070969475)) = box17629_9_gram4_run32 := by decide +kernel

private def box17629_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram4_run32.bind (run row17629Orientation.signs 3 0x907297427042))).map Grid.toRows)
private def box17629_9_gram4_run64 : Option (Grid 12) := box17629_9_gram4_run64Rows.map Grid.ofRows
private theorem box17629_9_gram4_run64_eq : (box17629_9_gram4_run32.bind (run row17629Orientation.signs 3 0x907297427042)) = box17629_9_gram4_run64 := by decide +kernel

private theorem box17629_9_gram4_run : box17629_9_gram2_right.bind (run row17629Orientation.signs 67 0x907297427042943240324321924032402130432094a77096409697a43294926460424061946094a797a4604240619760946094a7709697a4704260424061976094607096947597a461427042604240614031432197609460213032107096947597a4217476b261427042604240314321946021302187947582b4b7a471a47642604284323240) = box17629_9_gram4_run64 :=
  run_from_eq row17629Orientation.signs 32 35 0x907297427042943240324321924032402130432094a77096409697a43294926460424061946094a797a4604240619760946094a7709697a4704260424061976094607096947597a461427042604240614031432197609460213032107096947597a4217476b261427042604240314321946021302187947582b4b7a471a47642604284323240 box17629_9_gram4_run0_eq (run_from_eq row17629Orientation.signs 32 3 0x907297427042943240324321924032402130432094a77096409697a43294926460424061946094a797a4604240619760946094a7709697a47042604240619760946070969475 box17629_9_gram4_run32_eq (box17629_9_gram4_run64_eq))

def box17629_9_gram4 : Tree 12 := .close 67 0x907297427042943240324321924032402130432094a77096409697a43294926460424061946094a797a4604240619760946094a7709697a4704260424061976094607096947597a461427042604240614031432197609460213032107096947597a4217476b261427042604240314321946021302187947582b4b7a471a47642604284323240
private theorem box17629_9_gram4_checked : box17629_9_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box17629_9_gram4_run (by decide +kernel)

def box17629_9_gram2 : Tree 12 := .split 20 0xa1b782b4843240314321213032404031b76571a497a58475a1b4b7a4ba7471647452b74276427542 4 7 (-172867190109271) box17629_9_gram3 box17629_9_gram4
private theorem box17629_9_gram2_checked : box17629_9_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box17629_9_gram2_run box17629_9_gram2_left_eq box17629_9_gram2_right_eq box17629_9_gram3_checked box17629_9_gram4_checked

private def box17629_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram1_right.bind (run row17629Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box17629_9_gram5_run0 : Option (Grid 12) := box17629_9_gram5_run0Rows.map Grid.ofRows
private theorem box17629_9_gram5_run0_eq : (box17629_9_gram1_right.bind (run row17629Orientation.signs 1 0x71a4)) = box17629_9_gram5_run0 := by decide +kernel

private theorem box17629_9_gram5_run : box17629_9_gram1_right.bind (run row17629Orientation.signs 1 0x71a4) = box17629_9_gram5_run0 :=
  box17629_9_gram5_run0_eq

private def box17629_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram5_run0 0 0 4 7 (-140978253171531) false).map Grid.toRows)
private def box17629_9_gram5_left : Option (Grid 12) := box17629_9_gram5_leftRows.map Grid.ofRows
private theorem box17629_9_gram5_left_eq : splitChild? row17629Orientation.signs box17629_9_gram5_run0 0 0 4 7 (-140978253171531) false = box17629_9_gram5_left := by decide +kernel

private def box17629_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram5_run0 0 0 4 7 (-140978253171531) true).map Grid.toRows)
private def box17629_9_gram5_right : Option (Grid 12) := box17629_9_gram5_rightRows.map Grid.ofRows
private theorem box17629_9_gram5_right_eq : splitChild? row17629Orientation.signs box17629_9_gram5_run0 0 0 4 7 (-140978253171531) true = box17629_9_gram5_right := by decide +kernel

private def box17629_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram5_left.bind (run row17629Orientation.signs 2 0xb7a4b742))).map Grid.toRows)
private def box17629_9_gram6_run0 : Option (Grid 12) := box17629_9_gram6_run0Rows.map Grid.ofRows
private theorem box17629_9_gram6_run0_eq : (box17629_9_gram5_left.bind (run row17629Orientation.signs 2 0xb7a4b742)) = box17629_9_gram6_run0 := by decide +kernel

private theorem box17629_9_gram6_run : box17629_9_gram5_left.bind (run row17629Orientation.signs 2 0xb7a4b742) = box17629_9_gram6_run0 :=
  box17629_9_gram6_run0_eq

private def box17629_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram6_run0 0 0 4 7 (-149139419050736) false).map Grid.toRows)
private def box17629_9_gram6_left : Option (Grid 12) := box17629_9_gram6_leftRows.map Grid.ofRows
private theorem box17629_9_gram6_left_eq : splitChild? row17629Orientation.signs box17629_9_gram6_run0 0 0 4 7 (-149139419050736) false = box17629_9_gram6_left := by decide +kernel

private def box17629_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_9_gram6_run0 0 0 4 7 (-149139419050736) true).map Grid.toRows)
private def box17629_9_gram6_right : Option (Grid 12) := box17629_9_gram6_rightRows.map Grid.ofRows
private theorem box17629_9_gram6_right_eq : splitChild? row17629Orientation.signs box17629_9_gram6_run0 0 0 4 7 (-149139419050736) true = box17629_9_gram6_right := by decide +kernel

private def box17629_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram6_left.bind (run row17629Orientation.signs 17 0x63a9a3b8a8b7a875ba74a674b742764263423240b7a276a2a2744031a6b5a2b5ba74))).map Grid.toRows)
private def box17629_9_gram7_run0 : Option (Grid 12) := box17629_9_gram7_run0Rows.map Grid.ofRows
private theorem box17629_9_gram7_run0_eq : (box17629_9_gram6_left.bind (run row17629Orientation.signs 17 0x63a9a3b8a8b7a875ba74a674b742764263423240b7a276a2a2744031a6b5a2b5ba74)) = box17629_9_gram7_run0 := by decide +kernel

private theorem box17629_9_gram7_run : box17629_9_gram6_left.bind (run row17629Orientation.signs 17 0x63a9a3b8a8b7a875ba74a674b742764263423240b7a276a2a2744031a6b5a2b5ba74) = box17629_9_gram7_run0 :=
  box17629_9_gram7_run0_eq

def box17629_9_gram7 : Tree 12 := .close 17 0x63a9a3b8a8b7a875ba74a674b742764263423240b7a276a2a2744031a6b5a2b5ba74
private theorem box17629_9_gram7_checked : box17629_9_gram7.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box17629_9_gram7_run (by decide +kernel)

private def box17629_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram6_right.bind (run row17629Orientation.signs 8 0x63a9a3b8a8b7ba74a67476b2b7427642))).map Grid.toRows)
private def box17629_9_gram8_run0 : Option (Grid 12) := box17629_9_gram8_run0Rows.map Grid.ofRows
private theorem box17629_9_gram8_run0_eq : (box17629_9_gram6_right.bind (run row17629Orientation.signs 8 0x63a9a3b8a8b7ba74a67476b2b7427642)) = box17629_9_gram8_run0 := by decide +kernel

private theorem box17629_9_gram8_run : box17629_9_gram6_right.bind (run row17629Orientation.signs 8 0x63a9a3b8a8b7ba74a67476b2b7427642) = box17629_9_gram8_run0 :=
  box17629_9_gram8_run0_eq

def box17629_9_gram8 : Tree 12 := .close 8 0x63a9a3b8a8b7ba74a67476b2b7427642
private theorem box17629_9_gram8_checked : box17629_9_gram8.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box17629_9_gram8_run (by decide +kernel)

def box17629_9_gram6 : Tree 12 := .split 2 0xb7a4b742 4 7 (-149139419050736) box17629_9_gram7 box17629_9_gram8
private theorem box17629_9_gram6_checked : box17629_9_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box17629_9_gram6_run box17629_9_gram6_left_eq box17629_9_gram6_right_eq box17629_9_gram7_checked box17629_9_gram8_checked

private def box17629_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram5_right.bind (run row17629Orientation.signs 8 0x7342437173b871b87164b74276427342))).map Grid.toRows)
private def box17629_9_gram9_run0 : Option (Grid 12) := box17629_9_gram9_run0Rows.map Grid.ofRows
private theorem box17629_9_gram9_run0_eq : (box17629_9_gram5_right.bind (run row17629Orientation.signs 8 0x7342437173b871b87164b74276427342)) = box17629_9_gram9_run0 := by decide +kernel

private theorem box17629_9_gram9_run : box17629_9_gram5_right.bind (run row17629Orientation.signs 8 0x7342437173b871b87164b74276427342) = box17629_9_gram9_run0 :=
  box17629_9_gram9_run0_eq

def box17629_9_gram9 : Tree 12 := .close 8 0x7342437173b871b87164b74276427342
private theorem box17629_9_gram9_checked : box17629_9_gram9.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box17629_9_gram9_run (by decide +kernel)

def box17629_9_gram5 : Tree 12 := .split 1 0x71a4 4 7 (-140978253171531) box17629_9_gram6 box17629_9_gram9
private theorem box17629_9_gram5_checked : box17629_9_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_9_gram5_run box17629_9_gram5_left_eq box17629_9_gram5_right_eq box17629_9_gram6_checked box17629_9_gram9_checked

def box17629_9_gram1 : Tree 12 := .split 9 0xb34263426142432121303240403143212130 4 7 (-157300584929940) box17629_9_gram2 box17629_9_gram5
private theorem box17629_9_gram1_checked : box17629_9_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_9_gram1_run box17629_9_gram1_left_eq box17629_9_gram1_right_eq box17629_9_gram2_checked box17629_9_gram5_checked

private def box17629_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_9_gram0_right.bind (run row17629Orientation.signs 20 0xb7427432b781432132402140713073b8b76571644072716270627642b34273426142403143212130))).map Grid.toRows)
private def box17629_9_gram10_run0 : Option (Grid 12) := box17629_9_gram10_run0Rows.map Grid.ofRows
private theorem box17629_9_gram10_run0_eq : (box17629_9_gram0_right.bind (run row17629Orientation.signs 20 0xb7427432b781432132402140713073b8b76571644072716270627642b34273426142403143212130)) = box17629_9_gram10_run0 := by decide +kernel

private theorem box17629_9_gram10_run : box17629_9_gram0_right.bind (run row17629Orientation.signs 20 0xb7427432b781432132402140713073b8b76571644072716270627642b34273426142403143212130) = box17629_9_gram10_run0 :=
  box17629_9_gram10_run0_eq

def box17629_9_gram10 : Tree 12 := .close 20 0xb7427432b781432132402140713073b8b76571644072716270627642b34273426142403143212130
private theorem box17629_9_gram10_checked : box17629_9_gram10.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_9_gram10_run (by decide +kernel)

def box17629_9_gram0 : Tree 12 := .split 14 0x324040314321324043214320321021644062745242b5427561b476b2 4 7 (-124655921413121) box17629_9_gram1 box17629_9_gram10
private theorem box17629_9_gram0_checked : box17629_9_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_9_start = true :=
  Tree.checkToFrom_split_eq box17629_9_gram0_run box17629_9_gram0_left_eq box17629_9_gram0_right_eq box17629_9_gram1_checked box17629_9_gram10_checked

def box17629_9 : CoherenceTree 12 := .box box17629_9_gram0

theorem box17629_9_checked : box17629_9.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17629_9_gram0)
    box17629_9_start_eq box17629_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
