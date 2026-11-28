module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (197226789392319, 197656654458315)))).map Grid.toRows)
private def box34449_7_start : Option (Grid 11) := box34449_7_startRows.map Grid.ofRows
private theorem box34449_7_start_eq : (some (angleStart row34449Pattern row34449Cuts (197226789392319, 197656654458315))) = box34449_7_start := by decide +kernel

private def box34449_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_start.bind (run row34449Orientation.signs 8 0x321021303210703221303210213032102130))).map Grid.toRows)
private def box34449_7_gram0_run0 : Option (Grid 11) := box34449_7_gram0_run0Rows.map Grid.ofRows
private theorem box34449_7_gram0_run0_eq : (box34449_7_start.bind (run row34449Orientation.signs 8 0x321021303210703221303210213032102130)) = box34449_7_gram0_run0 := by decide +kernel

private def box34449_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram0_run0.bind (run row34449Orientation.signs 1 0x3210))).map Grid.toRows)
private def box34449_7_gram0_run8 : Option (Grid 11) := box34449_7_gram0_run8Rows.map Grid.ofRows
private theorem box34449_7_gram0_run8_eq : (box34449_7_gram0_run0.bind (run row34449Orientation.signs 1 0x3210)) = box34449_7_gram0_run8 := by decide +kernel

private theorem box34449_7_gram0_run : box34449_7_start.bind (run row34449Orientation.signs 9 0x321021303210703221303210213032102130) = box34449_7_gram0_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x321021303210703221303210213032102130 box34449_7_gram0_run0_eq (box34449_7_gram0_run8_eq)

private def box34449_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram0_run8 0 0 1 9 (96285739566504) false).map Grid.toRows)
private def box34449_7_gram0_left : Option (Grid 11) := box34449_7_gram0_leftRows.map Grid.ofRows
private theorem box34449_7_gram0_left_eq : splitChild? row34449Orientation.signs box34449_7_gram0_run8 0 0 1 9 (96285739566504) false = box34449_7_gram0_left := by decide +kernel

private def box34449_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram0_run8 0 0 1 9 (96285739566504) true).map Grid.toRows)
private def box34449_7_gram0_right : Option (Grid 11) := box34449_7_gram0_rightRows.map Grid.ofRows
private theorem box34449_7_gram0_right_eq : splitChild? row34449Orientation.signs box34449_7_gram0_run8 0 0 1 9 (96285739566504) true = box34449_7_gram0_right := by decide +kernel

private theorem box34449_7_gram1_run : box34449_7_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_7_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_7_gram0_left

private def box34449_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram0_left 0 0 3 9 (-96285739566505) false).map Grid.toRows)
private def box34449_7_gram1_left : Option (Grid 11) := box34449_7_gram1_leftRows.map Grid.ofRows
private theorem box34449_7_gram1_left_eq : splitChild? row34449Orientation.signs box34449_7_gram0_left 0 0 3 9 (-96285739566505) false = box34449_7_gram1_left := by decide +kernel

private def box34449_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram0_left 0 0 3 9 (-96285739566505) true).map Grid.toRows)
private def box34449_7_gram1_right : Option (Grid 11) := box34449_7_gram1_rightRows.map Grid.ofRows
private theorem box34449_7_gram1_right_eq : splitChild? row34449Orientation.signs box34449_7_gram0_left 0 0 3 9 (-96285739566505) true = box34449_7_gram1_right := by decide +kernel

private def box34449_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_7_gram2_run0 : Option (Grid 11) := box34449_7_gram2_run0Rows.map Grid.ofRows
private theorem box34449_7_gram2_run0_eq : (box34449_7_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_7_gram2_run0 := by decide +kernel

private theorem box34449_7_gram2_run : box34449_7_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_7_gram2_run0 :=
  box34449_7_gram2_run0_eq

private def box34449_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram2_run0 0 0 1 9 (45600282120599) false).map Grid.toRows)
private def box34449_7_gram2_left : Option (Grid 11) := box34449_7_gram2_leftRows.map Grid.ofRows
private theorem box34449_7_gram2_left_eq : splitChild? row34449Orientation.signs box34449_7_gram2_run0 0 0 1 9 (45600282120599) false = box34449_7_gram2_left := by decide +kernel

private def box34449_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram2_run0 0 0 1 9 (45600282120599) true).map Grid.toRows)
private def box34449_7_gram2_right : Option (Grid 11) := box34449_7_gram2_rightRows.map Grid.ofRows
private theorem box34449_7_gram2_right_eq : splitChild? row34449Orientation.signs box34449_7_gram2_run0 0 0 1 9 (45600282120599) true = box34449_7_gram2_right := by decide +kernel

private theorem box34449_7_gram3_run : box34449_7_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_7_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_7_gram2_left

private def box34449_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram2_left 0 0 3 9 (-146971197012410) false).map Grid.toRows)
private def box34449_7_gram3_left : Option (Grid 11) := box34449_7_gram3_leftRows.map Grid.ofRows
private theorem box34449_7_gram3_left_eq : splitChild? row34449Orientation.signs box34449_7_gram2_left 0 0 3 9 (-146971197012410) false = box34449_7_gram3_left := by decide +kernel

private def box34449_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram2_left 0 0 3 9 (-146971197012410) true).map Grid.toRows)
private def box34449_7_gram3_right : Option (Grid 11) := box34449_7_gram3_rightRows.map Grid.ofRows
private theorem box34449_7_gram3_right_eq : splitChild? row34449Orientation.signs box34449_7_gram2_left 0 0 3 9 (-146971197012410) true = box34449_7_gram3_right := by decide +kernel

private def box34449_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram3_left.bind (run row34449Orientation.signs 8 0x8064847380738643637260728791849176813270714073988793947370437398))).map Grid.toRows)
private def box34449_7_gram4_run0 : Option (Grid 11) := box34449_7_gram4_run0Rows.map Grid.ofRows
private theorem box34449_7_gram4_run0_eq : (box34449_7_gram3_left.bind (run row34449Orientation.signs 8 0x8064847380738643637260728791849176813270714073988793947370437398)) = box34449_7_gram4_run0 := by decide +kernel

private def box34449_7_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram4_run0.bind (run row34449Orientation.signs 8 0x80648473807386436372607287918491))).map Grid.toRows)
private def box34449_7_gram4_run8 : Option (Grid 11) := box34449_7_gram4_run8Rows.map Grid.ofRows
private theorem box34449_7_gram4_run8_eq : (box34449_7_gram4_run0.bind (run row34449Orientation.signs 8 0x80648473807386436372607287918491)) = box34449_7_gram4_run8 := by decide +kernel

private theorem box34449_7_gram4_run : box34449_7_gram3_left.bind (run row34449Orientation.signs 16 0x8064847380738643637260728791849176813270714073988793947370437398) = box34449_7_gram4_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x8064847380738643637260728791849176813270714073988793947370437398 box34449_7_gram4_run0_eq (box34449_7_gram4_run8_eq)

def box34449_7_gram4 : Tree 11 := .close 16 0x8064847380738643637260728791849176813270714073988793947370437398
private theorem box34449_7_gram4_checked : box34449_7_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram4_run (by decide +kernel)

private def box34449_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram3_right.bind (run row34449Orientation.signs 2 0x8793a953))).map Grid.toRows)
private def box34449_7_gram5_run0 : Option (Grid 11) := box34449_7_gram5_run0Rows.map Grid.ofRows
private theorem box34449_7_gram5_run0_eq : (box34449_7_gram3_right.bind (run row34449Orientation.signs 2 0x8793a953)) = box34449_7_gram5_run0 := by decide +kernel

private theorem box34449_7_gram5_run : box34449_7_gram3_right.bind (run row34449Orientation.signs 2 0x8793a953) = box34449_7_gram5_run0 :=
  box34449_7_gram5_run0_eq

private def box34449_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram5_run0 0 0 1 9 (20257553397646) false).map Grid.toRows)
private def box34449_7_gram5_left : Option (Grid 11) := box34449_7_gram5_leftRows.map Grid.ofRows
private theorem box34449_7_gram5_left_eq : splitChild? row34449Orientation.signs box34449_7_gram5_run0 0 0 1 9 (20257553397646) false = box34449_7_gram5_left := by decide +kernel

private def box34449_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram5_run0 0 0 1 9 (20257553397646) true).map Grid.toRows)
private def box34449_7_gram5_right : Option (Grid 11) := box34449_7_gram5_rightRows.map Grid.ofRows
private theorem box34449_7_gram5_right_eq : splitChild? row34449Orientation.signs box34449_7_gram5_run0 0 0 1 9 (20257553397646) true = box34449_7_gram5_right := by decide +kernel

private def box34449_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram5_left.bind (run row34449Orientation.signs 8 0x7620607470646072769196817194709386919651964194319031))).map Grid.toRows)
private def box34449_7_gram6_run0 : Option (Grid 11) := box34449_7_gram6_run0Rows.map Grid.ofRows
private theorem box34449_7_gram6_run0_eq : (box34449_7_gram5_left.bind (run row34449Orientation.signs 8 0x7620607470646072769196817194709386919651964194319031)) = box34449_7_gram6_run0 := by decide +kernel

private def box34449_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram6_run0.bind (run row34449Orientation.signs 5 0x76206074706460727691))).map Grid.toRows)
private def box34449_7_gram6_run8 : Option (Grid 11) := box34449_7_gram6_run8Rows.map Grid.ofRows
private theorem box34449_7_gram6_run8_eq : (box34449_7_gram6_run0.bind (run row34449Orientation.signs 5 0x76206074706460727691)) = box34449_7_gram6_run8 := by decide +kernel

private theorem box34449_7_gram6_run : box34449_7_gram5_left.bind (run row34449Orientation.signs 13 0x7620607470646072769196817194709386919651964194319031) = box34449_7_gram6_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x7620607470646072769196817194709386919651964194319031 box34449_7_gram6_run0_eq (box34449_7_gram6_run8_eq)

def box34449_7_gram6 : Tree 11 := .close 13 0x7620607470646072769196817194709386919651964194319031
private theorem box34449_7_gram6_checked : box34449_7_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram6_run (by decide +kernel)

private def box34449_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram5_right.bind (run row34449Orientation.signs 8 0x96a8869196a8869196a886919674768186719640857387919031719490419431))).map Grid.toRows)
private def box34449_7_gram7_run0 : Option (Grid 11) := box34449_7_gram7_run0Rows.map Grid.ofRows
private theorem box34449_7_gram7_run0_eq : (box34449_7_gram5_right.bind (run row34449Orientation.signs 8 0x96a8869196a8869196a886919674768186719640857387919031719490419431)) = box34449_7_gram7_run0 := by decide +kernel

private def box34449_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram7_run0.bind (run row34449Orientation.signs 8 0x96a8869196a8869196a8869196747681))).map Grid.toRows)
private def box34449_7_gram7_run8 : Option (Grid 11) := box34449_7_gram7_run8Rows.map Grid.ofRows
private theorem box34449_7_gram7_run8_eq : (box34449_7_gram7_run0.bind (run row34449Orientation.signs 8 0x96a8869196a8869196a8869196747681)) = box34449_7_gram7_run8 := by decide +kernel

private theorem box34449_7_gram7_run : box34449_7_gram5_right.bind (run row34449Orientation.signs 16 0x96a8869196a8869196a886919674768186719640857387919031719490419431) = box34449_7_gram7_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x96a8869196a8869196a886919674768186719640857387919031719490419431 box34449_7_gram7_run0_eq (box34449_7_gram7_run8_eq)

private def box34449_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram7_run8 0 0 3 9 (-121628468289458) false).map Grid.toRows)
private def box34449_7_gram7_left : Option (Grid 11) := box34449_7_gram7_leftRows.map Grid.ofRows
private theorem box34449_7_gram7_left_eq : splitChild? row34449Orientation.signs box34449_7_gram7_run8 0 0 3 9 (-121628468289458) false = box34449_7_gram7_left := by decide +kernel

private def box34449_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram7_run8 0 0 3 9 (-121628468289458) true).map Grid.toRows)
private def box34449_7_gram7_right : Option (Grid 11) := box34449_7_gram7_rightRows.map Grid.ofRows
private theorem box34449_7_gram7_right_eq : splitChild? row34449Orientation.signs box34449_7_gram7_run8 0 0 3 9 (-121628468289458) true = box34449_7_gram7_right := by decide +kernel

private def box34449_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram7_left.bind (run row34449Orientation.signs 8 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a1659674879370939073859165919681768196a8739871948593a953869194319031))).map Grid.toRows)
private def box34449_7_gram8_run0 : Option (Grid 11) := box34449_7_gram8_run0Rows.map Grid.ofRows
private theorem box34449_7_gram8_run0_eq : (box34449_7_gram7_left.bind (run row34449Orientation.signs 8 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a1659674879370939073859165919681768196a8739871948593a953869194319031)) = box34449_7_gram8_run0 := by decide +kernel

private def box34449_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram8_run0.bind (run row34449Orientation.signs 8 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a16596748793709390738591659196817681))).map Grid.toRows)
private def box34449_7_gram8_run8 : Option (Grid 11) := box34449_7_gram8_run8Rows.map Grid.ofRows
private theorem box34449_7_gram8_run8_eq : (box34449_7_gram8_run0.bind (run row34449Orientation.signs 8 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a16596748793709390738591659196817681)) = box34449_7_gram8_run8 := by decide +kernel

private def box34449_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram8_run8.bind (run row34449Orientation.signs 8 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a165))).map Grid.toRows)
private def box34449_7_gram8_run16 : Option (Grid 11) := box34449_7_gram8_run16Rows.map Grid.ofRows
private theorem box34449_7_gram8_run16_eq : (box34449_7_gram8_run8.bind (run row34449Orientation.signs 8 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a165)) = box34449_7_gram8_run16 := by decide +kernel

private def box34449_7_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram8_run16.bind (run row34449Orientation.signs 8 0x9083907380727062879176916081967182617640714071302130861082a67064a29392738273807360727032))).map Grid.toRows)
private def box34449_7_gram8_run24 : Option (Grid 11) := box34449_7_gram8_run24Rows.map Grid.ofRows
private theorem box34449_7_gram8_run24_eq : (box34449_7_gram8_run16.bind (run row34449Orientation.signs 8 0x9083907380727062879176916081967182617640714071302130861082a67064a29392738273807360727032)) = box34449_7_gram8_run24 := by decide +kernel

private def box34449_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram8_run24.bind (run row34449Orientation.signs 8 0x90839073807270628791769160819671826176407140713021308610))).map Grid.toRows)
private def box34449_7_gram8_run32 : Option (Grid 11) := box34449_7_gram8_run32Rows.map Grid.ofRows
private theorem box34449_7_gram8_run32_eq : (box34449_7_gram8_run24.bind (run row34449Orientation.signs 8 0x90839073807270628791769160819671826176407140713021308610)) = box34449_7_gram8_run32 := by decide +kernel

private def box34449_7_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram8_run32.bind (run row34449Orientation.signs 6 0x908390738072706287917691))).map Grid.toRows)
private def box34449_7_gram8_run40 : Option (Grid 11) := box34449_7_gram8_run40Rows.map Grid.ofRows
private theorem box34449_7_gram8_run40_eq : (box34449_7_gram8_run32.bind (run row34449Orientation.signs 6 0x908390738072706287917691)) = box34449_7_gram8_run40 := by decide +kernel

private theorem box34449_7_gram8_run : box34449_7_gram7_left.bind (run row34449Orientation.signs 46 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a1659674879370939073859165919681768196a8739871948593a953869194319031) = box34449_7_gram8_run40 :=
  run_from_eq row34449Orientation.signs 8 38 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a1659674879370939073859165919681768196a8739871948593a953869194319031 box34449_7_gram8_run0_eq (run_from_eq row34449Orientation.signs 8 30 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a16596748793709390738591659196817681 box34449_7_gram8_run8_eq (run_from_eq row34449Orientation.signs 8 22 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a165 box34449_7_gram8_run16_eq (run_from_eq row34449Orientation.signs 8 14 0x9083907380727062879176916081967182617640714071302130861082a67064a29392738273807360727032 box34449_7_gram8_run24_eq (run_from_eq row34449Orientation.signs 8 6 0x90839073807270628791769160819671826176407140713021308610 box34449_7_gram8_run32_eq (box34449_7_gram8_run40_eq)))))

def box34449_7_gram8 : Tree 11 := .close 46 0x9083907380727062879176916081967182617640714071302130861082a67064a2939273827380736072703286917691a98192613270a398a985a1659674879370939073859165919681768196a8739871948593a953869194319031
private theorem box34449_7_gram8_checked : box34449_7_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram8_run (by decide +kernel)

private def box34449_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram7_right.bind (run row34449Orientation.signs 8 0x6074706460727691719496747093968196419431))).map Grid.toRows)
private def box34449_7_gram9_run0 : Option (Grid 11) := box34449_7_gram9_run0Rows.map Grid.ofRows
private theorem box34449_7_gram9_run0_eq : (box34449_7_gram7_right.bind (run row34449Orientation.signs 8 0x6074706460727691719496747093968196419431)) = box34449_7_gram9_run0 := by decide +kernel

private def box34449_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram9_run0.bind (run row34449Orientation.signs 2 0x60747064))).map Grid.toRows)
private def box34449_7_gram9_run8 : Option (Grid 11) := box34449_7_gram9_run8Rows.map Grid.ofRows
private theorem box34449_7_gram9_run8_eq : (box34449_7_gram9_run0.bind (run row34449Orientation.signs 2 0x60747064)) = box34449_7_gram9_run8 := by decide +kernel

private theorem box34449_7_gram9_run : box34449_7_gram7_right.bind (run row34449Orientation.signs 10 0x6074706460727691719496747093968196419431) = box34449_7_gram9_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x6074706460727691719496747093968196419431 box34449_7_gram9_run0_eq (box34449_7_gram9_run8_eq)

def box34449_7_gram9 : Tree 11 := .close 10 0x6074706460727691719496747093968196419431
private theorem box34449_7_gram9_checked : box34449_7_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram9_run (by decide +kernel)

def box34449_7_gram7 : Tree 11 := .split 16 0x96a8869196a8869196a886919674768186719640857387919031719490419431 3 9 (-121628468289458) box34449_7_gram8 box34449_7_gram9
private theorem box34449_7_gram7_checked : box34449_7_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram7_run box34449_7_gram7_left_eq box34449_7_gram7_right_eq box34449_7_gram8_checked box34449_7_gram9_checked

def box34449_7_gram5 : Tree 11 := .split 2 0x8793a953 1 9 (20257553397646) box34449_7_gram6 box34449_7_gram7
private theorem box34449_7_gram5_checked : box34449_7_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram5_run box34449_7_gram5_left_eq box34449_7_gram5_right_eq box34449_7_gram6_checked box34449_7_gram7_checked

def box34449_7_gram3 : Tree 11 := .split 0 0x0 3 9 (-146971197012410) box34449_7_gram4 box34449_7_gram5
private theorem box34449_7_gram3_checked : box34449_7_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram3_run box34449_7_gram3_left_eq box34449_7_gram3_right_eq box34449_7_gram4_checked box34449_7_gram5_checked

private def box34449_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_7_gram10_run0 : Option (Grid 11) := box34449_7_gram10_run0Rows.map Grid.ofRows
private theorem box34449_7_gram10_run0_eq : (box34449_7_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_7_gram10_run0 := by decide +kernel

private theorem box34449_7_gram10_run : box34449_7_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_7_gram10_run0 :=
  box34449_7_gram10_run0_eq

private def box34449_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram10_run0 0 0 3 9 (-138170140865248) false).map Grid.toRows)
private def box34449_7_gram10_left : Option (Grid 11) := box34449_7_gram10_leftRows.map Grid.ofRows
private theorem box34449_7_gram10_left_eq : splitChild? row34449Orientation.signs box34449_7_gram10_run0 0 0 3 9 (-138170140865248) false = box34449_7_gram10_left := by decide +kernel

private def box34449_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram10_run0 0 0 3 9 (-138170140865248) true).map Grid.toRows)
private def box34449_7_gram10_right : Option (Grid 11) := box34449_7_gram10_rightRows.map Grid.ofRows
private theorem box34449_7_gram10_right_eq : splitChild? row34449Orientation.signs box34449_7_gram10_run0 0 0 3 9 (-138170140865248) true = box34449_7_gram10_right := by decide +kernel

private def box34449_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram10_left.bind (run row34449Orientation.signs 8 0x7064607270627681608187938093907371437043739890419431))).map Grid.toRows)
private def box34449_7_gram11_run0 : Option (Grid 11) := box34449_7_gram11_run0Rows.map Grid.ofRows
private theorem box34449_7_gram11_run0_eq : (box34449_7_gram10_left.bind (run row34449Orientation.signs 8 0x7064607270627681608187938093907371437043739890419431)) = box34449_7_gram11_run0 := by decide +kernel

private def box34449_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram11_run0.bind (run row34449Orientation.signs 5 0x70646072706276816081))).map Grid.toRows)
private def box34449_7_gram11_run8 : Option (Grid 11) := box34449_7_gram11_run8Rows.map Grid.ofRows
private theorem box34449_7_gram11_run8_eq : (box34449_7_gram11_run0.bind (run row34449Orientation.signs 5 0x70646072706276816081)) = box34449_7_gram11_run8 := by decide +kernel

private theorem box34449_7_gram11_run : box34449_7_gram10_left.bind (run row34449Orientation.signs 13 0x7064607270627681608187938093907371437043739890419431) = box34449_7_gram11_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x7064607270627681608187938093907371437043739890419431 box34449_7_gram11_run0_eq (box34449_7_gram11_run8_eq)

def box34449_7_gram11 : Tree 11 := .close 13 0x7064607270627681608187938093907371437043739890419431
private theorem box34449_7_gram11_checked : box34449_7_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram11_run (by decide +kernel)

private def box34449_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram10_right.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_7_gram12_run0 : Option (Grid 11) := box34449_7_gram12_run0Rows.map Grid.ofRows
private theorem box34449_7_gram12_run0_eq : (box34449_7_gram10_right.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_7_gram12_run0 := by decide +kernel

private theorem box34449_7_gram12_run : box34449_7_gram10_right.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_7_gram12_run0 :=
  box34449_7_gram12_run0_eq

private def box34449_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram12_run0 0 0 1 9 (70943010843551) false).map Grid.toRows)
private def box34449_7_gram12_left : Option (Grid 11) := box34449_7_gram12_leftRows.map Grid.ofRows
private theorem box34449_7_gram12_left_eq : splitChild? row34449Orientation.signs box34449_7_gram12_run0 0 0 1 9 (70943010843551) false = box34449_7_gram12_left := by decide +kernel

private def box34449_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram12_run0 0 0 1 9 (70943010843551) true).map Grid.toRows)
private def box34449_7_gram12_right : Option (Grid 11) := box34449_7_gram12_rightRows.map Grid.ofRows
private theorem box34449_7_gram12_right_eq : splitChild? row34449Orientation.signs box34449_7_gram12_run0 0 0 1 9 (70943010843551) true = box34449_7_gram12_right := by decide +kernel

private def box34449_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram12_left.bind (run row34449Orientation.signs 3 0x96a5a9858591))).map Grid.toRows)
private def box34449_7_gram13_run0 : Option (Grid 11) := box34449_7_gram13_run0Rows.map Grid.ofRows
private theorem box34449_7_gram13_run0_eq : (box34449_7_gram12_left.bind (run row34449Orientation.signs 3 0x96a5a9858591)) = box34449_7_gram13_run0 := by decide +kernel

private theorem box34449_7_gram13_run : box34449_7_gram12_left.bind (run row34449Orientation.signs 3 0x96a5a9858591) = box34449_7_gram13_run0 :=
  box34449_7_gram13_run0_eq

private def box34449_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram13_run0 0 0 3 9 (-117227940215877) false).map Grid.toRows)
private def box34449_7_gram13_left : Option (Grid 11) := box34449_7_gram13_leftRows.map Grid.ofRows
private theorem box34449_7_gram13_left_eq : splitChild? row34449Orientation.signs box34449_7_gram13_run0 0 0 3 9 (-117227940215877) false = box34449_7_gram13_left := by decide +kernel

private def box34449_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram13_run0 0 0 3 9 (-117227940215877) true).map Grid.toRows)
private def box34449_7_gram13_right : Option (Grid 11) := box34449_7_gram13_rightRows.map Grid.ofRows
private theorem box34449_7_gram13_right_eq : splitChild? row34449Orientation.signs box34449_7_gram13_run0 0 0 3 9 (-117227940215877) true = box34449_7_gram13_right := by decide +kernel

private def box34449_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram13_left.bind (run row34449Orientation.signs 8 0x6072768196a88793a95370438691739896749431))).map Grid.toRows)
private def box34449_7_gram14_run0 : Option (Grid 11) := box34449_7_gram14_run0Rows.map Grid.ofRows
private theorem box34449_7_gram14_run0_eq : (box34449_7_gram13_left.bind (run row34449Orientation.signs 8 0x6072768196a88793a95370438691739896749431)) = box34449_7_gram14_run0 := by decide +kernel

private def box34449_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram14_run0.bind (run row34449Orientation.signs 2 0x60727681))).map Grid.toRows)
private def box34449_7_gram14_run8 : Option (Grid 11) := box34449_7_gram14_run8Rows.map Grid.ofRows
private theorem box34449_7_gram14_run8_eq : (box34449_7_gram14_run0.bind (run row34449Orientation.signs 2 0x60727681)) = box34449_7_gram14_run8 := by decide +kernel

private theorem box34449_7_gram14_run : box34449_7_gram13_left.bind (run row34449Orientation.signs 10 0x6072768196a88793a95370438691739896749431) = box34449_7_gram14_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x6072768196a88793a95370438691739896749431 box34449_7_gram14_run0_eq (box34449_7_gram14_run8_eq)

private def box34449_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram14_run8 0 0 1 9 (58271646482075) false).map Grid.toRows)
private def box34449_7_gram14_left : Option (Grid 11) := box34449_7_gram14_leftRows.map Grid.ofRows
private theorem box34449_7_gram14_left_eq : splitChild? row34449Orientation.signs box34449_7_gram14_run8 0 0 1 9 (58271646482075) false = box34449_7_gram14_left := by decide +kernel

private def box34449_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram14_run8 0 0 1 9 (58271646482075) true).map Grid.toRows)
private def box34449_7_gram14_right : Option (Grid 11) := box34449_7_gram14_rightRows.map Grid.ofRows
private theorem box34449_7_gram14_right_eq : splitChild? row34449Orientation.signs box34449_7_gram14_run8 0 0 1 9 (58271646482075) true = box34449_7_gram14_right := by decide +kernel

private def box34449_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram14_left.bind (run row34449Orientation.signs 8 0x706276917081608186a57194619496746574759380938591659154915391968194319031))).map Grid.toRows)
private def box34449_7_gram15_run0 : Option (Grid 11) := box34449_7_gram15_run0Rows.map Grid.ofRows
private theorem box34449_7_gram15_run0_eq : (box34449_7_gram14_left.bind (run row34449Orientation.signs 8 0x706276917081608186a57194619496746574759380938591659154915391968194319031)) = box34449_7_gram15_run0 := by decide +kernel

private def box34449_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram15_run0.bind (run row34449Orientation.signs 8 0x706276917081608186a571946194967465747593))).map Grid.toRows)
private def box34449_7_gram15_run8 : Option (Grid 11) := box34449_7_gram15_run8Rows.map Grid.ofRows
private theorem box34449_7_gram15_run8_eq : (box34449_7_gram15_run0.bind (run row34449Orientation.signs 8 0x706276917081608186a571946194967465747593)) = box34449_7_gram15_run8 := by decide +kernel

private def box34449_7_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram15_run8.bind (run row34449Orientation.signs 2 0x70627691))).map Grid.toRows)
private def box34449_7_gram15_run16 : Option (Grid 11) := box34449_7_gram15_run16Rows.map Grid.ofRows
private theorem box34449_7_gram15_run16_eq : (box34449_7_gram15_run8.bind (run row34449Orientation.signs 2 0x70627691)) = box34449_7_gram15_run16 := by decide +kernel

private theorem box34449_7_gram15_run : box34449_7_gram14_left.bind (run row34449Orientation.signs 18 0x706276917081608186a57194619496746574759380938591659154915391968194319031) = box34449_7_gram15_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x706276917081608186a57194619496746574759380938591659154915391968194319031 box34449_7_gram15_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x706276917081608186a571946194967465747593 box34449_7_gram15_run8_eq (box34449_7_gram15_run16_eq))

def box34449_7_gram15 : Tree 11 := .close 18 0x706276917081608186a57194619496746574759380938591659154915391968194319031
private theorem box34449_7_gram15_checked : box34449_7_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram15_run (by decide +kernel)

private def box34449_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram14_right.bind (run row34449Orientation.signs 8 0x7062769196816081967076407140614086a560747064807360727062769185916591968160817194967471938093709390419431))).map Grid.toRows)
private def box34449_7_gram16_run0 : Option (Grid 11) := box34449_7_gram16_run0Rows.map Grid.ofRows
private theorem box34449_7_gram16_run0_eq : (box34449_7_gram14_right.bind (run row34449Orientation.signs 8 0x7062769196816081967076407140614086a560747064807360727062769185916591968160817194967471938093709390419431)) = box34449_7_gram16_run0 := by decide +kernel

private def box34449_7_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram16_run0.bind (run row34449Orientation.signs 8 0x7062769196816081967076407140614086a5607470648073607270627691859165919681))).map Grid.toRows)
private def box34449_7_gram16_run8 : Option (Grid 11) := box34449_7_gram16_run8Rows.map Grid.ofRows
private theorem box34449_7_gram16_run8_eq : (box34449_7_gram16_run0.bind (run row34449Orientation.signs 8 0x7062769196816081967076407140614086a5607470648073607270627691859165919681)) = box34449_7_gram16_run8 := by decide +kernel

private def box34449_7_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram16_run8.bind (run row34449Orientation.signs 8 0x7062769196816081967076407140614086a56074))).map Grid.toRows)
private def box34449_7_gram16_run16 : Option (Grid 11) := box34449_7_gram16_run16Rows.map Grid.ofRows
private theorem box34449_7_gram16_run16_eq : (box34449_7_gram16_run8.bind (run row34449Orientation.signs 8 0x7062769196816081967076407140614086a56074)) = box34449_7_gram16_run16 := by decide +kernel

private def box34449_7_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram16_run16.bind (run row34449Orientation.signs 2 0x70627691))).map Grid.toRows)
private def box34449_7_gram16_run24 : Option (Grid 11) := box34449_7_gram16_run24Rows.map Grid.ofRows
private theorem box34449_7_gram16_run24_eq : (box34449_7_gram16_run16.bind (run row34449Orientation.signs 2 0x70627691)) = box34449_7_gram16_run24 := by decide +kernel

private theorem box34449_7_gram16_run : box34449_7_gram14_right.bind (run row34449Orientation.signs 26 0x7062769196816081967076407140614086a560747064807360727062769185916591968160817194967471938093709390419431) = box34449_7_gram16_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x7062769196816081967076407140614086a560747064807360727062769185916591968160817194967471938093709390419431 box34449_7_gram16_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x7062769196816081967076407140614086a5607470648073607270627691859165919681 box34449_7_gram16_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x7062769196816081967076407140614086a56074 box34449_7_gram16_run16_eq (box34449_7_gram16_run24_eq)))

def box34449_7_gram16 : Tree 11 := .close 26 0x7062769196816081967076407140614086a560747064807360727062769185916591968160817194967471938093709390419431
private theorem box34449_7_gram16_checked : box34449_7_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram16_run (by decide +kernel)

def box34449_7_gram14 : Tree 11 := .split 10 0x6072768196a88793a95370438691739896749431 1 9 (58271646482075) box34449_7_gram15 box34449_7_gram16
private theorem box34449_7_gram14_checked : box34449_7_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram14_run box34449_7_gram14_left_eq box34449_7_gram14_right_eq box34449_7_gram15_checked box34449_7_gram16_checked

private def box34449_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram13_right.bind (run row34449Orientation.signs 8 0x607460727691968196718671719496748193709394319031))).map Grid.toRows)
private def box34449_7_gram17_run0 : Option (Grid 11) := box34449_7_gram17_run0Rows.map Grid.ofRows
private theorem box34449_7_gram17_run0_eq : (box34449_7_gram13_right.bind (run row34449Orientation.signs 8 0x607460727691968196718671719496748193709394319031)) = box34449_7_gram17_run0 := by decide +kernel

private def box34449_7_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram17_run0.bind (run row34449Orientation.signs 4 0x6074607276919681))).map Grid.toRows)
private def box34449_7_gram17_run8 : Option (Grid 11) := box34449_7_gram17_run8Rows.map Grid.ofRows
private theorem box34449_7_gram17_run8_eq : (box34449_7_gram17_run0.bind (run row34449Orientation.signs 4 0x6074607276919681)) = box34449_7_gram17_run8 := by decide +kernel

private theorem box34449_7_gram17_run : box34449_7_gram13_right.bind (run row34449Orientation.signs 12 0x607460727691968196718671719496748193709394319031) = box34449_7_gram17_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x607460727691968196718671719496748193709394319031 box34449_7_gram17_run0_eq (box34449_7_gram17_run8_eq)

def box34449_7_gram17 : Tree 11 := .close 12 0x607460727691968196718671719496748193709394319031
private theorem box34449_7_gram17_checked : box34449_7_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram17_run (by decide +kernel)

def box34449_7_gram13 : Tree 11 := .split 3 0x96a5a9858591 3 9 (-117227940215877) box34449_7_gram14 box34449_7_gram17
private theorem box34449_7_gram13_checked : box34449_7_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram13_run box34449_7_gram13_left_eq box34449_7_gram13_right_eq box34449_7_gram14_checked box34449_7_gram17_checked

private def box34449_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram12_right.bind (run row34449Orientation.signs 2 0x90419431))).map Grid.toRows)
private def box34449_7_gram18_run0 : Option (Grid 11) := box34449_7_gram18_run0Rows.map Grid.ofRows
private theorem box34449_7_gram18_run0_eq : (box34449_7_gram12_right.bind (run row34449Orientation.signs 2 0x90419431)) = box34449_7_gram18_run0 := by decide +kernel

private theorem box34449_7_gram18_run : box34449_7_gram12_right.bind (run row34449Orientation.signs 2 0x90419431) = box34449_7_gram18_run0 :=
  box34449_7_gram18_run0_eq

private def box34449_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram18_run0 0 0 3 9 (-117227940215877) false).map Grid.toRows)
private def box34449_7_gram18_left : Option (Grid 11) := box34449_7_gram18_leftRows.map Grid.ofRows
private theorem box34449_7_gram18_left_eq : splitChild? row34449Orientation.signs box34449_7_gram18_run0 0 0 3 9 (-117227940215877) false = box34449_7_gram18_left := by decide +kernel

private def box34449_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram18_run0 0 0 3 9 (-117227940215877) true).map Grid.toRows)
private def box34449_7_gram18_right : Option (Grid 11) := box34449_7_gram18_rightRows.map Grid.ofRows
private theorem box34449_7_gram18_right_eq : splitChild? row34449Orientation.signs box34449_7_gram18_run0 0 0 3 9 (-117227940215877) true = box34449_7_gram18_right := by decide +kernel

private def box34449_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram18_left.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a953706276817180879375937043706276816081a798a398739887938093a95390419431))).map Grid.toRows)
private def box34449_7_gram19_run0 : Option (Grid 11) := box34449_7_gram19_run0Rows.map Grid.ofRows
private theorem box34449_7_gram19_run0_eq : (box34449_7_gram18_left.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a953706276817180879375937043706276816081a798a398739887938093a95390419431)) = box34449_7_gram19_run0 := by decide +kernel

private def box34449_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run0.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a953706276817180879375937043706276816081))).map Grid.toRows)
private def box34449_7_gram19_run8 : Option (Grid 11) := box34449_7_gram19_run8Rows.map Grid.ofRows
private theorem box34449_7_gram19_run8_eq : (box34449_7_gram19_run0.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a953706276817180879375937043706276816081)) = box34449_7_gram19_run8 := by decide +kernel

private def box34449_7_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run8.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a9537062))).map Grid.toRows)
private def box34449_7_gram19_run16 : Option (Grid 11) := box34449_7_gram19_run16Rows.map Grid.ofRows
private theorem box34449_7_gram19_run16_eq : (box34449_7_gram19_run8.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a9537062)) = box34449_7_gram19_run16 := by decide +kernel

private def box34449_7_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run16.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062))).map Grid.toRows)
private def box34449_7_gram19_run24 : Option (Grid 11) := box34449_7_gram19_run24Rows.map Grid.ofRows
private theorem box34449_7_gram19_run24_eq : (box34449_7_gram19_run16.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062)) = box34449_7_gram19_run24 := by decide +kernel

private def box34449_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run24.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a9536072))).map Grid.toRows)
private def box34449_7_gram19_run32 : Option (Grid 11) := box34449_7_gram19_run32Rows.map Grid.ofRows
private theorem box34449_7_gram19_run32_eq : (box34449_7_gram19_run24.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a9536072)) = box34449_7_gram19_run32 := by decide +kernel

private def box34449_7_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run32.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a453607270625491768160818670))).map Grid.toRows)
private def box34449_7_gram19_run40 : Option (Grid 11) := box34449_7_gram19_run40Rows.map Grid.ofRows
private theorem box34449_7_gram19_run40_eq : (box34449_7_gram19_run32.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a453607270625491768160818670)) = box34449_7_gram19_run40 := by decide +kernel

private def box34449_7_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run40.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073))).map Grid.toRows)
private def box34449_7_gram19_run48 : Option (Grid 11) := box34449_7_gram19_run48Rows.map Grid.ofRows
private theorem box34449_7_gram19_run48_eq : (box34449_7_gram19_run40.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073)) = box34449_7_gram19_run48 := by decide +kernel

private def box34449_7_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run48.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470))).map Grid.toRows)
private def box34449_7_gram19_run56 : Option (Grid 11) := box34449_7_gram19_run56Rows.map Grid.ofRows
private theorem box34449_7_gram19_run56_eq : (box34449_7_gram19_run48.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470)) = box34449_7_gram19_run56 := by decide +kernel

private def box34449_7_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run56.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753))).map Grid.toRows)
private def box34449_7_gram19_run64 : Option (Grid 11) := box34449_7_gram19_run64Rows.map Grid.ofRows
private theorem box34449_7_gram19_run64_eq : (box34449_7_gram19_run56.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753)) = box34449_7_gram19_run64 := by decide +kernel

private def box34449_7_gram19_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram19_run64.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a6))).map Grid.toRows)
private def box34449_7_gram19_run72 : Option (Grid 11) := box34449_7_gram19_run72Rows.map Grid.ofRows
private theorem box34449_7_gram19_run72_eq : (box34449_7_gram19_run64.bind (run row34449Orientation.signs 8 0xa7627642a261423121803270764082a6)) = box34449_7_gram19_run72 := by decide +kernel

private theorem box34449_7_gram19_run : box34449_7_gram18_left.bind (run row34449Orientation.signs 80 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a953706276817180879375937043706276816081a798a398739887938093a95390419431) = box34449_7_gram19_run72 :=
  run_from_eq row34449Orientation.signs 8 72 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a953706276817180879375937043706276816081a798a398739887938093a95390419431 box34449_7_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 64 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a953706276817180879375937043706276816081 box34449_7_gram19_run8_eq (run_from_eq row34449Orientation.signs 8 56 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a9537062 box34449_7_gram19_run16_eq (run_from_eq row34449Orientation.signs 8 48 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062 box34449_7_gram19_run24_eq (run_from_eq row34449Orientation.signs 8 40 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a9536072 box34449_7_gram19_run32_eq (run_from_eq row34449Orientation.signs 8 32 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a453607270625491768160818670 box34449_7_gram19_run40_eq (run_from_eq row34449Orientation.signs 8 24 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073 box34449_7_gram19_run48_eq (run_from_eq row34449Orientation.signs 8 16 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470 box34449_7_gram19_run56_eq (run_from_eq row34449Orientation.signs 8 8 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753 box34449_7_gram19_run64_eq (box34449_7_gram19_run72_eq)))))))))

def box34449_7_gram19 : Tree 11 := .close 80 0xa7627642a261423121803270764082a642a6a1956174a973a27382738073a753a4536072706254916081a26186709470216076407140321076a8a387a7648073a753a4536072706254917681608186709470216076407140a3988073a953607270627681608190419470714080737062768160817140a398a1958073a953706276817180879375937043706276816081a798a398739887938093a95390419431
private theorem box34449_7_gram19_checked : box34449_7_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram19_run (by decide +kernel)

private def box34449_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram18_right.bind (run row34449Orientation.signs 6 0xa95360727681879370939031))).map Grid.toRows)
private def box34449_7_gram20_run0 : Option (Grid 11) := box34449_7_gram20_run0Rows.map Grid.ofRows
private theorem box34449_7_gram20_run0_eq : (box34449_7_gram18_right.bind (run row34449Orientation.signs 6 0xa95360727681879370939031)) = box34449_7_gram20_run0 := by decide +kernel

private theorem box34449_7_gram20_run : box34449_7_gram18_right.bind (run row34449Orientation.signs 6 0xa95360727681879370939031) = box34449_7_gram20_run0 :=
  box34449_7_gram20_run0_eq

private def box34449_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram20_run0 0 0 1 9 (83614375205027) false).map Grid.toRows)
private def box34449_7_gram20_left : Option (Grid 11) := box34449_7_gram20_leftRows.map Grid.ofRows
private theorem box34449_7_gram20_left_eq : splitChild? row34449Orientation.signs box34449_7_gram20_run0 0 0 1 9 (83614375205027) false = box34449_7_gram20_left := by decide +kernel

private def box34449_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram20_run0 0 0 1 9 (83614375205027) true).map Grid.toRows)
private def box34449_7_gram20_right : Option (Grid 11) := box34449_7_gram20_rightRows.map Grid.ofRows
private theorem box34449_7_gram20_right_eq : splitChild? row34449Orientation.signs box34449_7_gram20_run0 0 0 1 9 (83614375205027) true = box34449_7_gram20_right := by decide +kernel

private def box34449_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram20_left.bind (run row34449Orientation.signs 8 0x706276817081608186a57194657475938193809385915491539194319031))).map Grid.toRows)
private def box34449_7_gram21_run0 : Option (Grid 11) := box34449_7_gram21_run0Rows.map Grid.ofRows
private theorem box34449_7_gram21_run0_eq : (box34449_7_gram20_left.bind (run row34449Orientation.signs 8 0x706276817081608186a57194657475938193809385915491539194319031)) = box34449_7_gram21_run0 := by decide +kernel

private def box34449_7_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram21_run0.bind (run row34449Orientation.signs 7 0x706276817081608186a571946574))).map Grid.toRows)
private def box34449_7_gram21_run8 : Option (Grid 11) := box34449_7_gram21_run8Rows.map Grid.ofRows
private theorem box34449_7_gram21_run8_eq : (box34449_7_gram21_run0.bind (run row34449Orientation.signs 7 0x706276817081608186a571946574)) = box34449_7_gram21_run8 := by decide +kernel

private theorem box34449_7_gram21_run : box34449_7_gram20_left.bind (run row34449Orientation.signs 15 0x706276817081608186a57194657475938193809385915491539194319031) = box34449_7_gram21_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x706276817081608186a57194657475938193809385915491539194319031 box34449_7_gram21_run0_eq (box34449_7_gram21_run8_eq)

def box34449_7_gram21 : Tree 11 := .close 15 0x706276817081608186a57194657475938193809385915491539194319031
private theorem box34449_7_gram21_checked : box34449_7_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram21_run (by decide +kernel)

private def box34449_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram20_right.bind (run row34449Orientation.signs 8 0x907490647064607270627691968160817180947086a5706286916591608196a58195a985967465747593809370938591549190419431))).map Grid.toRows)
private def box34449_7_gram22_run0 : Option (Grid 11) := box34449_7_gram22_run0Rows.map Grid.ofRows
private theorem box34449_7_gram22_run0_eq : (box34449_7_gram20_right.bind (run row34449Orientation.signs 8 0x907490647064607270627691968160817180947086a5706286916591608196a58195a985967465747593809370938591549190419431)) = box34449_7_gram22_run0 := by decide +kernel

private def box34449_7_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram22_run0.bind (run row34449Orientation.signs 8 0x907490647064607270627691968160817180947086a5706286916591608196a58195a9859674))).map Grid.toRows)
private def box34449_7_gram22_run8 : Option (Grid 11) := box34449_7_gram22_run8Rows.map Grid.ofRows
private theorem box34449_7_gram22_run8_eq : (box34449_7_gram22_run0.bind (run row34449Orientation.signs 8 0x907490647064607270627691968160817180947086a5706286916591608196a58195a9859674)) = box34449_7_gram22_run8 := by decide +kernel

private def box34449_7_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram22_run8.bind (run row34449Orientation.signs 8 0x907490647064607270627691968160817180947086a5))).map Grid.toRows)
private def box34449_7_gram22_run16 : Option (Grid 11) := box34449_7_gram22_run16Rows.map Grid.ofRows
private theorem box34449_7_gram22_run16_eq : (box34449_7_gram22_run8.bind (run row34449Orientation.signs 8 0x907490647064607270627691968160817180947086a5)) = box34449_7_gram22_run16 := by decide +kernel

private def box34449_7_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram22_run16.bind (run row34449Orientation.signs 3 0x907490647064))).map Grid.toRows)
private def box34449_7_gram22_run24 : Option (Grid 11) := box34449_7_gram22_run24Rows.map Grid.ofRows
private theorem box34449_7_gram22_run24_eq : (box34449_7_gram22_run16.bind (run row34449Orientation.signs 3 0x907490647064)) = box34449_7_gram22_run24 := by decide +kernel

private theorem box34449_7_gram22_run : box34449_7_gram20_right.bind (run row34449Orientation.signs 27 0x907490647064607270627691968160817180947086a5706286916591608196a58195a985967465747593809370938591549190419431) = box34449_7_gram22_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x907490647064607270627691968160817180947086a5706286916591608196a58195a985967465747593809370938591549190419431 box34449_7_gram22_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x907490647064607270627691968160817180947086a5706286916591608196a58195a9859674 box34449_7_gram22_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x907490647064607270627691968160817180947086a5 box34449_7_gram22_run16_eq (box34449_7_gram22_run24_eq)))

def box34449_7_gram22 : Tree 11 := .close 27 0x907490647064607270627691968160817180947086a5706286916591608196a58195a985967465747593809370938591549190419431
private theorem box34449_7_gram22_checked : box34449_7_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram22_run (by decide +kernel)

def box34449_7_gram20 : Tree 11 := .split 6 0xa95360727681879370939031 1 9 (83614375205027) box34449_7_gram21 box34449_7_gram22
private theorem box34449_7_gram20_checked : box34449_7_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram20_run box34449_7_gram20_left_eq box34449_7_gram20_right_eq box34449_7_gram21_checked box34449_7_gram22_checked

def box34449_7_gram18 : Tree 11 := .split 2 0x90419431 3 9 (-117227940215877) box34449_7_gram19 box34449_7_gram20
private theorem box34449_7_gram18_checked : box34449_7_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram18_run box34449_7_gram18_left_eq box34449_7_gram18_right_eq box34449_7_gram19_checked box34449_7_gram20_checked

def box34449_7_gram12 : Tree 11 := .split 3 0x857376818793 1 9 (70943010843551) box34449_7_gram13 box34449_7_gram18
private theorem box34449_7_gram12_checked : box34449_7_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram12_run box34449_7_gram12_left_eq box34449_7_gram12_right_eq box34449_7_gram13_checked box34449_7_gram18_checked

def box34449_7_gram10 : Tree 11 := .split 1 0x9341 3 9 (-138170140865248) box34449_7_gram11 box34449_7_gram12
private theorem box34449_7_gram10_checked : box34449_7_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram10_run box34449_7_gram10_left_eq box34449_7_gram10_right_eq box34449_7_gram11_checked box34449_7_gram12_checked

def box34449_7_gram2 : Tree 11 := .split 1 0x9083 1 9 (45600282120599) box34449_7_gram3 box34449_7_gram10
private theorem box34449_7_gram2_checked : box34449_7_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram2_run box34449_7_gram2_left_eq box34449_7_gram2_right_eq box34449_7_gram3_checked box34449_7_gram10_checked

private def box34449_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073))).map Grid.toRows)
private def box34449_7_gram23_run0 : Option (Grid 11) := box34449_7_gram23_run0Rows.map Grid.ofRows
private theorem box34449_7_gram23_run0_eq : (box34449_7_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073)) = box34449_7_gram23_run0 := by decide +kernel

private theorem box34449_7_gram23_run : box34449_7_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073) = box34449_7_gram23_run0 :=
  box34449_7_gram23_run0_eq

private def box34449_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram23_run0 0 0 3 9 (-45600282120600) false).map Grid.toRows)
private def box34449_7_gram23_left : Option (Grid 11) := box34449_7_gram23_leftRows.map Grid.ofRows
private theorem box34449_7_gram23_left_eq : splitChild? row34449Orientation.signs box34449_7_gram23_run0 0 0 3 9 (-45600282120600) false = box34449_7_gram23_left := by decide +kernel

private def box34449_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram23_run0 0 0 3 9 (-45600282120600) true).map Grid.toRows)
private def box34449_7_gram23_right : Option (Grid 11) := box34449_7_gram23_rightRows.map Grid.ofRows
private theorem box34449_7_gram23_right_eq : splitChild? row34449Orientation.signs box34449_7_gram23_run0 0 0 3 9 (-45600282120600) true = box34449_7_gram23_right := by decide +kernel

private def box34449_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram23_left.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_7_gram24_run0 : Option (Grid 11) := box34449_7_gram24_run0Rows.map Grid.ofRows
private theorem box34449_7_gram24_run0_eq : (box34449_7_gram23_left.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_7_gram24_run0 := by decide +kernel

private theorem box34449_7_gram24_run : box34449_7_gram23_left.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_7_gram24_run0 :=
  box34449_7_gram24_run0_eq

private def box34449_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram24_run0 0 0 1 9 (45600282120599) false).map Grid.toRows)
private def box34449_7_gram24_left : Option (Grid 11) := box34449_7_gram24_leftRows.map Grid.ofRows
private theorem box34449_7_gram24_left_eq : splitChild? row34449Orientation.signs box34449_7_gram24_run0 0 0 1 9 (45600282120599) false = box34449_7_gram24_left := by decide +kernel

private def box34449_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram24_run0 0 0 1 9 (45600282120599) true).map Grid.toRows)
private def box34449_7_gram24_right : Option (Grid 11) := box34449_7_gram24_rightRows.map Grid.ofRows
private theorem box34449_7_gram24_right_eq : splitChild? row34449Orientation.signs box34449_7_gram24_run0 0 0 1 9 (45600282120599) true = box34449_7_gram24_right := by decide +kernel

private def box34449_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram24_left.bind (run row34449Orientation.signs 8 0x70646072703276917391703171959674968196419431))).map Grid.toRows)
private def box34449_7_gram25_run0 : Option (Grid 11) := box34449_7_gram25_run0Rows.map Grid.ofRows
private theorem box34449_7_gram25_run0_eq : (box34449_7_gram24_left.bind (run row34449Orientation.signs 8 0x70646072703276917391703171959674968196419431)) = box34449_7_gram25_run0 := by decide +kernel

private def box34449_7_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram25_run0.bind (run row34449Orientation.signs 3 0x706460727032))).map Grid.toRows)
private def box34449_7_gram25_run8 : Option (Grid 11) := box34449_7_gram25_run8Rows.map Grid.ofRows
private theorem box34449_7_gram25_run8_eq : (box34449_7_gram25_run0.bind (run row34449Orientation.signs 3 0x706460727032)) = box34449_7_gram25_run8 := by decide +kernel

private theorem box34449_7_gram25_run : box34449_7_gram24_left.bind (run row34449Orientation.signs 11 0x70646072703276917391703171959674968196419431) = box34449_7_gram25_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x70646072703276917391703171959674968196419431 box34449_7_gram25_run0_eq (box34449_7_gram25_run8_eq)

def box34449_7_gram25 : Tree 11 := .close 11 0x70646072703276917391703171959674968196419431
private theorem box34449_7_gram25_checked : box34449_7_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram25_run (by decide +kernel)

private def box34449_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram24_right.bind (run row34449Orientation.signs 2 0x90439431))).map Grid.toRows)
private def box34449_7_gram26_run0 : Option (Grid 11) := box34449_7_gram26_run0Rows.map Grid.ofRows
private theorem box34449_7_gram26_run0_eq : (box34449_7_gram24_right.bind (run row34449Orientation.signs 2 0x90439431)) = box34449_7_gram26_run0 := by decide +kernel

private theorem box34449_7_gram26_run : box34449_7_gram24_right.bind (run row34449Orientation.signs 2 0x90439431) = box34449_7_gram26_run0 :=
  box34449_7_gram26_run0_eq

private def box34449_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram26_run0 0 0 1 9 (70943010843551) false).map Grid.toRows)
private def box34449_7_gram26_left : Option (Grid 11) := box34449_7_gram26_leftRows.map Grid.ofRows
private theorem box34449_7_gram26_left_eq : splitChild? row34449Orientation.signs box34449_7_gram26_run0 0 0 1 9 (70943010843551) false = box34449_7_gram26_left := by decide +kernel

private def box34449_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram26_run0 0 0 1 9 (70943010843551) true).map Grid.toRows)
private def box34449_7_gram26_right : Option (Grid 11) := box34449_7_gram26_rightRows.map Grid.ofRows
private theorem box34449_7_gram26_right_eq : splitChild? row34449Orientation.signs box34449_7_gram26_run0 0 0 1 9 (70943010843551) true = box34449_7_gram26_right := by decide +kernel

private def box34449_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram26_left.bind (run row34449Orientation.signs 8 0x60746072769196818671964071949674709394319031))).map Grid.toRows)
private def box34449_7_gram27_run0 : Option (Grid 11) := box34449_7_gram27_run0Rows.map Grid.ofRows
private theorem box34449_7_gram27_run0_eq : (box34449_7_gram26_left.bind (run row34449Orientation.signs 8 0x60746072769196818671964071949674709394319031)) = box34449_7_gram27_run0 := by decide +kernel

private def box34449_7_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram27_run0.bind (run row34449Orientation.signs 3 0x607460727691))).map Grid.toRows)
private def box34449_7_gram27_run8 : Option (Grid 11) := box34449_7_gram27_run8Rows.map Grid.ofRows
private theorem box34449_7_gram27_run8_eq : (box34449_7_gram27_run0.bind (run row34449Orientation.signs 3 0x607460727691)) = box34449_7_gram27_run8 := by decide +kernel

private theorem box34449_7_gram27_run : box34449_7_gram26_left.bind (run row34449Orientation.signs 11 0x60746072769196818671964071949674709394319031) = box34449_7_gram27_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x60746072769196818671964071949674709394319031 box34449_7_gram27_run0_eq (box34449_7_gram27_run8_eq)

def box34449_7_gram27 : Tree 11 := .close 11 0x60746072769196818671964071949674709394319031
private theorem box34449_7_gram27_checked : box34449_7_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram27_run (by decide +kernel)

private def box34449_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram26_right.bind (run row34449Orientation.signs 7 0x92733290927386718791a9819031))).map Grid.toRows)
private def box34449_7_gram28_run0 : Option (Grid 11) := box34449_7_gram28_run0Rows.map Grid.ofRows
private theorem box34449_7_gram28_run0_eq : (box34449_7_gram26_right.bind (run row34449Orientation.signs 7 0x92733290927386718791a9819031)) = box34449_7_gram28_run0 := by decide +kernel

private theorem box34449_7_gram28_run : box34449_7_gram26_right.bind (run row34449Orientation.signs 7 0x92733290927386718791a9819031) = box34449_7_gram28_run0 :=
  box34449_7_gram28_run0_eq

private def box34449_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram28_run0 0 0 3 9 (-70943010843553) false).map Grid.toRows)
private def box34449_7_gram28_left : Option (Grid 11) := box34449_7_gram28_leftRows.map Grid.ofRows
private theorem box34449_7_gram28_left_eq : splitChild? row34449Orientation.signs box34449_7_gram28_run0 0 0 3 9 (-70943010843553) false = box34449_7_gram28_left := by decide +kernel

private def box34449_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram28_run0 0 0 3 9 (-70943010843553) true).map Grid.toRows)
private def box34449_7_gram28_right : Option (Grid 11) := box34449_7_gram28_rightRows.map Grid.ofRows
private theorem box34449_7_gram28_right_eq : splitChild? row34449Orientation.signs box34449_7_gram28_run0 0 0 3 9 (-70943010843553) true = box34449_7_gram28_right := by decide +kernel

private def box34449_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram28_left.bind (run row34449Orientation.signs 8 0x85a686a586916591968186719621213096a8a985719496748793859381939273539194313290))).map Grid.toRows)
private def box34449_7_gram29_run0 : Option (Grid 11) := box34449_7_gram29_run0Rows.map Grid.ofRows
private theorem box34449_7_gram29_run0_eq : (box34449_7_gram28_left.bind (run row34449Orientation.signs 8 0x85a686a586916591968186719621213096a8a985719496748793859381939273539194313290)) = box34449_7_gram29_run0 := by decide +kernel

private def box34449_7_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram29_run0.bind (run row34449Orientation.signs 8 0x85a686a586916591968186719621213096a8a9857194))).map Grid.toRows)
private def box34449_7_gram29_run8 : Option (Grid 11) := box34449_7_gram29_run8Rows.map Grid.ofRows
private theorem box34449_7_gram29_run8_eq : (box34449_7_gram29_run0.bind (run row34449Orientation.signs 8 0x85a686a586916591968186719621213096a8a9857194)) = box34449_7_gram29_run8 := by decide +kernel

private def box34449_7_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram29_run8.bind (run row34449Orientation.signs 3 0x85a686a58691))).map Grid.toRows)
private def box34449_7_gram29_run16 : Option (Grid 11) := box34449_7_gram29_run16Rows.map Grid.ofRows
private theorem box34449_7_gram29_run16_eq : (box34449_7_gram29_run8.bind (run row34449Orientation.signs 3 0x85a686a58691)) = box34449_7_gram29_run16 := by decide +kernel

private theorem box34449_7_gram29_run : box34449_7_gram28_left.bind (run row34449Orientation.signs 19 0x85a686a586916591968186719621213096a8a985719496748793859381939273539194313290) = box34449_7_gram29_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x85a686a586916591968186719621213096a8a985719496748793859381939273539194313290 box34449_7_gram29_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x85a686a586916591968186719621213096a8a9857194 box34449_7_gram29_run8_eq (box34449_7_gram29_run16_eq))

def box34449_7_gram29 : Tree 11 := .close 19 0x85a686a586916591968186719621213096a8a985719496748793859381939273539194313290
private theorem box34449_7_gram29_checked : box34449_7_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram29_run (by decide +kernel)

private def box34449_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram28_right.bind (run row34449Orientation.signs 8 0x9320907470939273907370329431903132909230))).map Grid.toRows)
private def box34449_7_gram30_run0 : Option (Grid 11) := box34449_7_gram30_run0Rows.map Grid.ofRows
private theorem box34449_7_gram30_run0_eq : (box34449_7_gram28_right.bind (run row34449Orientation.signs 8 0x9320907470939273907370329431903132909230)) = box34449_7_gram30_run0 := by decide +kernel

private def box34449_7_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram30_run0.bind (run row34449Orientation.signs 2 0x93209074))).map Grid.toRows)
private def box34449_7_gram30_run8 : Option (Grid 11) := box34449_7_gram30_run8Rows.map Grid.ofRows
private theorem box34449_7_gram30_run8_eq : (box34449_7_gram30_run0.bind (run row34449Orientation.signs 2 0x93209074)) = box34449_7_gram30_run8 := by decide +kernel

private theorem box34449_7_gram30_run : box34449_7_gram28_right.bind (run row34449Orientation.signs 10 0x9320907470939273907370329431903132909230) = box34449_7_gram30_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x9320907470939273907370329431903132909230 box34449_7_gram30_run0_eq (box34449_7_gram30_run8_eq)

def box34449_7_gram30 : Tree 11 := .close 10 0x9320907470939273907370329431903132909230
private theorem box34449_7_gram30_checked : box34449_7_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram30_run (by decide +kernel)

def box34449_7_gram28 : Tree 11 := .split 7 0x92733290927386718791a9819031 3 9 (-70943010843553) box34449_7_gram29 box34449_7_gram30
private theorem box34449_7_gram28_checked : box34449_7_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram28_run box34449_7_gram28_left_eq box34449_7_gram28_right_eq box34449_7_gram29_checked box34449_7_gram30_checked

def box34449_7_gram26 : Tree 11 := .split 2 0x90439431 1 9 (70943010843551) box34449_7_gram27 box34449_7_gram28
private theorem box34449_7_gram26_checked : box34449_7_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram26_run box34449_7_gram26_left_eq box34449_7_gram26_right_eq box34449_7_gram27_checked box34449_7_gram28_checked

def box34449_7_gram24 : Tree 11 := .split 3 0x857376818793 1 9 (45600282120599) box34449_7_gram25 box34449_7_gram26
private theorem box34449_7_gram24_checked : box34449_7_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram24_run box34449_7_gram24_left_eq box34449_7_gram24_right_eq box34449_7_gram25_checked box34449_7_gram26_checked

private def box34449_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram23_right.bind (run row34449Orientation.signs 7 0x4073704370327391703171957593))).map Grid.toRows)
private def box34449_7_gram31_run0 : Option (Grid 11) := box34449_7_gram31_run0Rows.map Grid.ofRows
private theorem box34449_7_gram31_run0_eq : (box34449_7_gram23_right.bind (run row34449Orientation.signs 7 0x4073704370327391703171957593)) = box34449_7_gram31_run0 := by decide +kernel

private theorem box34449_7_gram31_run : box34449_7_gram23_right.bind (run row34449Orientation.signs 7 0x4073704370327391703171957593) = box34449_7_gram31_run0 :=
  box34449_7_gram31_run0_eq

def box34449_7_gram31 : Tree 11 := .close 7 0x4073704370327391703171957593
private theorem box34449_7_gram31_checked : box34449_7_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram31_run (by decide +kernel)

def box34449_7_gram23 : Tree 11 := .split 3 0x719575939073 3 9 (-45600282120600) box34449_7_gram24 box34449_7_gram31
private theorem box34449_7_gram23_checked : box34449_7_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram23_run box34449_7_gram23_left_eq box34449_7_gram23_right_eq box34449_7_gram24_checked box34449_7_gram31_checked

def box34449_7_gram1 : Tree 11 := .split 0 0x0 3 9 (-96285739566505) box34449_7_gram2 box34449_7_gram23
private theorem box34449_7_gram1_checked : box34449_7_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram1_run box34449_7_gram1_left_eq box34449_7_gram1_right_eq box34449_7_gram2_checked box34449_7_gram23_checked

private theorem box34449_7_gram32_run : box34449_7_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_7_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_7_gram0_right

private def box34449_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram0_right 0 0 3 9 (-80222473543511) false).map Grid.toRows)
private def box34449_7_gram32_left : Option (Grid 11) := box34449_7_gram32_leftRows.map Grid.ofRows
private theorem box34449_7_gram32_left_eq : splitChild? row34449Orientation.signs box34449_7_gram0_right 0 0 3 9 (-80222473543511) false = box34449_7_gram32_left := by decide +kernel

private def box34449_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram0_right 0 0 3 9 (-80222473543511) true).map Grid.toRows)
private def box34449_7_gram32_right : Option (Grid 11) := box34449_7_gram32_rightRows.map Grid.ofRows
private theorem box34449_7_gram32_right_eq : splitChild? row34449Orientation.signs box34449_7_gram0_right 0 0 3 9 (-80222473543511) true = box34449_7_gram32_right := by decide +kernel

private theorem box34449_7_gram33_run : box34449_7_gram32_left.bind (run row34449Orientation.signs 0 0x0) = box34449_7_gram32_left :=
  run_from_zero row34449Orientation.signs 0 box34449_7_gram32_left

private def box34449_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram32_left 0 0 1 9 (140226299403202) false).map Grid.toRows)
private def box34449_7_gram33_left : Option (Grid 11) := box34449_7_gram33_leftRows.map Grid.ofRows
private theorem box34449_7_gram33_left_eq : splitChild? row34449Orientation.signs box34449_7_gram32_left 0 0 1 9 (140226299403202) false = box34449_7_gram33_left := by decide +kernel

private def box34449_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram32_left 0 0 1 9 (140226299403202) true).map Grid.toRows)
private def box34449_7_gram33_right : Option (Grid 11) := box34449_7_gram33_rightRows.map Grid.ofRows
private theorem box34449_7_gram33_right_eq : splitChild? row34449Orientation.signs box34449_7_gram32_left 0 0 1 9 (140226299403202) true = box34449_7_gram33_right := by decide +kernel

private def box34449_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram33_left.bind (run row34449Orientation.signs 4 0xa398a195a9819341))).map Grid.toRows)
private def box34449_7_gram34_run0 : Option (Grid 11) := box34449_7_gram34_run0Rows.map Grid.ofRows
private theorem box34449_7_gram34_run0_eq : (box34449_7_gram33_left.bind (run row34449Orientation.signs 4 0xa398a195a9819341)) = box34449_7_gram34_run0 := by decide +kernel

private theorem box34449_7_gram34_run : box34449_7_gram33_left.bind (run row34449Orientation.signs 4 0xa398a195a9819341) = box34449_7_gram34_run0 :=
  box34449_7_gram34_run0_eq

private def box34449_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram34_run0 0 0 3 9 (-114472669318899) false).map Grid.toRows)
private def box34449_7_gram34_left : Option (Grid 11) := box34449_7_gram34_leftRows.map Grid.ofRows
private theorem box34449_7_gram34_left_eq : splitChild? row34449Orientation.signs box34449_7_gram34_run0 0 0 3 9 (-114472669318899) false = box34449_7_gram34_left := by decide +kernel

private def box34449_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram34_run0 0 0 3 9 (-114472669318899) true).map Grid.toRows)
private def box34449_7_gram34_right : Option (Grid 11) := box34449_7_gram34_rightRows.map Grid.ofRows
private theorem box34449_7_gram34_right_eq : splitChild? row34449Orientation.signs box34449_7_gram34_run0 0 0 3 9 (-114472669318899) true = box34449_7_gram34_right := by decide +kernel

private def box34449_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram34_left.bind (run row34449Orientation.signs 8 0x7620706460727062768160818790704386a170417398a195719380939083a95390419431))).map Grid.toRows)
private def box34449_7_gram35_run0 : Option (Grid 11) := box34449_7_gram35_run0Rows.map Grid.ofRows
private theorem box34449_7_gram35_run0_eq : (box34449_7_gram34_left.bind (run row34449Orientation.signs 8 0x7620706460727062768160818790704386a170417398a195719380939083a95390419431)) = box34449_7_gram35_run0 := by decide +kernel

private def box34449_7_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram35_run0.bind (run row34449Orientation.signs 8 0x7620706460727062768160818790704386a17041))).map Grid.toRows)
private def box34449_7_gram35_run8 : Option (Grid 11) := box34449_7_gram35_run8Rows.map Grid.ofRows
private theorem box34449_7_gram35_run8_eq : (box34449_7_gram35_run0.bind (run row34449Orientation.signs 8 0x7620706460727062768160818790704386a17041)) = box34449_7_gram35_run8 := by decide +kernel

private def box34449_7_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram35_run8.bind (run row34449Orientation.signs 2 0x76207064))).map Grid.toRows)
private def box34449_7_gram35_run16 : Option (Grid 11) := box34449_7_gram35_run16Rows.map Grid.ofRows
private theorem box34449_7_gram35_run16_eq : (box34449_7_gram35_run8.bind (run row34449Orientation.signs 2 0x76207064)) = box34449_7_gram35_run16 := by decide +kernel

private theorem box34449_7_gram35_run : box34449_7_gram34_left.bind (run row34449Orientation.signs 18 0x7620706460727062768160818790704386a170417398a195719380939083a95390419431) = box34449_7_gram35_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x7620706460727062768160818790704386a170417398a195719380939083a95390419431 box34449_7_gram35_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x7620706460727062768160818790704386a17041 box34449_7_gram35_run8_eq (box34449_7_gram35_run16_eq))

def box34449_7_gram35 : Tree 11 := .close 18 0x7620706460727062768160818790704386a170417398a195719380939083a95390419431
private theorem box34449_7_gram35_checked : box34449_7_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram35_run (by decide +kernel)

private def box34449_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram34_right.bind (run row34449Orientation.signs 3 0x857382738793))).map Grid.toRows)
private def box34449_7_gram36_run0 : Option (Grid 11) := box34449_7_gram36_run0Rows.map Grid.ofRows
private theorem box34449_7_gram36_run0_eq : (box34449_7_gram34_right.bind (run row34449Orientation.signs 3 0x857382738793)) = box34449_7_gram36_run0 := by decide +kernel

private theorem box34449_7_gram36_run : box34449_7_gram34_right.bind (run row34449Orientation.signs 3 0x857382738793) = box34449_7_gram36_run0 :=
  box34449_7_gram36_run0_eq

private def box34449_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram36_run0 0 0 1 9 (118256019484853) false).map Grid.toRows)
private def box34449_7_gram36_left : Option (Grid 11) := box34449_7_gram36_leftRows.map Grid.ofRows
private theorem box34449_7_gram36_left_eq : splitChild? row34449Orientation.signs box34449_7_gram36_run0 0 0 1 9 (118256019484853) false = box34449_7_gram36_left := by decide +kernel

private def box34449_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram36_run0 0 0 1 9 (118256019484853) true).map Grid.toRows)
private def box34449_7_gram36_right : Option (Grid 11) := box34449_7_gram36_rightRows.map Grid.ofRows
private theorem box34449_7_gram36_right_eq : splitChild? row34449Orientation.signs box34449_7_gram36_run0 0 0 1 9 (118256019484853) true = box34449_7_gram36_right := by decide +kernel

private def box34449_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram36_left.bind (run row34449Orientation.signs 4 0x9051504154919431))).map Grid.toRows)
private def box34449_7_gram37_run0 : Option (Grid 11) := box34449_7_gram37_run0Rows.map Grid.ofRows
private theorem box34449_7_gram37_run0_eq : (box34449_7_gram36_left.bind (run row34449Orientation.signs 4 0x9051504154919431)) = box34449_7_gram37_run0 := by decide +kernel

private theorem box34449_7_gram37_run : box34449_7_gram36_left.bind (run row34449Orientation.signs 4 0x9051504154919431) = box34449_7_gram37_run0 :=
  box34449_7_gram37_run0_eq

private def box34449_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram37_run0 0 0 3 9 (-97347571431205) false).map Grid.toRows)
private def box34449_7_gram37_left : Option (Grid 11) := box34449_7_gram37_leftRows.map Grid.ofRows
private theorem box34449_7_gram37_left_eq : splitChild? row34449Orientation.signs box34449_7_gram37_run0 0 0 3 9 (-97347571431205) false = box34449_7_gram37_left := by decide +kernel

private def box34449_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram37_run0 0 0 3 9 (-97347571431205) true).map Grid.toRows)
private def box34449_7_gram37_right : Option (Grid 11) := box34449_7_gram37_rightRows.map Grid.ofRows
private theorem box34449_7_gram37_right_eq : splitChild? row34449Orientation.signs box34449_7_gram37_run0 0 0 3 9 (-97347571431205) true = box34449_7_gram37_right := by decide +kernel

private def box34449_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram37_left.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a39886a565748093a953706276816081905150418793859375938093549190419431))).map Grid.toRows)
private def box34449_7_gram38_run0 : Option (Grid 11) := box34449_7_gram38_run0Rows.map Grid.ofRows
private theorem box34449_7_gram38_run0_eq : (box34449_7_gram37_left.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a39886a565748093a953706276816081905150418793859375938093549190419431)) = box34449_7_gram38_run0 := by decide +kernel

private def box34449_7_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run0.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a39886a565748093a9537062768160819051))).map Grid.toRows)
private def box34449_7_gram38_run8 : Option (Grid 11) := box34449_7_gram38_run8Rows.map Grid.ofRows
private theorem box34449_7_gram38_run8_eq : (box34449_7_gram38_run0.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a39886a565748093a9537062768160819051)) = box34449_7_gram38_run8 := by decide +kernel

private def box34449_7_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run8.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a398))).map Grid.toRows)
private def box34449_7_gram38_run16 : Option (Grid 11) := box34449_7_gram38_run16Rows.map Grid.ofRows
private theorem box34449_7_gram38_run16_eq : (box34449_7_gram38_run8.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a398)) = box34449_7_gram38_run16 := by decide +kernel

private def box34449_7_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run16.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a565747062))).map Grid.toRows)
private def box34449_7_gram38_run24 : Option (Grid 11) := box34449_7_gram38_run24Rows.map Grid.ofRows
private theorem box34449_7_gram38_run24_eq : (box34449_7_gram38_run16.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a565747062)) = box34449_7_gram38_run24 := by decide +kernel

private def box34449_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run24.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a953))).map Grid.toRows)
private def box34449_7_gram38_run32 : Option (Grid 11) := box34449_7_gram38_run32Rows.map Grid.ofRows
private theorem box34449_7_gram38_run32_eq : (box34449_7_gram38_run24.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a953)) = box34449_7_gram38_run32 := by decide +kernel

private def box34449_7_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run32.bind (run row34449Orientation.signs 8 0x873282613261879021808270634061203210219760749054927382739073807381436072706254917681602187908490218094708270714032106074907380737062))).map Grid.toRows)
private def box34449_7_gram38_run40 : Option (Grid 11) := box34449_7_gram38_run40Rows.map Grid.ofRows
private theorem box34449_7_gram38_run40_eq : (box34449_7_gram38_run32.bind (run row34449Orientation.signs 8 0x873282613261879021808270634061203210219760749054927382739073807381436072706254917681602187908490218094708270714032106074907380737062)) = box34449_7_gram38_run40 := by decide +kernel

private def box34449_7_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run40.bind (run row34449Orientation.signs 8 0x8732826132618790218082706340612032102197607490549273827390738073814360727062549176816021879084902180))).map Grid.toRows)
private def box34449_7_gram38_run48 : Option (Grid 11) := box34449_7_gram38_run48Rows.map Grid.ofRows
private theorem box34449_7_gram38_run48_eq : (box34449_7_gram38_run40.bind (run row34449Orientation.signs 8 0x8732826132618790218082706340612032102197607490549273827390738073814360727062549176816021879084902180)) = box34449_7_gram38_run48 := by decide +kernel

private def box34449_7_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run48.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143))).map Grid.toRows)
private def box34449_7_gram38_run56 : Option (Grid 11) := box34449_7_gram38_run56Rows.map Grid.ofRows
private theorem box34449_7_gram38_run56_eq : (box34449_7_gram38_run48.bind (run row34449Orientation.signs 8 0x87328261326187902180827063406120321021976074905492738273907380738143)) = box34449_7_gram38_run56 := by decide +kernel

private def box34449_7_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run56.bind (run row34449Orientation.signs 8 0x873282613261879021808270634061203210))).map Grid.toRows)
private def box34449_7_gram38_run64 : Option (Grid 11) := box34449_7_gram38_run64Rows.map Grid.ofRows
private theorem box34449_7_gram38_run64_eq : (box34449_7_gram38_run56.bind (run row34449Orientation.signs 8 0x873282613261879021808270634061203210)) = box34449_7_gram38_run64 := by decide +kernel

private def box34449_7_gram38_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram38_run64.bind (run row34449Orientation.signs 1 0x8732))).map Grid.toRows)
private def box34449_7_gram38_run72 : Option (Grid 11) := box34449_7_gram38_run72Rows.map Grid.ofRows
private theorem box34449_7_gram38_run72_eq : (box34449_7_gram38_run64.bind (run row34449Orientation.signs 1 0x8732)) = box34449_7_gram38_run72 := by decide +kernel

private theorem box34449_7_gram38_run : box34449_7_gram37_left.bind (run row34449Orientation.signs 73 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a39886a565748093a953706276816081905150418793859375938093549190419431) = box34449_7_gram38_run72 :=
  run_from_eq row34449Orientation.signs 8 65 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a39886a565748093a953706276816081905150418793859375938093549190419431 box34449_7_gram38_run0_eq (run_from_eq row34449Orientation.signs 8 57 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a39886a565748093a9537062768160819051 box34449_7_gram38_run8_eq (run_from_eq row34449Orientation.signs 8 49 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a398 box34449_7_gram38_run16_eq (run_from_eq row34449Orientation.signs 8 41 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a565747062 box34449_7_gram38_run24_eq (run_from_eq row34449Orientation.signs 8 33 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a953 box34449_7_gram38_run32_eq (run_from_eq row34449Orientation.signs 8 25 0x873282613261879021808270634061203210219760749054927382739073807381436072706254917681602187908490218094708270714032106074907380737062 box34449_7_gram38_run40_eq (run_from_eq row34449Orientation.signs 8 17 0x8732826132618790218082706340612032102197607490549273827390738073814360727062549176816021879084902180 box34449_7_gram38_run48_eq (run_from_eq row34449Orientation.signs 8 9 0x87328261326187902180827063406120321021976074905492738273907380738143 box34449_7_gram38_run56_eq (run_from_eq row34449Orientation.signs 8 1 0x873282613261879021808270634061203210 box34449_7_gram38_run64_eq (box34449_7_gram38_run72_eq)))))))))

def box34449_7_gram38 : Tree 11 := .close 73 0x87328261326187902180827063406120321021976074905492738273907380738143607270625491768160218790849021809470827071403210607490738073706286a17681608186a5a19565748093a9535491768190419470216086a5657470625491768160819041704171809470a39886a565748093a953706276816081905150418793859375938093549190419431
private theorem box34449_7_gram38_checked : box34449_7_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram38_run (by decide +kernel)

private def box34449_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram37_right.bind (run row34449Orientation.signs 8 0x762060747064607270627681608186a5657470548093768190417195879385937593))).map Grid.toRows)
private def box34449_7_gram39_run0 : Option (Grid 11) := box34449_7_gram39_run0Rows.map Grid.ofRows
private theorem box34449_7_gram39_run0_eq : (box34449_7_gram37_right.bind (run row34449Orientation.signs 8 0x762060747064607270627681608186a5657470548093768190417195879385937593)) = box34449_7_gram39_run0 := by decide +kernel

private def box34449_7_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram39_run0.bind (run row34449Orientation.signs 8 0x762060747064607270627681608186a56574))).map Grid.toRows)
private def box34449_7_gram39_run8 : Option (Grid 11) := box34449_7_gram39_run8Rows.map Grid.ofRows
private theorem box34449_7_gram39_run8_eq : (box34449_7_gram39_run0.bind (run row34449Orientation.signs 8 0x762060747064607270627681608186a56574)) = box34449_7_gram39_run8 := by decide +kernel

private def box34449_7_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram39_run8.bind (run row34449Orientation.signs 1 0x7620))).map Grid.toRows)
private def box34449_7_gram39_run16 : Option (Grid 11) := box34449_7_gram39_run16Rows.map Grid.ofRows
private theorem box34449_7_gram39_run16_eq : (box34449_7_gram39_run8.bind (run row34449Orientation.signs 1 0x7620)) = box34449_7_gram39_run16 := by decide +kernel

private theorem box34449_7_gram39_run : box34449_7_gram37_right.bind (run row34449Orientation.signs 17 0x762060747064607270627681608186a5657470548093768190417195879385937593) = box34449_7_gram39_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x762060747064607270627681608186a5657470548093768190417195879385937593 box34449_7_gram39_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x762060747064607270627681608186a56574 box34449_7_gram39_run8_eq (box34449_7_gram39_run16_eq))

def box34449_7_gram39 : Tree 11 := .close 17 0x762060747064607270627681608186a5657470548093768190417195879385937593
private theorem box34449_7_gram39_checked : box34449_7_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram39_run (by decide +kernel)

def box34449_7_gram37 : Tree 11 := .split 4 0x9051504154919431 3 9 (-97347571431205) box34449_7_gram38 box34449_7_gram39
private theorem box34449_7_gram37_checked : box34449_7_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram37_run box34449_7_gram37_left_eq box34449_7_gram37_right_eq box34449_7_gram38_checked box34449_7_gram39_checked

private def box34449_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram36_right.bind (run row34449Orientation.signs 8 0x8061602121806120608782a62186809386a16081a26190515041a195809390435491a98190419431))).map Grid.toRows)
private def box34449_7_gram40_run0 : Option (Grid 11) := box34449_7_gram40_run0Rows.map Grid.ofRows
private theorem box34449_7_gram40_run0_eq : (box34449_7_gram36_right.bind (run row34449Orientation.signs 8 0x8061602121806120608782a62186809386a16081a26190515041a195809390435491a98190419431)) = box34449_7_gram40_run0 := by decide +kernel

private def box34449_7_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram40_run0.bind (run row34449Orientation.signs 8 0x8061602121806120608782a62186809386a16081a2619051))).map Grid.toRows)
private def box34449_7_gram40_run8 : Option (Grid 11) := box34449_7_gram40_run8Rows.map Grid.ofRows
private theorem box34449_7_gram40_run8_eq : (box34449_7_gram40_run0.bind (run row34449Orientation.signs 8 0x8061602121806120608782a62186809386a16081a2619051)) = box34449_7_gram40_run8 := by decide +kernel

private def box34449_7_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram40_run8.bind (run row34449Orientation.signs 4 0x8061602121806120))).map Grid.toRows)
private def box34449_7_gram40_run16 : Option (Grid 11) := box34449_7_gram40_run16Rows.map Grid.ofRows
private theorem box34449_7_gram40_run16_eq : (box34449_7_gram40_run8.bind (run row34449Orientation.signs 4 0x8061602121806120)) = box34449_7_gram40_run16 := by decide +kernel

private theorem box34449_7_gram40_run : box34449_7_gram36_right.bind (run row34449Orientation.signs 20 0x8061602121806120608782a62186809386a16081a26190515041a195809390435491a98190419431) = box34449_7_gram40_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x8061602121806120608782a62186809386a16081a26190515041a195809390435491a98190419431 box34449_7_gram40_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x8061602121806120608782a62186809386a16081a2619051 box34449_7_gram40_run8_eq (box34449_7_gram40_run16_eq))

def box34449_7_gram40 : Tree 11 := .close 20 0x8061602121806120608782a62186809386a16081a26190515041a195809390435491a98190419431
private theorem box34449_7_gram40_checked : box34449_7_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram40_run (by decide +kernel)

def box34449_7_gram36 : Tree 11 := .split 3 0x857382738793 1 9 (118256019484853) box34449_7_gram37 box34449_7_gram40
private theorem box34449_7_gram36_checked : box34449_7_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram36_run box34449_7_gram36_left_eq box34449_7_gram36_right_eq box34449_7_gram37_checked box34449_7_gram40_checked

def box34449_7_gram34 : Tree 11 := .split 4 0xa398a195a9819341 3 9 (-114472669318899) box34449_7_gram35 box34449_7_gram36
private theorem box34449_7_gram34_checked : box34449_7_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram34_run box34449_7_gram34_left_eq box34449_7_gram34_right_eq box34449_7_gram35_checked box34449_7_gram36_checked

private def box34449_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram33_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_7_gram41_run0 : Option (Grid 11) := box34449_7_gram41_run0Rows.map Grid.ofRows
private theorem box34449_7_gram41_run0_eq : (box34449_7_gram33_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_7_gram41_run0 := by decide +kernel

private theorem box34449_7_gram41_run : box34449_7_gram33_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_7_gram41_run0 :=
  box34449_7_gram41_run0_eq

def box34449_7_gram41 : Tree 11 := .close 1 0x9031
private theorem box34449_7_gram41_checked : box34449_7_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram41_run (by decide +kernel)

def box34449_7_gram33 : Tree 11 := .split 0 0x0 1 9 (140226299403202) box34449_7_gram34 box34449_7_gram41
private theorem box34449_7_gram33_checked : box34449_7_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram33_run box34449_7_gram33_left_eq box34449_7_gram33_right_eq box34449_7_gram34_checked box34449_7_gram41_checked

private def box34449_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram32_right.bind (run row34449Orientation.signs 5 0x50735297759392739073))).map Grid.toRows)
private def box34449_7_gram42_run0 : Option (Grid 11) := box34449_7_gram42_run0Rows.map Grid.ofRows
private theorem box34449_7_gram42_run0_eq : (box34449_7_gram32_right.bind (run row34449Orientation.signs 5 0x50735297759392739073)) = box34449_7_gram42_run0 := by decide +kernel

private theorem box34449_7_gram42_run : box34449_7_gram32_right.bind (run row34449Orientation.signs 5 0x50735297759392739073) = box34449_7_gram42_run0 :=
  box34449_7_gram42_run0_eq

private def box34449_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram42_run0 0 0 1 9 (146971197012409) false).map Grid.toRows)
private def box34449_7_gram42_left : Option (Grid 11) := box34449_7_gram42_leftRows.map Grid.ofRows
private theorem box34449_7_gram42_left_eq : splitChild? row34449Orientation.signs box34449_7_gram42_run0 0 0 1 9 (146971197012409) false = box34449_7_gram42_left := by decide +kernel

private def box34449_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram42_run0 0 0 1 9 (146971197012409) true).map Grid.toRows)
private def box34449_7_gram42_right : Option (Grid 11) := box34449_7_gram42_rightRows.map Grid.ofRows
private theorem box34449_7_gram42_right_eq : splitChild? row34449Orientation.signs box34449_7_gram42_run0 0 0 1 9 (146971197012409) true = box34449_7_gram42_right := by decide +kernel

private def box34449_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram42_left.bind (run row34449Orientation.signs 3 0xa195a9819051))).map Grid.toRows)
private def box34449_7_gram43_run0 : Option (Grid 11) := box34449_7_gram43_run0Rows.map Grid.ofRows
private theorem box34449_7_gram43_run0_eq : (box34449_7_gram42_left.bind (run row34449Orientation.signs 3 0xa195a9819051)) = box34449_7_gram43_run0 := by decide +kernel

private theorem box34449_7_gram43_run : box34449_7_gram42_left.bind (run row34449Orientation.signs 3 0xa195a9819051) = box34449_7_gram43_run0 :=
  box34449_7_gram43_run0_eq

private def box34449_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram43_run0 0 0 3 9 (-37568649109103) false).map Grid.toRows)
private def box34449_7_gram43_left : Option (Grid 11) := box34449_7_gram43_leftRows.map Grid.ofRows
private theorem box34449_7_gram43_left_eq : splitChild? row34449Orientation.signs box34449_7_gram43_run0 0 0 3 9 (-37568649109103) false = box34449_7_gram43_left := by decide +kernel

private def box34449_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram43_run0 0 0 3 9 (-37568649109103) true).map Grid.toRows)
private def box34449_7_gram43_right : Option (Grid 11) := box34449_7_gram43_rightRows.map Grid.ofRows
private theorem box34449_7_gram43_right_eq : splitChild? row34449Orientation.signs box34449_7_gram43_run0 0 0 3 9 (-37568649109103) true = box34449_7_gram43_right := by decide +kernel

private def box34449_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram43_left.bind (run row34449Orientation.signs 4 0xa985859385738793))).map Grid.toRows)
private def box34449_7_gram44_run0 : Option (Grid 11) := box34449_7_gram44_run0Rows.map Grid.ofRows
private theorem box34449_7_gram44_run0_eq : (box34449_7_gram43_left.bind (run row34449Orientation.signs 4 0xa985859385738793)) = box34449_7_gram44_run0 := by decide +kernel

private theorem box34449_7_gram44_run : box34449_7_gram43_left.bind (run row34449Orientation.signs 4 0xa985859385738793) = box34449_7_gram44_run0 :=
  box34449_7_gram44_run0_eq

private def box34449_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram44_run0 0 0 1 9 (121628468289456) false).map Grid.toRows)
private def box34449_7_gram44_left : Option (Grid 11) := box34449_7_gram44_leftRows.map Grid.ofRows
private theorem box34449_7_gram44_left_eq : splitChild? row34449Orientation.signs box34449_7_gram44_run0 0 0 1 9 (121628468289456) false = box34449_7_gram44_left := by decide +kernel

private def box34449_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram44_run0 0 0 1 9 (121628468289456) true).map Grid.toRows)
private def box34449_7_gram44_right : Option (Grid 11) := box34449_7_gram44_rightRows.map Grid.ofRows
private theorem box34449_7_gram44_right_eq : splitChild? row34449Orientation.signs box34449_7_gram44_run0 0 0 1 9 (121628468289456) true = box34449_7_gram44_right := by decide +kernel

private def box34449_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram44_left.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a26132902130a195927390737032a9813290a195927390737032a9819031329090419431))).map Grid.toRows)
private def box34449_7_gram45_run0 : Option (Grid 11) := box34449_7_gram45_run0Rows.map Grid.ofRows
private theorem box34449_7_gram45_run0_eq : (box34449_7_gram44_left.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a26132902130a195927390737032a9813290a195927390737032a9819031329090419431)) = box34449_7_gram45_run0 := by decide +kernel

private def box34449_7_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram45_run0.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a26132902130a195927390737032a9813290a195))).map Grid.toRows)
private def box34449_7_gram45_run8 : Option (Grid 11) := box34449_7_gram45_run8Rows.map Grid.ofRows
private theorem box34449_7_gram45_run8_eq : (box34449_7_gram45_run0.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a26132902130a195927390737032a9813290a195)) = box34449_7_gram45_run8 := by decide +kernel

private def box34449_7_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram45_run8.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a2613290))).map Grid.toRows)
private def box34449_7_gram45_run16 : Option (Grid 11) := box34449_7_gram45_run16Rows.map Grid.ofRows
private theorem box34449_7_gram45_run16_eq : (box34449_7_gram45_run8.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a2613290)) = box34449_7_gram45_run16 := by decide +kernel

private def box34449_7_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram45_run16.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921))).map Grid.toRows)
private def box34449_7_gram45_run24 : Option (Grid 11) := box34449_7_gram45_run24Rows.map Grid.ofRows
private theorem box34449_7_gram45_run24_eq : (box34449_7_gram45_run16.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921)) = box34449_7_gram45_run24 := by decide +kernel

private def box34449_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram45_run24.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1))).map Grid.toRows)
private def box34449_7_gram45_run32 : Option (Grid 11) := box34449_7_gram45_run32Rows.map Grid.ofRows
private theorem box34449_7_gram45_run32_eq : (box34449_7_gram45_run24.bind (run row34449Orientation.signs 8 0x82612130321021a8218682a5a19582939273527386a1)) = box34449_7_gram45_run32 := by decide +kernel

private def box34449_7_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram45_run32.bind (run row34449Orientation.signs 3 0x826121303210))).map Grid.toRows)
private def box34449_7_gram45_run40 : Option (Grid 11) := box34449_7_gram45_run40Rows.map Grid.ofRows
private theorem box34449_7_gram45_run40_eq : (box34449_7_gram45_run32.bind (run row34449Orientation.signs 3 0x826121303210)) = box34449_7_gram45_run40 := by decide +kernel

private theorem box34449_7_gram45_run : box34449_7_gram44_left.bind (run row34449Orientation.signs 43 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a26132902130a195927390737032a9813290a195927390737032a9819031329090419431) = box34449_7_gram45_run40 :=
  run_from_eq row34449Orientation.signs 8 35 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a26132902130a195927390737032a9813290a195927390737032a9819031329090419431 box34449_7_gram45_run0_eq (run_from_eq row34449Orientation.signs 8 27 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a26132902130a195927390737032a9813290a195 box34449_7_gram45_run8_eq (run_from_eq row34449Orientation.signs 8 19 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a2613290 box34449_7_gram45_run16_eq (run_from_eq row34449Orientation.signs 8 11 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921 box34449_7_gram45_run24_eq (run_from_eq row34449Orientation.signs 8 3 0x82612130321021a8218682a5a19582939273527386a1 box34449_7_gram45_run32_eq (box34449_7_gram45_run40_eq)))))

def box34449_7_gram45 : Tree 11 := .close 43 0x82612130321021a8218682a5a19582939273527386a1a291a981a261a9212130a195a261a921329021309273827390737032a26132902130a195927390737032a9813290a195927390737032a9819031329090419431
private theorem box34449_7_gram45_checked : box34449_7_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram45_run (by decide +kernel)

private def box34449_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram44_right.bind (run row34449Orientation.signs 8 0x8073807270627681608182612130321082a621868093827386a1a2613270a19570545491a981945194319031))).map Grid.toRows)
private def box34449_7_gram46_run0 : Option (Grid 11) := box34449_7_gram46_run0Rows.map Grid.ofRows
private theorem box34449_7_gram46_run0_eq : (box34449_7_gram44_right.bind (run row34449Orientation.signs 8 0x8073807270627681608182612130321082a621868093827386a1a2613270a19570545491a981945194319031)) = box34449_7_gram46_run0 := by decide +kernel

private def box34449_7_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram46_run0.bind (run row34449Orientation.signs 8 0x8073807270627681608182612130321082a621868093827386a1a261))).map Grid.toRows)
private def box34449_7_gram46_run8 : Option (Grid 11) := box34449_7_gram46_run8Rows.map Grid.ofRows
private theorem box34449_7_gram46_run8_eq : (box34449_7_gram46_run0.bind (run row34449Orientation.signs 8 0x8073807270627681608182612130321082a621868093827386a1a261)) = box34449_7_gram46_run8 := by decide +kernel

private def box34449_7_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram46_run8.bind (run row34449Orientation.signs 6 0x807380727062768160818261))).map Grid.toRows)
private def box34449_7_gram46_run16 : Option (Grid 11) := box34449_7_gram46_run16Rows.map Grid.ofRows
private theorem box34449_7_gram46_run16_eq : (box34449_7_gram46_run8.bind (run row34449Orientation.signs 6 0x807380727062768160818261)) = box34449_7_gram46_run16 := by decide +kernel

private theorem box34449_7_gram46_run : box34449_7_gram44_right.bind (run row34449Orientation.signs 22 0x8073807270627681608182612130321082a621868093827386a1a2613270a19570545491a981945194319031) = box34449_7_gram46_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x8073807270627681608182612130321082a621868093827386a1a2613270a19570545491a981945194319031 box34449_7_gram46_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x8073807270627681608182612130321082a621868093827386a1a261 box34449_7_gram46_run8_eq (box34449_7_gram46_run16_eq))

def box34449_7_gram46 : Tree 11 := .close 22 0x8073807270627681608182612130321082a621868093827386a1a2613270a19570545491a981945194319031
private theorem box34449_7_gram46_checked : box34449_7_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram46_run (by decide +kernel)

def box34449_7_gram44 : Tree 11 := .split 4 0xa985859385738793 1 9 (121628468289456) box34449_7_gram45 box34449_7_gram46
private theorem box34449_7_gram44_checked : box34449_7_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram44_run box34449_7_gram44_left_eq box34449_7_gram44_right_eq box34449_7_gram45_checked box34449_7_gram46_checked

private def box34449_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram43_right.bind (run row34449Orientation.signs 8 0x21a55273a162a261a2512130321021939273527332907593927390739031))).map Grid.toRows)
private def box34449_7_gram47_run0 : Option (Grid 11) := box34449_7_gram47_run0Rows.map Grid.ofRows
private theorem box34449_7_gram47_run0_eq : (box34449_7_gram43_right.bind (run row34449Orientation.signs 8 0x21a55273a162a261a2512130321021939273527332907593927390739031)) = box34449_7_gram47_run0 := by decide +kernel

private def box34449_7_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram47_run0.bind (run row34449Orientation.signs 7 0x21a55273a162a261a25121303210))).map Grid.toRows)
private def box34449_7_gram47_run8 : Option (Grid 11) := box34449_7_gram47_run8Rows.map Grid.ofRows
private theorem box34449_7_gram47_run8_eq : (box34449_7_gram47_run0.bind (run row34449Orientation.signs 7 0x21a55273a162a261a25121303210)) = box34449_7_gram47_run8 := by decide +kernel

private theorem box34449_7_gram47_run : box34449_7_gram43_right.bind (run row34449Orientation.signs 15 0x21a55273a162a261a2512130321021939273527332907593927390739031) = box34449_7_gram47_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x21a55273a162a261a2512130321021939273527332907593927390739031 box34449_7_gram47_run0_eq (box34449_7_gram47_run8_eq)

def box34449_7_gram47 : Tree 11 := .close 15 0x21a55273a162a261a2512130321021939273527332907593927390739031
private theorem box34449_7_gram47_checked : box34449_7_gram47.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram47_run (by decide +kernel)

def box34449_7_gram43 : Tree 11 := .split 3 0xa195a9819051 3 9 (-37568649109103) box34449_7_gram44 box34449_7_gram47
private theorem box34449_7_gram43_checked : box34449_7_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box34449_7_gram43_run box34449_7_gram43_left_eq box34449_7_gram43_right_eq box34449_7_gram44_checked box34449_7_gram47_checked

private def box34449_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram42_right.bind (run row34449Orientation.signs 8 0xa195a951a195a981a951a1955491a9819451))).map Grid.toRows)
private def box34449_7_gram48_run0 : Option (Grid 11) := box34449_7_gram48_run0Rows.map Grid.ofRows
private theorem box34449_7_gram48_run0_eq : (box34449_7_gram42_right.bind (run row34449Orientation.signs 8 0xa195a951a195a981a951a1955491a9819451)) = box34449_7_gram48_run0 := by decide +kernel

private def box34449_7_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram48_run0.bind (run row34449Orientation.signs 1 0xa195))).map Grid.toRows)
private def box34449_7_gram48_run8 : Option (Grid 11) := box34449_7_gram48_run8Rows.map Grid.ofRows
private theorem box34449_7_gram48_run8_eq : (box34449_7_gram48_run0.bind (run row34449Orientation.signs 1 0xa195)) = box34449_7_gram48_run8 := by decide +kernel

private theorem box34449_7_gram48_run : box34449_7_gram42_right.bind (run row34449Orientation.signs 9 0xa195a951a195a981a951a1955491a9819451) = box34449_7_gram48_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0xa195a951a195a981a951a1955491a9819451 box34449_7_gram48_run0_eq (box34449_7_gram48_run8_eq)

private def box34449_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram48_run8 0 0 3 9 (-37568649109103) false).map Grid.toRows)
private def box34449_7_gram48_left : Option (Grid 11) := box34449_7_gram48_leftRows.map Grid.ofRows
private theorem box34449_7_gram48_left_eq : splitChild? row34449Orientation.signs box34449_7_gram48_run8 0 0 3 9 (-37568649109103) false = box34449_7_gram48_left := by decide +kernel

private def box34449_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_7_gram48_run8 0 0 3 9 (-37568649109103) true).map Grid.toRows)
private def box34449_7_gram48_right : Option (Grid 11) := box34449_7_gram48_rightRows.map Grid.ofRows
private theorem box34449_7_gram48_right_eq : splitChild? row34449Orientation.signs box34449_7_gram48_run8 0 0 3 9 (-37568649109103) true = box34449_7_gram48_right := by decide +kernel

private def box34449_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram48_left.bind (run row34449Orientation.signs 8 0x70646072706276816081705487938093904386a19041))).map Grid.toRows)
private def box34449_7_gram49_run0 : Option (Grid 11) := box34449_7_gram49_run0Rows.map Grid.ofRows
private theorem box34449_7_gram49_run0_eq : (box34449_7_gram48_left.bind (run row34449Orientation.signs 8 0x70646072706276816081705487938093904386a19041)) = box34449_7_gram49_run0 := by decide +kernel

private def box34449_7_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram49_run0.bind (run row34449Orientation.signs 3 0x706460727062))).map Grid.toRows)
private def box34449_7_gram49_run8 : Option (Grid 11) := box34449_7_gram49_run8Rows.map Grid.ofRows
private theorem box34449_7_gram49_run8_eq : (box34449_7_gram49_run0.bind (run row34449Orientation.signs 3 0x706460727062)) = box34449_7_gram49_run8 := by decide +kernel

private theorem box34449_7_gram49_run : box34449_7_gram48_left.bind (run row34449Orientation.signs 11 0x70646072706276816081705487938093904386a19041) = box34449_7_gram49_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x70646072706276816081705487938093904386a19041 box34449_7_gram49_run0_eq (box34449_7_gram49_run8_eq)

def box34449_7_gram49 : Tree 11 := .close 11 0x70646072706276816081705487938093904386a19041
private theorem box34449_7_gram49_checked : box34449_7_gram49.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box34449_7_gram49_run (by decide +kernel)

private def box34449_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram48_right.bind (run row34449Orientation.signs 8 0x7620608470648463864360727681634071406310706460727681715470548793759386a1))).map Grid.toRows)
private def box34449_7_gram50_run0 : Option (Grid 11) := box34449_7_gram50_run0Rows.map Grid.ofRows
private theorem box34449_7_gram50_run0_eq : (box34449_7_gram48_right.bind (run row34449Orientation.signs 8 0x7620608470648463864360727681634071406310706460727681715470548793759386a1)) = box34449_7_gram50_run0 := by decide +kernel

private def box34449_7_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram50_run0.bind (run row34449Orientation.signs 8 0x7620608470648463864360727681634071406310))).map Grid.toRows)
private def box34449_7_gram50_run8 : Option (Grid 11) := box34449_7_gram50_run8Rows.map Grid.ofRows
private theorem box34449_7_gram50_run8_eq : (box34449_7_gram50_run0.bind (run row34449Orientation.signs 8 0x7620608470648463864360727681634071406310)) = box34449_7_gram50_run8 := by decide +kernel

private def box34449_7_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_7_gram50_run8.bind (run row34449Orientation.signs 2 0x76206084))).map Grid.toRows)
private def box34449_7_gram50_run16 : Option (Grid 11) := box34449_7_gram50_run16Rows.map Grid.ofRows
private theorem box34449_7_gram50_run16_eq : (box34449_7_gram50_run8.bind (run row34449Orientation.signs 2 0x76206084)) = box34449_7_gram50_run16 := by decide +kernel

private theorem box34449_7_gram50_run : box34449_7_gram48_right.bind (run row34449Orientation.signs 18 0x7620608470648463864360727681634071406310706460727681715470548793759386a1) = box34449_7_gram50_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x7620608470648463864360727681634071406310706460727681715470548793759386a1 box34449_7_gram50_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x7620608470648463864360727681634071406310 box34449_7_gram50_run8_eq (box34449_7_gram50_run16_eq))

def box34449_7_gram50 : Tree 11 := .close 18 0x7620608470648463864360727681634071406310706460727681715470548793759386a1
private theorem box34449_7_gram50_checked : box34449_7_gram50.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box34449_7_gram50_run (by decide +kernel)

def box34449_7_gram48 : Tree 11 := .split 9 0xa195a951a195a981a951a1955491a9819451 3 9 (-37568649109103) box34449_7_gram49 box34449_7_gram50
private theorem box34449_7_gram48_checked : box34449_7_gram48.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram48_run box34449_7_gram48_left_eq box34449_7_gram48_right_eq box34449_7_gram49_checked box34449_7_gram50_checked

def box34449_7_gram42 : Tree 11 := .split 5 0x50735297759392739073 1 9 (146971197012409) box34449_7_gram43 box34449_7_gram48
private theorem box34449_7_gram42_checked : box34449_7_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram42_run box34449_7_gram42_left_eq box34449_7_gram42_right_eq box34449_7_gram43_checked box34449_7_gram48_checked

def box34449_7_gram32 : Tree 11 := .split 0 0x0 3 9 (-80222473543511) box34449_7_gram33 box34449_7_gram42
private theorem box34449_7_gram32_checked : box34449_7_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_7_gram32_run box34449_7_gram32_left_eq box34449_7_gram32_right_eq box34449_7_gram33_checked box34449_7_gram42_checked

def box34449_7_gram0 : Tree 11 := .split 9 0x321021303210703221303210213032102130 1 9 (96285739566504) box34449_7_gram1 box34449_7_gram32
private theorem box34449_7_gram0_checked : box34449_7_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_7_start = true :=
  Tree.checkToFrom_split_eq box34449_7_gram0_run box34449_7_gram0_left_eq box34449_7_gram0_right_eq box34449_7_gram1_checked box34449_7_gram32_checked

def box34449_7 : CoherenceTree 11 := .box box34449_7_gram0

theorem box34449_7_checked : box34449_7.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (197226789392319, 197656654458315) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (197226789392319, 197656654458315)) (t := box34449_7_gram0)
    box34449_7_start_eq box34449_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
