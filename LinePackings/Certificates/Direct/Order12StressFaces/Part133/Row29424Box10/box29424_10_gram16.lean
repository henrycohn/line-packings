module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds

/-! # Gram checks for row 29424 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram15_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_10_gram16_run0 : Option (Grid 12) := box29424_10_gram16_run0Rows.map Grid.ofRows
private theorem box29424_10_gram16_run0_eq : (box29424_10_gram15_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_10_gram16_run0 := by decide +kernel

private theorem box29424_10_gram16_run : box29424_10_gram15_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_10_gram16_run0 :=
  box29424_10_gram16_run0_eq

private def box29424_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram16_run0 0 0 2 4 (-137044384843830) false).map Grid.toRows)
private def box29424_10_gram16_left : Option (Grid 12) := box29424_10_gram16_leftRows.map Grid.ofRows
private theorem box29424_10_gram16_left_eq : splitChild? row29424Orientation.signs box29424_10_gram16_run0 0 0 2 4 (-137044384843830) false = box29424_10_gram16_left := by decide +kernel

private def box29424_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram16_run0 0 0 2 4 (-137044384843830) true).map Grid.toRows)
private def box29424_10_gram16_right : Option (Grid 12) := box29424_10_gram16_rightRows.map Grid.ofRows
private theorem box29424_10_gram16_right_eq : splitChild? row29424Orientation.signs box29424_10_gram16_run0 0 0 2 4 (-137044384843830) true = box29424_10_gram16_right := by decide +kernel

private def box29424_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram16_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_10_gram17_run0 : Option (Grid 12) := box29424_10_gram17_run0Rows.map Grid.ofRows
private theorem box29424_10_gram17_run0_eq : (box29424_10_gram16_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_10_gram17_run0 := by decide +kernel

private theorem box29424_10_gram17_run : box29424_10_gram16_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_10_gram17_run0 :=
  box29424_10_gram17_run0_eq

def box29424_10_gram17 : Tree 12 := .close 1 0x4120
private theorem box29424_10_gram17_checked : box29424_10_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram17_run (by decide +kernel)

private def box29424_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram16_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642))).map Grid.toRows)
private def box29424_10_gram18_run0 : Option (Grid 12) := box29424_10_gram18_run0Rows.map Grid.ofRows
private theorem box29424_10_gram18_run0_eq : (box29424_10_gram16_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642)) = box29424_10_gram18_run0 := by decide +kernel

private theorem box29424_10_gram18_run : box29424_10_gram16_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642) = box29424_10_gram18_run0 :=
  box29424_10_gram18_run0_eq

private def box29424_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram18_run0 0 0 0 8 (146375699224835) false).map Grid.toRows)
private def box29424_10_gram18_left : Option (Grid 12) := box29424_10_gram18_leftRows.map Grid.ofRows
private theorem box29424_10_gram18_left_eq : splitChild? row29424Orientation.signs box29424_10_gram18_run0 0 0 0 8 (146375699224835) false = box29424_10_gram18_left := by decide +kernel

private def box29424_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram18_run0 0 0 0 8 (146375699224835) true).map Grid.toRows)
private def box29424_10_gram18_right : Option (Grid 12) := box29424_10_gram18_rightRows.map Grid.ofRows
private theorem box29424_10_gram18_right_eq : splitChild? row29424Orientation.signs box29424_10_gram18_run0 0 0 0 8 (146375699224835) true = box29424_10_gram18_right := by decide +kernel

private def box29424_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram18_left.bind (run row29424Orientation.signs 12 0x2174a4717140908370823280874083408140813084208320))).map Grid.toRows)
private def box29424_10_gram19_run0 : Option (Grid 12) := box29424_10_gram19_run0Rows.map Grid.ofRows
private theorem box29424_10_gram19_run0_eq : (box29424_10_gram18_left.bind (run row29424Orientation.signs 12 0x2174a4717140908370823280874083408140813084208320)) = box29424_10_gram19_run0 := by decide +kernel

private theorem box29424_10_gram19_run : box29424_10_gram18_left.bind (run row29424Orientation.signs 12 0x2174a4717140908370823280874083408140813084208320) = box29424_10_gram19_run0 :=
  box29424_10_gram19_run0_eq

private def box29424_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram19_run0 0 0 2 4 (-119807692111997) false).map Grid.toRows)
private def box29424_10_gram19_left : Option (Grid 12) := box29424_10_gram19_leftRows.map Grid.ofRows
private theorem box29424_10_gram19_left_eq : splitChild? row29424Orientation.signs box29424_10_gram19_run0 0 0 2 4 (-119807692111997) false = box29424_10_gram19_left := by decide +kernel

private def box29424_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram19_run0 0 0 2 4 (-119807692111997) true).map Grid.toRows)
private def box29424_10_gram19_right : Option (Grid 12) := box29424_10_gram19_rightRows.map Grid.ofRows
private theorem box29424_10_gram19_right_eq : splitChild? row29424Orientation.signs box29424_10_gram19_run0 0 0 2 4 (-119807692111997) true = box29424_10_gram19_right := by decide +kernel

private def box29424_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram19_left.bind (run row29424Orientation.signs 10 0x4087876476827082867287427642862181408420))).map Grid.toRows)
private def box29424_10_gram20_run0 : Option (Grid 12) := box29424_10_gram20_run0Rows.map Grid.ofRows
private theorem box29424_10_gram20_run0_eq : (box29424_10_gram19_left.bind (run row29424Orientation.signs 10 0x4087876476827082867287427642862181408420)) = box29424_10_gram20_run0 := by decide +kernel

private theorem box29424_10_gram20_run : box29424_10_gram19_left.bind (run row29424Orientation.signs 10 0x4087876476827082867287427642862181408420) = box29424_10_gram20_run0 :=
  box29424_10_gram20_run0_eq

def box29424_10_gram20 : Tree 12 := .close 10 0x4087876476827082867287427642862181408420
private theorem box29424_10_gram20_checked : box29424_10_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram20_run (by decide +kernel)

private def box29424_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram19_right.bind (run row29424Orientation.signs 32 0xa470a084a470a084a470a098a9719780a186a68490439421913292816174a682973291329281862163219780734081407140a2876174708286728472b7628742764291329281b26132402140))).map Grid.toRows)
private def box29424_10_gram21_run0 : Option (Grid 12) := box29424_10_gram21_run0Rows.map Grid.ofRows
private theorem box29424_10_gram21_run0_eq : (box29424_10_gram19_right.bind (run row29424Orientation.signs 32 0xa470a084a470a084a470a098a9719780a186a68490439421913292816174a682973291329281862163219780734081407140a2876174708286728472b7628742764291329281b26132402140)) = box29424_10_gram21_run0 := by decide +kernel

private def box29424_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram21_run0.bind (run row29424Orientation.signs 6 0xa470a084a470a084a470a098))).map Grid.toRows)
private def box29424_10_gram21_run32 : Option (Grid 12) := box29424_10_gram21_run32Rows.map Grid.ofRows
private theorem box29424_10_gram21_run32_eq : (box29424_10_gram21_run0.bind (run row29424Orientation.signs 6 0xa470a084a470a084a470a098)) = box29424_10_gram21_run32 := by decide +kernel

private theorem box29424_10_gram21_run : box29424_10_gram19_right.bind (run row29424Orientation.signs 38 0xa470a084a470a084a470a098a9719780a186a68490439421913292816174a682973291329281862163219780734081407140a2876174708286728472b7628742764291329281b26132402140) = box29424_10_gram21_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0xa470a084a470a084a470a098a9719780a186a68490439421913292816174a682973291329281862163219780734081407140a2876174708286728472b7628742764291329281b26132402140 box29424_10_gram21_run0_eq (box29424_10_gram21_run32_eq)

private def box29424_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram21_run32 0 0 0 8 (136129702743178) false).map Grid.toRows)
private def box29424_10_gram21_left : Option (Grid 12) := box29424_10_gram21_leftRows.map Grid.ofRows
private theorem box29424_10_gram21_left_eq : splitChild? row29424Orientation.signs box29424_10_gram21_run32 0 0 0 8 (136129702743178) false = box29424_10_gram21_left := by decide +kernel

private def box29424_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram21_run32 0 0 0 8 (136129702743178) true).map Grid.toRows)
private def box29424_10_gram21_right : Option (Grid 12) := box29424_10_gram21_rightRows.map Grid.ofRows
private theorem box29424_10_gram21_right_eq : splitChild? row29424Orientation.signs box29424_10_gram21_run32 0 0 0 8 (136129702743178) true = box29424_10_gram21_right := by decide +kernel

private def box29424_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram21_left.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084a354ba73ba63b763a670a470a3705410b397a18650a4a684a0846074a354b763913296819281a371a05163219780a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708254717541962194219780a470874073407140a098b396a0849043708296729732913296819281862194808740834081408420))).map Grid.toRows)
private def box29424_10_gram22_run0 : Option (Grid 12) := box29424_10_gram22_run0Rows.map Grid.ofRows
private theorem box29424_10_gram22_run0_eq : (box29424_10_gram21_left.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084a354ba73ba63b763a670a470a3705410b397a18650a4a684a0846074a354b763913296819281a371a05163219780a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708254717541962194219780a470874073407140a098b396a0849043708296729732913296819281862194808740834081408420)) = box29424_10_gram22_run0 := by decide +kernel

private def box29424_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram22_run0.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084a354ba73ba63b763a670a470a3705410b397a18650a4a684a0846074a354b763913296819281a371a05163219780a470a370734071405410a398a098b397a186))).map Grid.toRows)
private def box29424_10_gram22_run32 : Option (Grid 12) := box29424_10_gram22_run32Rows.map Grid.ofRows
private theorem box29424_10_gram22_run32_eq : (box29424_10_gram22_run0.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084a354ba73ba63b763a670a470a3705410b397a18650a4a684a0846074a354b763913296819281a371a05163219780a470a370734071405410a398a098b397a186)) = box29424_10_gram22_run32 := by decide +kernel

private def box29424_10_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram22_run32.bind (run row29424Orientation.signs 13 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084))).map Grid.toRows)
private def box29424_10_gram22_run64 : Option (Grid 12) := box29424_10_gram22_run64Rows.map Grid.ofRows
private theorem box29424_10_gram22_run64_eq : (box29424_10_gram22_run32.bind (run row29424Orientation.signs 13 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084)) = box29424_10_gram22_run64 := by decide +kernel

private theorem box29424_10_gram22_run : box29424_10_gram21_left.bind (run row29424Orientation.signs 77 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084a354ba73ba63b763a670a470a3705410b397a18650a4a684a0846074a354b763913296819281a371a05163219780a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708254717541962194219780a470874073407140a098b396a0849043708296729732913296819281862194808740834081408420) = box29424_10_gram22_run64 :=
  run_from_eq row29424Orientation.signs 32 45 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084a354ba73ba63b763a670a470a3705410b397a18650a4a684a0846074a354b763913296819281a371a05163219780a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708254717541962194219780a470874073407140a098b396a0849043708296729732913296819281862194808740834081408420 box29424_10_gram22_run0_eq (run_from_eq row29424Orientation.signs 32 13 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084a354ba73ba63b763a670a470a3705410b397a18650a4a684a0846074a354b763913296819281a371a05163219780a470a370734071405410a398a098b397a186 box29424_10_gram22_run32_eq (box29424_10_gram22_run64_eq))

def box29424_10_gram22 : Tree 12 := .close 77 0x61b991b6b1a5a174ba73b763b392b261a470a370b196b1a5a084a354ba73ba63b763a670a470a3705410b397a18650a4a684a0846074a354b763913296819281a371a05163219780a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708254717541962194219780a470874073407140a098b396a0849043708296729732913296819281862194808740834081408420
private theorem box29424_10_gram22_checked : box29424_10_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram22_run (by decide +kernel)

private def box29424_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram21_right.bind (run row29424Orientation.signs 2 0xa470a098))).map Grid.toRows)
private def box29424_10_gram23_run0 : Option (Grid 12) := box29424_10_gram23_run0Rows.map Grid.ofRows
private theorem box29424_10_gram23_run0_eq : (box29424_10_gram21_right.bind (run row29424Orientation.signs 2 0xa470a098)) = box29424_10_gram23_run0 := by decide +kernel

private theorem box29424_10_gram23_run : box29424_10_gram21_right.bind (run row29424Orientation.signs 2 0xa470a098) = box29424_10_gram23_run0 :=
  box29424_10_gram23_run0_eq

private def box29424_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram23_run0 0 0 2 4 (-111189345746080) false).map Grid.toRows)
private def box29424_10_gram23_left : Option (Grid 12) := box29424_10_gram23_leftRows.map Grid.ofRows
private theorem box29424_10_gram23_left_eq : splitChild? row29424Orientation.signs box29424_10_gram23_run0 0 0 2 4 (-111189345746080) false = box29424_10_gram23_left := by decide +kernel

private def box29424_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram23_run0 0 0 2 4 (-111189345746080) true).map Grid.toRows)
private def box29424_10_gram23_right : Option (Grid 12) := box29424_10_gram23_rightRows.map Grid.ofRows
private theorem box29424_10_gram23_right_eq : splitChild? row29424Orientation.signs box29424_10_gram23_run0 0 0 2 4 (-111189345746080) true = box29424_10_gram23_right := by decide +kernel

private def box29424_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram23_left.bind (run row29424Orientation.signs 32 0xa186a1b5a684ba73b763b392b19291329281b26186216321a470a37073408140a398b396b196a986b165a6846584a084a67461747082867284727162874276429132968192813240814021408420))).map Grid.toRows)
private def box29424_10_gram24_run0 : Option (Grid 12) := box29424_10_gram24_run0Rows.map Grid.ofRows
private theorem box29424_10_gram24_run0_eq : (box29424_10_gram23_left.bind (run row29424Orientation.signs 32 0xa186a1b5a684ba73b763b392b19291329281b26186216321a470a37073408140a398b396b196a986b165a6846584a084a67461747082867284727162874276429132968192813240814021408420)) = box29424_10_gram24_run0 := by decide +kernel

private def box29424_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram24_run0.bind (run row29424Orientation.signs 7 0xa186a1b5a684ba73b763b392b192))).map Grid.toRows)
private def box29424_10_gram24_run32 : Option (Grid 12) := box29424_10_gram24_run32Rows.map Grid.ofRows
private theorem box29424_10_gram24_run32_eq : (box29424_10_gram24_run0.bind (run row29424Orientation.signs 7 0xa186a1b5a684ba73b763b392b192)) = box29424_10_gram24_run32 := by decide +kernel

private theorem box29424_10_gram24_run : box29424_10_gram23_left.bind (run row29424Orientation.signs 39 0xa186a1b5a684ba73b763b392b19291329281b26186216321a470a37073408140a398b396b196a986b165a6846584a084a67461747082867284727162874276429132968192813240814021408420) = box29424_10_gram24_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0xa186a1b5a684ba73b763b392b19291329281b26186216321a470a37073408140a398b396b196a986b165a6846584a084a67461747082867284727162874276429132968192813240814021408420 box29424_10_gram24_run0_eq (box29424_10_gram24_run32_eq)

def box29424_10_gram24 : Tree 12 := .close 39 0xa186a1b5a684ba73b763b392b19291329281b26186216321a470a37073408140a398b396b196a986b165a6846584a084a67461747082867284727162874276429132968192813240814021408420
private theorem box29424_10_gram24_checked : box29424_10_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram24_run (by decide +kernel)

private def box29424_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram23_right.bind (run row29424Orientation.signs 30 0x91b6b1a5ba73b763b392913296819281b261a3707340a398b396b196a186b165a6846584706276426042913296816321602183403240814021408420))).map Grid.toRows)
private def box29424_10_gram25_run0 : Option (Grid 12) := box29424_10_gram25_run0Rows.map Grid.ofRows
private theorem box29424_10_gram25_run0_eq : (box29424_10_gram23_right.bind (run row29424Orientation.signs 30 0x91b6b1a5ba73b763b392913296819281b261a3707340a398b396b196a186b165a6846584706276426042913296816321602183403240814021408420)) = box29424_10_gram25_run0 := by decide +kernel

private theorem box29424_10_gram25_run : box29424_10_gram23_right.bind (run row29424Orientation.signs 30 0x91b6b1a5ba73b763b392913296819281b261a3707340a398b396b196a186b165a6846584706276426042913296816321602183403240814021408420) = box29424_10_gram25_run0 :=
  box29424_10_gram25_run0_eq

def box29424_10_gram25 : Tree 12 := .close 30 0x91b6b1a5ba73b763b392913296819281b261a3707340a398b396b196a186b165a6846584706276426042913296816321602183403240814021408420
private theorem box29424_10_gram25_checked : box29424_10_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram25_run (by decide +kernel)

def box29424_10_gram23 : Tree 12 := .split 2 0xa470a098 2 4 (-111189345746080) box29424_10_gram24 box29424_10_gram25
private theorem box29424_10_gram23_checked : box29424_10_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram23_run box29424_10_gram23_left_eq box29424_10_gram23_right_eq box29424_10_gram24_checked box29424_10_gram25_checked

def box29424_10_gram21 : Tree 12 := .split 38 0xa470a084a470a084a470a098a9719780a186a68490439421913292816174a682973291329281862163219780734081407140a2876174708286728472b7628742764291329281b26132402140 0 8 (136129702743178) box29424_10_gram22 box29424_10_gram23
private theorem box29424_10_gram21_checked : box29424_10_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram21_run box29424_10_gram21_left_eq box29424_10_gram21_right_eq box29424_10_gram22_checked box29424_10_gram23_checked

def box29424_10_gram19 : Tree 12 := .split 12 0x2174a4717140908370823280874083408140813084208320 2 4 (-119807692111997) box29424_10_gram20 box29424_10_gram21
private theorem box29424_10_gram19_checked : box29424_10_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram19_run box29424_10_gram19_left_eq box29424_10_gram19_right_eq box29424_10_gram20_checked box29424_10_gram21_checked

private def box29424_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram18_right.bind (run row29424Orientation.signs 14 0x97829681928161742174867276213270874073407140708281408130))).map Grid.toRows)
private def box29424_10_gram26_run0 : Option (Grid 12) := box29424_10_gram26_run0Rows.map Grid.ofRows
private theorem box29424_10_gram26_run0_eq : (box29424_10_gram18_right.bind (run row29424Orientation.signs 14 0x97829681928161742174867276213270874073407140708281408130)) = box29424_10_gram26_run0 := by decide +kernel

private theorem box29424_10_gram26_run : box29424_10_gram18_right.bind (run row29424Orientation.signs 14 0x97829681928161742174867276213270874073407140708281408130) = box29424_10_gram26_run0 :=
  box29424_10_gram26_run0_eq

private def box29424_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram26_run0 0 0 2 4 (-119807692111997) false).map Grid.toRows)
private def box29424_10_gram26_left : Option (Grid 12) := box29424_10_gram26_leftRows.map Grid.ofRows
private theorem box29424_10_gram26_left_eq : splitChild? row29424Orientation.signs box29424_10_gram26_run0 0 0 2 4 (-119807692111997) false = box29424_10_gram26_left := by decide +kernel

private def box29424_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram26_run0 0 0 2 4 (-119807692111997) true).map Grid.toRows)
private def box29424_10_gram26_right : Option (Grid 12) := box29424_10_gram26_rightRows.map Grid.ofRows
private theorem box29424_10_gram26_right_eq : splitChild? row29424Orientation.signs box29424_10_gram26_run0 0 0 2 4 (-119807692111997) true = box29424_10_gram26_right := by decide +kernel

private def box29424_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram26_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84a198b496b8919681b86196219421a970a470a098a087b196b16561749043a07271627062973291329032968165819481928197618140a2872174876486728472607287427642604291329281324081408420))).map Grid.toRows)
private def box29424_10_gram27_run0 : Option (Grid 12) := box29424_10_gram27_run0Rows.map Grid.ofRows
private theorem box29424_10_gram27_run0_eq : (box29424_10_gram26_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84a198b496b8919681b86196219421a970a470a098a087b196b16561749043a07271627062973291329032968165819481928197618140a2872174876486728472607287427642604291329281324081408420)) = box29424_10_gram27_run0 := by decide +kernel

private def box29424_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram27_run0.bind (run row29424Orientation.signs 12 0x91b6b1a5ba84a198b496b8919681b86196219421a970a470))).map Grid.toRows)
private def box29424_10_gram27_run32 : Option (Grid 12) := box29424_10_gram27_run32Rows.map Grid.ofRows
private theorem box29424_10_gram27_run32_eq : (box29424_10_gram27_run0.bind (run row29424Orientation.signs 12 0x91b6b1a5ba84a198b496b8919681b86196219421a970a470)) = box29424_10_gram27_run32 := by decide +kernel

private theorem box29424_10_gram27_run : box29424_10_gram26_left.bind (run row29424Orientation.signs 44 0x91b6b1a5ba84a198b496b8919681b86196219421a970a470a098a087b196b16561749043a07271627062973291329032968165819481928197618140a2872174876486728472607287427642604291329281324081408420) = box29424_10_gram27_run32 :=
  run_from_eq row29424Orientation.signs 32 12 0x91b6b1a5ba84a198b496b8919681b86196219421a970a470a098a087b196b16561749043a07271627062973291329032968165819481928197618140a2872174876486728472607287427642604291329281324081408420 box29424_10_gram27_run0_eq (box29424_10_gram27_run32_eq)

def box29424_10_gram27 : Tree 12 := .close 44 0x91b6b1a5ba84a198b496b8919681b86196219421a970a470a098a087b196b16561749043a07271627062973291329032968165819481928197618140a2872174876486728472607287427642604291329281324081408420
private theorem box29424_10_gram27_checked : box29424_10_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram27_run (by decide +kernel)

private def box29424_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram26_right.bind (run row29424Orientation.signs 7 0x6174764297619621632132402140))).map Grid.toRows)
private def box29424_10_gram28_run0 : Option (Grid 12) := box29424_10_gram28_run0Rows.map Grid.ofRows
private theorem box29424_10_gram28_run0_eq : (box29424_10_gram26_right.bind (run row29424Orientation.signs 7 0x6174764297619621632132402140)) = box29424_10_gram28_run0 := by decide +kernel

private theorem box29424_10_gram28_run : box29424_10_gram26_right.bind (run row29424Orientation.signs 7 0x6174764297619621632132402140) = box29424_10_gram28_run0 :=
  box29424_10_gram28_run0_eq

private def box29424_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram28_run0 0 0 0 8 (156621695706491) false).map Grid.toRows)
private def box29424_10_gram28_left : Option (Grid 12) := box29424_10_gram28_leftRows.map Grid.ofRows
private theorem box29424_10_gram28_left_eq : splitChild? row29424Orientation.signs box29424_10_gram28_run0 0 0 0 8 (156621695706491) false = box29424_10_gram28_left := by decide +kernel

private def box29424_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram28_run0 0 0 0 8 (156621695706491) true).map Grid.toRows)
private def box29424_10_gram28_right : Option (Grid 12) := box29424_10_gram28_rightRows.map Grid.ofRows
private theorem box29424_10_gram28_right_eq : splitChild? row29424Orientation.signs box29424_10_gram28_run0 0 0 0 8 (156621695706491) true = box29424_10_gram28_right := by decide +kernel

private def box29424_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram28_left.bind (run row29424Orientation.signs 32 0xa670a470a370a398a084a970a470a198a098b396b196b165a084a67490439621942163216021a970a470a09861749043a072973291329281a471942173407140a287708291326581928187408140813084208320))).map Grid.toRows)
private def box29424_10_gram29_run0 : Option (Grid 12) := box29424_10_gram29_run0Rows.map Grid.ofRows
private theorem box29424_10_gram29_run0_eq : (box29424_10_gram28_left.bind (run row29424Orientation.signs 32 0xa670a470a370a398a084a970a470a198a098b396b196b165a084a67490439621942163216021a970a470a09861749043a072973291329281a471942173407140a287708291326581928187408140813084208320)) = box29424_10_gram29_run0 := by decide +kernel

private def box29424_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram29_run0.bind (run row29424Orientation.signs 10 0xa670a470a370a398a084a970a470a198a098b396))).map Grid.toRows)
private def box29424_10_gram29_run32 : Option (Grid 12) := box29424_10_gram29_run32Rows.map Grid.ofRows
private theorem box29424_10_gram29_run32_eq : (box29424_10_gram29_run0.bind (run row29424Orientation.signs 10 0xa670a470a370a398a084a970a470a198a098b396)) = box29424_10_gram29_run32 := by decide +kernel

private theorem box29424_10_gram29_run : box29424_10_gram28_left.bind (run row29424Orientation.signs 42 0xa670a470a370a398a084a970a470a198a098b396b196b165a084a67490439621942163216021a970a470a09861749043a072973291329281a471942173407140a287708291326581928187408140813084208320) = box29424_10_gram29_run32 :=
  run_from_eq row29424Orientation.signs 32 10 0xa670a470a370a398a084a970a470a198a098b396b196b165a084a67490439621942163216021a970a470a09861749043a072973291329281a471942173407140a287708291326581928187408140813084208320 box29424_10_gram29_run0_eq (box29424_10_gram29_run32_eq)

private def box29424_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram29_run32 0 0 2 4 (-111189345746080) false).map Grid.toRows)
private def box29424_10_gram29_left : Option (Grid 12) := box29424_10_gram29_leftRows.map Grid.ofRows
private theorem box29424_10_gram29_left_eq : splitChild? row29424Orientation.signs box29424_10_gram29_run32 0 0 2 4 (-111189345746080) false = box29424_10_gram29_left := by decide +kernel

private def box29424_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram29_run32 0 0 2 4 (-111189345746080) true).map Grid.toRows)
private def box29424_10_gram29_right : Option (Grid 12) := box29424_10_gram29_rightRows.map Grid.ofRows
private theorem box29424_10_gram29_right_eq : splitChild? row29424Orientation.signs box29424_10_gram29_run32 0 0 2 4 (-111189345746080) true = box29424_10_gram29_right := by decide +kernel

private def box29424_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram29_left.bind (run row29424Orientation.signs 24 0x61b991b6b1a5a1846174ba73ba63b763b3928472b76271627642913296819281b2619621862163213240814021408420))).map Grid.toRows)
private def box29424_10_gram30_run0 : Option (Grid 12) := box29424_10_gram30_run0Rows.map Grid.ofRows
private theorem box29424_10_gram30_run0_eq : (box29424_10_gram29_left.bind (run row29424Orientation.signs 24 0x61b991b6b1a5a1846174ba73ba63b763b3928472b76271627642913296819281b2619621862163213240814021408420)) = box29424_10_gram30_run0 := by decide +kernel

private theorem box29424_10_gram30_run : box29424_10_gram29_left.bind (run row29424Orientation.signs 24 0x61b991b6b1a5a1846174ba73ba63b763b3928472b76271627642913296819281b2619621862163213240814021408420) = box29424_10_gram30_run0 :=
  box29424_10_gram30_run0_eq

def box29424_10_gram30 : Tree 12 := .close 24 0x61b991b6b1a5a1846174ba73ba63b763b3928472b76271627642913296819281b2619621862163213240814021408420
private theorem box29424_10_gram30_checked : box29424_10_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram30_run (by decide +kernel)

private def box29424_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram29_right.bind (run row29424Orientation.signs 15 0x91b6b1a5ba73b763b392764296819281b261862163213240814021408420))).map Grid.toRows)
private def box29424_10_gram31_run0 : Option (Grid 12) := box29424_10_gram31_run0Rows.map Grid.ofRows
private theorem box29424_10_gram31_run0_eq : (box29424_10_gram29_right.bind (run row29424Orientation.signs 15 0x91b6b1a5ba73b763b392764296819281b261862163213240814021408420)) = box29424_10_gram31_run0 := by decide +kernel

private theorem box29424_10_gram31_run : box29424_10_gram29_right.bind (run row29424Orientation.signs 15 0x91b6b1a5ba73b763b392764296819281b261862163213240814021408420) = box29424_10_gram31_run0 :=
  box29424_10_gram31_run0_eq

def box29424_10_gram31 : Tree 12 := .close 15 0x91b6b1a5ba73b763b392764296819281b261862163213240814021408420
private theorem box29424_10_gram31_checked : box29424_10_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram31_run (by decide +kernel)

def box29424_10_gram29 : Tree 12 := .split 42 0xa670a470a370a398a084a970a470a198a098b396b196b165a084a67490439621942163216021a970a470a09861749043a072973291329281a471942173407140a287708291326581928187408140813084208320 2 4 (-111189345746080) box29424_10_gram30 box29424_10_gram31
private theorem box29424_10_gram29_checked : box29424_10_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram29_run box29424_10_gram29_left_eq box29424_10_gram29_right_eq box29424_10_gram30_checked box29424_10_gram31_checked

private def box29424_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram28_right.bind (run row29424Orientation.signs 30 0xa370a398a198a098b196b1659621a970a09890439732913292819421a970a082a098b3966584a28497329132903296819281a4718621814084208320))).map Grid.toRows)
private def box29424_10_gram32_run0 : Option (Grid 12) := box29424_10_gram32_run0Rows.map Grid.ofRows
private theorem box29424_10_gram32_run0_eq : (box29424_10_gram28_right.bind (run row29424Orientation.signs 30 0xa370a398a198a098b196b1659621a970a09890439732913292819421a970a082a098b3966584a28497329132903296819281a4718621814084208320)) = box29424_10_gram32_run0 := by decide +kernel

private theorem box29424_10_gram32_run : box29424_10_gram28_right.bind (run row29424Orientation.signs 30 0xa370a398a198a098b196b1659621a970a09890439732913292819421a970a082a098b3966584a28497329132903296819281a4718621814084208320) = box29424_10_gram32_run0 :=
  box29424_10_gram32_run0_eq

private def box29424_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram32_run0 0 0 2 4 (-111189345746080) false).map Grid.toRows)
private def box29424_10_gram32_left : Option (Grid 12) := box29424_10_gram32_leftRows.map Grid.ofRows
private theorem box29424_10_gram32_left_eq : splitChild? row29424Orientation.signs box29424_10_gram32_run0 0 0 2 4 (-111189345746080) false = box29424_10_gram32_left := by decide +kernel

private def box29424_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram32_run0 0 0 2 4 (-111189345746080) true).map Grid.toRows)
private def box29424_10_gram32_right : Option (Grid 12) := box29424_10_gram32_rightRows.map Grid.ofRows
private theorem box29424_10_gram32_right_eq : splitChild? row29424Orientation.signs box29424_10_gram32_run0 0 0 2 4 (-111189345746080) true = box29424_10_gram32_right := by decide +kernel

private def box29424_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram32_left.bind (run row29424Orientation.signs 15 0x91b6b1a56174ba73b763b392764291329281b26163213240814021408420))).map Grid.toRows)
private def box29424_10_gram33_run0 : Option (Grid 12) := box29424_10_gram33_run0Rows.map Grid.ofRows
private theorem box29424_10_gram33_run0_eq : (box29424_10_gram32_left.bind (run row29424Orientation.signs 15 0x91b6b1a56174ba73b763b392764291329281b26163213240814021408420)) = box29424_10_gram33_run0 := by decide +kernel

private theorem box29424_10_gram33_run : box29424_10_gram32_left.bind (run row29424Orientation.signs 15 0x91b6b1a56174ba73b763b392764291329281b26163213240814021408420) = box29424_10_gram33_run0 :=
  box29424_10_gram33_run0_eq

def box29424_10_gram33 : Tree 12 := .close 15 0x91b6b1a56174ba73b763b392764291329281b26163213240814021408420
private theorem box29424_10_gram33_checked : box29424_10_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram33_run (by decide +kernel)

private def box29424_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram32_right.bind (run row29424Orientation.signs 15 0x91b6b1a5ba73b763b392913296819281b261862163213240814021408420))).map Grid.toRows)
private def box29424_10_gram34_run0 : Option (Grid 12) := box29424_10_gram34_run0Rows.map Grid.ofRows
private theorem box29424_10_gram34_run0_eq : (box29424_10_gram32_right.bind (run row29424Orientation.signs 15 0x91b6b1a5ba73b763b392913296819281b261862163213240814021408420)) = box29424_10_gram34_run0 := by decide +kernel

private theorem box29424_10_gram34_run : box29424_10_gram32_right.bind (run row29424Orientation.signs 15 0x91b6b1a5ba73b763b392913296819281b261862163213240814021408420) = box29424_10_gram34_run0 :=
  box29424_10_gram34_run0_eq

def box29424_10_gram34 : Tree 12 := .close 15 0x91b6b1a5ba73b763b392913296819281b261862163213240814021408420
private theorem box29424_10_gram34_checked : box29424_10_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram34_run (by decide +kernel)

def box29424_10_gram32 : Tree 12 := .split 30 0xa370a398a198a098b196b1659621a970a09890439732913292819421a970a082a098b3966584a28497329132903296819281a4718621814084208320 2 4 (-111189345746080) box29424_10_gram33 box29424_10_gram34
private theorem box29424_10_gram32_checked : box29424_10_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram32_run box29424_10_gram32_left_eq box29424_10_gram32_right_eq box29424_10_gram33_checked box29424_10_gram34_checked

def box29424_10_gram28 : Tree 12 := .split 7 0x6174764297619621632132402140 0 8 (156621695706491) box29424_10_gram29 box29424_10_gram32
private theorem box29424_10_gram28_checked : box29424_10_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram28_run box29424_10_gram28_left_eq box29424_10_gram28_right_eq box29424_10_gram29_checked box29424_10_gram32_checked

def box29424_10_gram26 : Tree 12 := .split 14 0x97829681928161742174867276213270874073407140708281408130 2 4 (-119807692111997) box29424_10_gram27 box29424_10_gram28
private theorem box29424_10_gram26_checked : box29424_10_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram26_run box29424_10_gram26_left_eq box29424_10_gram26_right_eq box29424_10_gram27_checked box29424_10_gram28_checked

def box29424_10_gram18 : Tree 12 := .split 6 0x847287408472876484727642 0 8 (146375699224835) box29424_10_gram19 box29424_10_gram26
private theorem box29424_10_gram18_checked : box29424_10_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram18_run box29424_10_gram18_left_eq box29424_10_gram18_right_eq box29424_10_gram19_checked box29424_10_gram26_checked

def box29424_10_gram16 : Tree 12 := .split 1 0x8420 2 4 (-137044384843830) box29424_10_gram17 box29424_10_gram18
theorem box29424_10_gram16_checked : box29424_10_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram16_run box29424_10_gram16_left_eq box29424_10_gram16_right_eq box29424_10_gram17_checked box29424_10_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
