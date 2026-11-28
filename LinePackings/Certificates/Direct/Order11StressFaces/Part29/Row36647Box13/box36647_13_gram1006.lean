module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram1006_run : box36647_13_gram782_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram782_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram782_right

private def box36647_13_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram782_right 0 0 5 6 (101213395657588) false).map Grid.toRows)
private def box36647_13_gram1006_left : Option (Grid 11) := box36647_13_gram1006_leftRows.map Grid.ofRows
private theorem box36647_13_gram1006_left_eq : splitChild? row36647Orientation.signs box36647_13_gram782_right 0 0 5 6 (101213395657588) false = box36647_13_gram1006_left := by decide +kernel

private def box36647_13_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram782_right 0 0 5 6 (101213395657588) true).map Grid.toRows)
private def box36647_13_gram1006_right : Option (Grid 11) := box36647_13_gram1006_rightRows.map Grid.ofRows
private theorem box36647_13_gram1006_right_eq : splitChild? row36647Orientation.signs box36647_13_gram782_right 0 0 5 6 (101213395657588) true = box36647_13_gram1006_right := by decide +kernel

private def box36647_13_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1006_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_13_gram1007_run0 : Option (Grid 11) := box36647_13_gram1007_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1007_run0_eq : (box36647_13_gram1006_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_13_gram1007_run0 := by decide +kernel

private theorem box36647_13_gram1007_run : box36647_13_gram1006_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_13_gram1007_run0 :=
  box36647_13_gram1007_run0_eq

private def box36647_13_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1007_run0 0 0 4 5 (150724620255937) false).map Grid.toRows)
private def box36647_13_gram1007_left : Option (Grid 11) := box36647_13_gram1007_leftRows.map Grid.ofRows
private theorem box36647_13_gram1007_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1007_run0 0 0 4 5 (150724620255937) false = box36647_13_gram1007_left := by decide +kernel

private def box36647_13_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1007_run0 0 0 4 5 (150724620255937) true).map Grid.toRows)
private def box36647_13_gram1007_right : Option (Grid 11) := box36647_13_gram1007_rightRows.map Grid.ofRows
private theorem box36647_13_gram1007_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1007_run0 0 0 4 5 (150724620255937) true = box36647_13_gram1007_right := by decide +kernel

private def box36647_13_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1007_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_13_gram1008_run0 : Option (Grid 11) := box36647_13_gram1008_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1008_run0_eq : (box36647_13_gram1007_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_13_gram1008_run0 := by decide +kernel

private theorem box36647_13_gram1008_run : box36647_13_gram1007_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_13_gram1008_run0 :=
  box36647_13_gram1008_run0_eq

private def box36647_13_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1008_run0 0 0 4 6 (-51702171059240) false).map Grid.toRows)
private def box36647_13_gram1008_left : Option (Grid 11) := box36647_13_gram1008_leftRows.map Grid.ofRows
private theorem box36647_13_gram1008_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1008_run0 0 0 4 6 (-51702171059240) false = box36647_13_gram1008_left := by decide +kernel

private def box36647_13_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1008_run0 0 0 4 6 (-51702171059240) true).map Grid.toRows)
private def box36647_13_gram1008_right : Option (Grid 11) := box36647_13_gram1008_rightRows.map Grid.ofRows
private theorem box36647_13_gram1008_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1008_run0 0 0 4 6 (-51702171059240) true = box36647_13_gram1008_right := by decide +kernel

private def box36647_13_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1008_left.bind (run row36647Orientation.signs 3 0x42a621a66194))).map Grid.toRows)
private def box36647_13_gram1009_run0 : Option (Grid 11) := box36647_13_gram1009_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1009_run0_eq : (box36647_13_gram1008_left.bind (run row36647Orientation.signs 3 0x42a621a66194)) = box36647_13_gram1009_run0 := by decide +kernel

private theorem box36647_13_gram1009_run : box36647_13_gram1008_left.bind (run row36647Orientation.signs 3 0x42a621a66194) = box36647_13_gram1009_run0 :=
  box36647_13_gram1009_run0_eq

private def box36647_13_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1009_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
private def box36647_13_gram1009_left : Option (Grid 11) := box36647_13_gram1009_leftRows.map Grid.ofRows
private theorem box36647_13_gram1009_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1009_run0 0 0 5 6 (51702171059239) false = box36647_13_gram1009_left := by decide +kernel

private def box36647_13_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1009_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
private def box36647_13_gram1009_right : Option (Grid 11) := box36647_13_gram1009_rightRows.map Grid.ofRows
private theorem box36647_13_gram1009_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1009_run0 0 0 5 6 (51702171059239) true = box36647_13_gram1009_right := by decide +kernel

private def box36647_13_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1009_left.bind (run row36647Orientation.signs 2 0x654161a5))).map Grid.toRows)
private def box36647_13_gram1010_run0 : Option (Grid 11) := box36647_13_gram1010_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1010_run0_eq : (box36647_13_gram1009_left.bind (run row36647Orientation.signs 2 0x654161a5)) = box36647_13_gram1010_run0 := by decide +kernel

private theorem box36647_13_gram1010_run : box36647_13_gram1009_left.bind (run row36647Orientation.signs 2 0x654161a5) = box36647_13_gram1010_run0 :=
  box36647_13_gram1010_run0_eq

def box36647_13_gram1010 : Tree 11 := .close 2 0x654161a5
private theorem box36647_13_gram1010_checked : box36647_13_gram1010.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1009_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1010_run (by decide +kernel)

private def box36647_13_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1009_right.bind (run row36647Orientation.signs 8 0x65424251654142a621a6a465a265619491545462645261526542425142a621a661946452425142a621a661946452615242a66452425121a6a2656152))).map Grid.toRows)
private def box36647_13_gram1011_run0 : Option (Grid 11) := box36647_13_gram1011_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1011_run0_eq : (box36647_13_gram1009_right.bind (run row36647Orientation.signs 8 0x65424251654142a621a6a465a265619491545462645261526542425142a621a661946452425142a621a661946452615242a66452425121a6a2656152)) = box36647_13_gram1011_run0 := by decide +kernel

private def box36647_13_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1011_run0.bind (run row36647Orientation.signs 8 0x65424251654142a621a6a465a265619491545462645261526542425142a621a661946452425142a621a66194))).map Grid.toRows)
private def box36647_13_gram1011_run8 : Option (Grid 11) := box36647_13_gram1011_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1011_run8_eq : (box36647_13_gram1011_run0.bind (run row36647Orientation.signs 8 0x65424251654142a621a6a465a265619491545462645261526542425142a621a661946452425142a621a66194)) = box36647_13_gram1011_run8 := by decide +kernel

private def box36647_13_gram1011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1011_run8.bind (run row36647Orientation.signs 8 0x65424251654142a621a6a465a2656194915454626452615265424251))).map Grid.toRows)
private def box36647_13_gram1011_run16 : Option (Grid 11) := box36647_13_gram1011_run16Rows.map Grid.ofRows
private theorem box36647_13_gram1011_run16_eq : (box36647_13_gram1011_run8.bind (run row36647Orientation.signs 8 0x65424251654142a621a6a465a2656194915454626452615265424251)) = box36647_13_gram1011_run16 := by decide +kernel

private def box36647_13_gram1011_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1011_run16.bind (run row36647Orientation.signs 6 0x65424251654142a621a6a465))).map Grid.toRows)
private def box36647_13_gram1011_run24 : Option (Grid 11) := box36647_13_gram1011_run24Rows.map Grid.ofRows
private theorem box36647_13_gram1011_run24_eq : (box36647_13_gram1011_run16.bind (run row36647Orientation.signs 6 0x65424251654142a621a6a465)) = box36647_13_gram1011_run24 := by decide +kernel

private theorem box36647_13_gram1011_run : box36647_13_gram1009_right.bind (run row36647Orientation.signs 30 0x65424251654142a621a6a465a265619491545462645261526542425142a621a661946452425142a621a661946452615242a66452425121a6a2656152) = box36647_13_gram1011_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x65424251654142a621a6a465a265619491545462645261526542425142a621a661946452425142a621a661946452615242a66452425121a6a2656152 box36647_13_gram1011_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x65424251654142a621a6a465a265619491545462645261526542425142a621a661946452425142a621a66194 box36647_13_gram1011_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x65424251654142a621a6a465a2656194915454626452615265424251 box36647_13_gram1011_run16_eq (box36647_13_gram1011_run24_eq)))

def box36647_13_gram1011 : Tree 11 := .close 30 0x65424251654142a621a6a465a265619491545462645261526542425142a621a661946452425142a621a661946452615242a66452425121a6a2656152
private theorem box36647_13_gram1011_checked : box36647_13_gram1011.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1009_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1011_run (by decide +kernel)

def box36647_13_gram1009 : Tree 11 := .split 3 0x42a621a66194 5 6 (51702171059239) box36647_13_gram1010 box36647_13_gram1011
private theorem box36647_13_gram1009_checked : box36647_13_gram1009.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1008_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1009_run box36647_13_gram1009_left_eq box36647_13_gram1009_right_eq box36647_13_gram1010_checked box36647_13_gram1011_checked

private def box36647_13_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1008_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194))).map Grid.toRows)
private def box36647_13_gram1012_run0 : Option (Grid 11) := box36647_13_gram1012_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1012_run0_eq : (box36647_13_gram1008_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194)) = box36647_13_gram1012_run0 := by decide +kernel

private theorem box36647_13_gram1012_run : box36647_13_gram1008_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194) = box36647_13_gram1012_run0 :=
  box36647_13_gram1012_run0_eq

def box36647_13_gram1012 : Tree 11 := .close 6 0x65424251654142a621a66194
private theorem box36647_13_gram1012_checked : box36647_13_gram1012.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1008_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1012_run (by decide +kernel)

def box36647_13_gram1008 : Tree 11 := .split 1 0x9154 4 6 (-51702171059240) box36647_13_gram1009 box36647_13_gram1012
private theorem box36647_13_gram1008_checked : box36647_13_gram1008.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1007_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1008_run box36647_13_gram1008_left_eq box36647_13_gram1008_right_eq box36647_13_gram1009_checked box36647_13_gram1012_checked

private def box36647_13_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1007_right.bind (run row36647Orientation.signs 8 0x915442519541215091549541504140515041a45140515041))).map Grid.toRows)
private def box36647_13_gram1013_run0 : Option (Grid 11) := box36647_13_gram1013_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1013_run0_eq : (box36647_13_gram1007_right.bind (run row36647Orientation.signs 8 0x915442519541215091549541504140515041a45140515041)) = box36647_13_gram1013_run0 := by decide +kernel

private def box36647_13_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1013_run0.bind (run row36647Orientation.signs 4 0x9154425195412150))).map Grid.toRows)
private def box36647_13_gram1013_run8 : Option (Grid 11) := box36647_13_gram1013_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1013_run8_eq : (box36647_13_gram1013_run0.bind (run row36647Orientation.signs 4 0x9154425195412150)) = box36647_13_gram1013_run8 := by decide +kernel

private theorem box36647_13_gram1013_run : box36647_13_gram1007_right.bind (run row36647Orientation.signs 12 0x915442519541215091549541504140515041a45140515041) = box36647_13_gram1013_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x915442519541215091549541504140515041a45140515041 box36647_13_gram1013_run0_eq (box36647_13_gram1013_run8_eq)

private def box36647_13_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1013_run8 0 0 4 6 (-51702171059240) false).map Grid.toRows)
private def box36647_13_gram1013_left : Option (Grid 11) := box36647_13_gram1013_leftRows.map Grid.ofRows
private theorem box36647_13_gram1013_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1013_run8 0 0 4 6 (-51702171059240) false = box36647_13_gram1013_left := by decide +kernel

private def box36647_13_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1013_run8 0 0 4 6 (-51702171059240) true).map Grid.toRows)
private def box36647_13_gram1013_right : Option (Grid 11) := box36647_13_gram1013_rightRows.map Grid.ofRows
private theorem box36647_13_gram1013_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1013_run8 0 0 4 6 (-51702171059240) true = box36647_13_gram1013_right := by decide +kernel

private def box36647_13_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1013_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_13_gram1014_run0 : Option (Grid 11) := box36647_13_gram1014_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1014_run0_eq : (box36647_13_gram1013_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_13_gram1014_run0 := by decide +kernel

private theorem box36647_13_gram1014_run : box36647_13_gram1013_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_13_gram1014_run0 :=
  box36647_13_gram1014_run0_eq

private def box36647_13_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1014_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
private def box36647_13_gram1014_left : Option (Grid 11) := box36647_13_gram1014_leftRows.map Grid.ofRows
private theorem box36647_13_gram1014_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1014_run0 0 0 5 6 (51702171059239) false = box36647_13_gram1014_left := by decide +kernel

private def box36647_13_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1014_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
private def box36647_13_gram1014_right : Option (Grid 11) := box36647_13_gram1014_rightRows.map Grid.ofRows
private theorem box36647_13_gram1014_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1014_run0 0 0 5 6 (51702171059239) true = box36647_13_gram1014_right := by decide +kernel

private def box36647_13_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1014_left.bind (run row36647Orientation.signs 7 0x654161949164615465a261a5a265))).map Grid.toRows)
private def box36647_13_gram1015_run0 : Option (Grid 11) := box36647_13_gram1015_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1015_run0_eq : (box36647_13_gram1014_left.bind (run row36647Orientation.signs 7 0x654161949164615465a261a5a265)) = box36647_13_gram1015_run0 := by decide +kernel

private theorem box36647_13_gram1015_run : box36647_13_gram1014_left.bind (run row36647Orientation.signs 7 0x654161949164615465a261a5a265) = box36647_13_gram1015_run0 :=
  box36647_13_gram1015_run0_eq

def box36647_13_gram1015 : Tree 11 := .close 7 0x654161949164615465a261a5a265
private theorem box36647_13_gram1015_checked : box36647_13_gram1015.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1014_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1015_run (by decide +kernel)

private def box36647_13_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1014_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_13_gram1016_run0 : Option (Grid 11) := box36647_13_gram1016_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1016_run0_eq : (box36647_13_gram1014_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_13_gram1016_run0 := by decide +kernel

private theorem box36647_13_gram1016_run : box36647_13_gram1014_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_13_gram1016_run0 :=
  box36647_13_gram1016_run0_eq

private def box36647_13_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1016_run0 0 0 4 5 (175480232555112) false).map Grid.toRows)
private def box36647_13_gram1016_left : Option (Grid 11) := box36647_13_gram1016_leftRows.map Grid.ofRows
private theorem box36647_13_gram1016_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1016_run0 0 0 4 5 (175480232555112) false = box36647_13_gram1016_left := by decide +kernel

private def box36647_13_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1016_run0 0 0 4 5 (175480232555112) true).map Grid.toRows)
private def box36647_13_gram1016_right : Option (Grid 11) := box36647_13_gram1016_rightRows.map Grid.ofRows
private theorem box36647_13_gram1016_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1016_run0 0 0 4 5 (175480232555112) true = box36647_13_gram1016_right := by decide +kernel

private def box36647_13_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1016_left.bind (run row36647Orientation.signs 4 0x5462645265424251))).map Grid.toRows)
private def box36647_13_gram1017_run0 : Option (Grid 11) := box36647_13_gram1017_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1017_run0_eq : (box36647_13_gram1016_left.bind (run row36647Orientation.signs 4 0x5462645265424251)) = box36647_13_gram1017_run0 := by decide +kernel

private theorem box36647_13_gram1017_run : box36647_13_gram1016_left.bind (run row36647Orientation.signs 4 0x5462645265424251) = box36647_13_gram1017_run0 :=
  box36647_13_gram1017_run0_eq

def box36647_13_gram1017 : Tree 11 := .close 4 0x5462645265424251
private theorem box36647_13_gram1017_checked : box36647_13_gram1017.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1016_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1017_run (by decide +kernel)

private def box36647_13_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1016_right.bind (run row36647Orientation.signs 8 0x524142a621a661a461949154a4519541))).map Grid.toRows)
private def box36647_13_gram1018_run0 : Option (Grid 11) := box36647_13_gram1018_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1018_run0_eq : (box36647_13_gram1016_right.bind (run row36647Orientation.signs 8 0x524142a621a661a461949154a4519541)) = box36647_13_gram1018_run0 := by decide +kernel

private theorem box36647_13_gram1018_run : box36647_13_gram1016_right.bind (run row36647Orientation.signs 8 0x524142a621a661a461949154a4519541) = box36647_13_gram1018_run0 :=
  box36647_13_gram1018_run0_eq

def box36647_13_gram1018 : Tree 11 := .close 8 0x524142a621a661a461949154a4519541
private theorem box36647_13_gram1018_checked : box36647_13_gram1018.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1016_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1018_run (by decide +kernel)

def box36647_13_gram1016 : Tree 11 := .split 1 0x6152 4 5 (175480232555112) box36647_13_gram1017 box36647_13_gram1018
private theorem box36647_13_gram1016_checked : box36647_13_gram1016.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1014_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1016_run box36647_13_gram1016_left_eq box36647_13_gram1016_right_eq box36647_13_gram1017_checked box36647_13_gram1018_checked

def box36647_13_gram1014 : Tree 11 := .split 1 0x42a6 5 6 (51702171059239) box36647_13_gram1015 box36647_13_gram1016
private theorem box36647_13_gram1014_checked : box36647_13_gram1014.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1013_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1014_run box36647_13_gram1014_left_eq box36647_13_gram1014_right_eq box36647_13_gram1015_checked box36647_13_gram1016_checked

private def box36647_13_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1013_right.bind (run row36647Orientation.signs 6 0x4251215054a6a462504242a6))).map Grid.toRows)
private def box36647_13_gram1019_run0 : Option (Grid 11) := box36647_13_gram1019_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1019_run0_eq : (box36647_13_gram1013_right.bind (run row36647Orientation.signs 6 0x4251215054a6a462504242a6)) = box36647_13_gram1019_run0 := by decide +kernel

private theorem box36647_13_gram1019_run : box36647_13_gram1013_right.bind (run row36647Orientation.signs 6 0x4251215054a6a462504242a6) = box36647_13_gram1019_run0 :=
  box36647_13_gram1019_run0_eq

def box36647_13_gram1019 : Tree 11 := .close 6 0x4251215054a6a462504242a6
private theorem box36647_13_gram1019_checked : box36647_13_gram1019.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1013_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1019_run (by decide +kernel)

def box36647_13_gram1013 : Tree 11 := .split 12 0x915442519541215091549541504140515041a45140515041 4 6 (-51702171059240) box36647_13_gram1014 box36647_13_gram1019
private theorem box36647_13_gram1013_checked : box36647_13_gram1013.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1007_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1013_run box36647_13_gram1013_left_eq box36647_13_gram1013_right_eq box36647_13_gram1014_checked box36647_13_gram1019_checked

def box36647_13_gram1007 : Tree 11 := .split 2 0x61a5a265 4 5 (150724620255937) box36647_13_gram1008 box36647_13_gram1013
private theorem box36647_13_gram1007_checked : box36647_13_gram1007.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1006_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1007_run box36647_13_gram1007_left_eq box36647_13_gram1007_right_eq box36647_13_gram1008_checked box36647_13_gram1013_checked

private def box36647_13_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1006_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
private def box36647_13_gram1020_run0 : Option (Grid 11) := box36647_13_gram1020_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1020_run0_eq : (box36647_13_gram1006_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_13_gram1020_run0 := by decide +kernel

private theorem box36647_13_gram1020_run : box36647_13_gram1006_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_13_gram1020_run0 :=
  box36647_13_gram1020_run0_eq

private def box36647_13_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1020_run0 0 0 4 5 (150724620255937) false).map Grid.toRows)
private def box36647_13_gram1020_left : Option (Grid 11) := box36647_13_gram1020_leftRows.map Grid.ofRows
private theorem box36647_13_gram1020_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1020_run0 0 0 4 5 (150724620255937) false = box36647_13_gram1020_left := by decide +kernel

private def box36647_13_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1020_run0 0 0 4 5 (150724620255937) true).map Grid.toRows)
private def box36647_13_gram1020_right : Option (Grid 11) := box36647_13_gram1020_rightRows.map Grid.ofRows
private theorem box36647_13_gram1020_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1020_run0 0 0 4 5 (150724620255937) true = box36647_13_gram1020_right := by decide +kernel

private theorem box36647_13_gram1021_run : box36647_13_gram1020_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram1020_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram1020_left

private def box36647_13_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1020_left 0 0 4 6 (-51702171059240) false).map Grid.toRows)
private def box36647_13_gram1021_left : Option (Grid 11) := box36647_13_gram1021_leftRows.map Grid.ofRows
private theorem box36647_13_gram1021_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1020_left 0 0 4 6 (-51702171059240) false = box36647_13_gram1021_left := by decide +kernel

private def box36647_13_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1020_left 0 0 4 6 (-51702171059240) true).map Grid.toRows)
private def box36647_13_gram1021_right : Option (Grid 11) := box36647_13_gram1021_rightRows.map Grid.ofRows
private theorem box36647_13_gram1021_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1020_left 0 0 4 6 (-51702171059240) true = box36647_13_gram1021_right := by decide +kernel

private theorem box36647_13_gram1022_run : box36647_13_gram1021_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram1021_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram1021_left

private def box36647_13_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1021_left 0 0 5 6 (150724620255937) false).map Grid.toRows)
private def box36647_13_gram1022_left : Option (Grid 11) := box36647_13_gram1022_leftRows.map Grid.ofRows
private theorem box36647_13_gram1022_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1021_left 0 0 5 6 (150724620255937) false = box36647_13_gram1022_left := by decide +kernel

private def box36647_13_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1021_left 0 0 5 6 (150724620255937) true).map Grid.toRows)
private def box36647_13_gram1022_right : Option (Grid 11) := box36647_13_gram1022_rightRows.map Grid.ofRows
private theorem box36647_13_gram1022_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1021_left 0 0 5 6 (150724620255937) true = box36647_13_gram1022_right := by decide +kernel

private def box36647_13_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1022_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_13_gram1023_run0 : Option (Grid 11) := box36647_13_gram1023_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1023_run0_eq : (box36647_13_gram1022_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_13_gram1023_run0 := by decide +kernel

private theorem box36647_13_gram1023_run : box36647_13_gram1022_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_13_gram1023_run0 :=
  box36647_13_gram1023_run0_eq

private def box36647_13_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1023_run0 0 0 4 5 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram1023_left : Option (Grid 11) := box36647_13_gram1023_leftRows.map Grid.ofRows
private theorem box36647_13_gram1023_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1023_run0 0 0 4 5 (125969007956762) false = box36647_13_gram1023_left := by decide +kernel

private def box36647_13_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1023_run0 0 0 4 5 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram1023_right : Option (Grid 11) := box36647_13_gram1023_rightRows.map Grid.ofRows
private theorem box36647_13_gram1023_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1023_run0 0 0 4 5 (125969007956762) true = box36647_13_gram1023_right := by decide +kernel

private def box36647_13_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1023_left.bind (run row36647Orientation.signs 8 0x425121a6426561949154615265424265956442a6a465645242a664524251))).map Grid.toRows)
private def box36647_13_gram1024_run0 : Option (Grid 11) := box36647_13_gram1024_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1024_run0_eq : (box36647_13_gram1023_left.bind (run row36647Orientation.signs 8 0x425121a6426561949154615265424265956442a6a465645242a664524251)) = box36647_13_gram1024_run0 := by decide +kernel

private def box36647_13_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1024_run0.bind (run row36647Orientation.signs 7 0x425121a642656194915461526542))).map Grid.toRows)
private def box36647_13_gram1024_run8 : Option (Grid 11) := box36647_13_gram1024_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1024_run8_eq : (box36647_13_gram1024_run0.bind (run row36647Orientation.signs 7 0x425121a642656194915461526542)) = box36647_13_gram1024_run8 := by decide +kernel

private theorem box36647_13_gram1024_run : box36647_13_gram1023_left.bind (run row36647Orientation.signs 15 0x425121a6426561949154615265424265956442a6a465645242a664524251) = box36647_13_gram1024_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x425121a6426561949154615265424265956442a6a465645242a664524251 box36647_13_gram1024_run0_eq (box36647_13_gram1024_run8_eq)

def box36647_13_gram1024 : Tree 11 := .close 15 0x425121a6426561949154615265424265956442a6a465645242a664524251
private theorem box36647_13_gram1024_checked : box36647_13_gram1024.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1023_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1024_run (by decide +kernel)

private def box36647_13_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1023_right.bind (run row36647Orientation.signs 8 0xa164a462645261526542425121a6619491546152215042a69564a4515041))).map Grid.toRows)
private def box36647_13_gram1025_run0 : Option (Grid 11) := box36647_13_gram1025_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1025_run0_eq : (box36647_13_gram1023_right.bind (run row36647Orientation.signs 8 0xa164a462645261526542425121a6619491546152215042a69564a4515041)) = box36647_13_gram1025_run0 := by decide +kernel

private def box36647_13_gram1025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1025_run0.bind (run row36647Orientation.signs 7 0xa164a462645261526542425121a6))).map Grid.toRows)
private def box36647_13_gram1025_run8 : Option (Grid 11) := box36647_13_gram1025_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1025_run8_eq : (box36647_13_gram1025_run0.bind (run row36647Orientation.signs 7 0xa164a462645261526542425121a6)) = box36647_13_gram1025_run8 := by decide +kernel

private theorem box36647_13_gram1025_run : box36647_13_gram1023_right.bind (run row36647Orientation.signs 15 0xa164a462645261526542425121a6619491546152215042a69564a4515041) = box36647_13_gram1025_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa164a462645261526542425121a6619491546152215042a69564a4515041 box36647_13_gram1025_run0_eq (box36647_13_gram1025_run8_eq)

def box36647_13_gram1025 : Tree 11 := .close 15 0xa164a462645261526542425121a6619491546152215042a69564a4515041
private theorem box36647_13_gram1025_checked : box36647_13_gram1025.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1023_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1025_run (by decide +kernel)

def box36647_13_gram1023 : Tree 11 := .split 3 0x42a621a5a265 4 5 (125969007956762) box36647_13_gram1024 box36647_13_gram1025
private theorem box36647_13_gram1023_checked : box36647_13_gram1023.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1022_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1023_run box36647_13_gram1023_left_eq box36647_13_gram1023_right_eq box36647_13_gram1024_checked box36647_13_gram1025_checked

private def box36647_13_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1022_right.bind (run row36647Orientation.signs 4 0x425121a5a2657652))).map Grid.toRows)
private def box36647_13_gram1026_run0 : Option (Grid 11) := box36647_13_gram1026_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1026_run0_eq : (box36647_13_gram1022_right.bind (run row36647Orientation.signs 4 0x425121a5a2657652)) = box36647_13_gram1026_run0 := by decide +kernel

private theorem box36647_13_gram1026_run : box36647_13_gram1022_right.bind (run row36647Orientation.signs 4 0x425121a5a2657652) = box36647_13_gram1026_run0 :=
  box36647_13_gram1026_run0_eq

private def box36647_13_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1026_run0 0 0 5 6 (175480232555112) false).map Grid.toRows)
private def box36647_13_gram1026_left : Option (Grid 11) := box36647_13_gram1026_leftRows.map Grid.ofRows
private theorem box36647_13_gram1026_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1026_run0 0 0 5 6 (175480232555112) false = box36647_13_gram1026_left := by decide +kernel

private def box36647_13_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1026_run0 0 0 5 6 (175480232555112) true).map Grid.toRows)
private def box36647_13_gram1026_right : Option (Grid 11) := box36647_13_gram1026_rightRows.map Grid.ofRows
private theorem box36647_13_gram1026_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1026_run0 0 0 5 6 (175480232555112) true = box36647_13_gram1026_right := by decide +kernel

private def box36647_13_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1026_left.bind (run row36647Orientation.signs 8 0x76424276769464727462425142a621a5a265))).map Grid.toRows)
private def box36647_13_gram1027_run0 : Option (Grid 11) := box36647_13_gram1027_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1027_run0_eq : (box36647_13_gram1026_left.bind (run row36647Orientation.signs 8 0x76424276769464727462425142a621a5a265)) = box36647_13_gram1027_run0 := by decide +kernel

private def box36647_13_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1027_run0.bind (run row36647Orientation.signs 1 0x7642))).map Grid.toRows)
private def box36647_13_gram1027_run8 : Option (Grid 11) := box36647_13_gram1027_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1027_run8_eq : (box36647_13_gram1027_run0.bind (run row36647Orientation.signs 1 0x7642)) = box36647_13_gram1027_run8 := by decide +kernel

private theorem box36647_13_gram1027_run : box36647_13_gram1026_left.bind (run row36647Orientation.signs 9 0x76424276769464727462425142a621a5a265) = box36647_13_gram1027_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x76424276769464727462425142a621a5a265 box36647_13_gram1027_run0_eq (box36647_13_gram1027_run8_eq)

def box36647_13_gram1027 : Tree 11 := .close 9 0x76424276769464727462425142a621a5a265
private theorem box36647_13_gram1027_checked : box36647_13_gram1027.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1026_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1027_run (by decide +kernel)

private def box36647_13_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1026_right.bind (run row36647Orientation.signs 8 0x76424251427642a521a5a26574627652))).map Grid.toRows)
private def box36647_13_gram1028_run0 : Option (Grid 11) := box36647_13_gram1028_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1028_run0_eq : (box36647_13_gram1026_right.bind (run row36647Orientation.signs 8 0x76424251427642a521a5a26574627652)) = box36647_13_gram1028_run0 := by decide +kernel

private theorem box36647_13_gram1028_run : box36647_13_gram1026_right.bind (run row36647Orientation.signs 8 0x76424251427642a521a5a26574627652) = box36647_13_gram1028_run0 :=
  box36647_13_gram1028_run0_eq

def box36647_13_gram1028 : Tree 11 := .close 8 0x76424251427642a521a5a26574627652
private theorem box36647_13_gram1028_checked : box36647_13_gram1028.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1026_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1028_run (by decide +kernel)

def box36647_13_gram1026 : Tree 11 := .split 4 0x425121a5a2657652 5 6 (175480232555112) box36647_13_gram1027 box36647_13_gram1028
private theorem box36647_13_gram1026_checked : box36647_13_gram1026.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1022_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1026_run box36647_13_gram1026_left_eq box36647_13_gram1026_right_eq box36647_13_gram1027_checked box36647_13_gram1028_checked

def box36647_13_gram1022 : Tree 11 := .split 0 0x0 5 6 (150724620255937) box36647_13_gram1023 box36647_13_gram1026
private theorem box36647_13_gram1022_checked : box36647_13_gram1022.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1021_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1022_run box36647_13_gram1022_left_eq box36647_13_gram1022_right_eq box36647_13_gram1023_checked box36647_13_gram1026_checked

private def box36647_13_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1021_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_13_gram1029_run0 : Option (Grid 11) := box36647_13_gram1029_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1029_run0_eq : (box36647_13_gram1021_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_13_gram1029_run0 := by decide +kernel

private theorem box36647_13_gram1029_run : box36647_13_gram1021_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_13_gram1029_run0 :=
  box36647_13_gram1029_run0_eq

private def box36647_13_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1029_run0 0 0 5 6 (150724620255937) false).map Grid.toRows)
private def box36647_13_gram1029_left : Option (Grid 11) := box36647_13_gram1029_leftRows.map Grid.ofRows
private theorem box36647_13_gram1029_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1029_run0 0 0 5 6 (150724620255937) false = box36647_13_gram1029_left := by decide +kernel

private def box36647_13_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1029_run0 0 0 5 6 (150724620255937) true).map Grid.toRows)
private def box36647_13_gram1029_right : Option (Grid 11) := box36647_13_gram1029_rightRows.map Grid.ofRows
private theorem box36647_13_gram1029_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1029_run0 0 0 5 6 (150724620255937) true = box36647_13_gram1029_right := by decide +kernel

private def box36647_13_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1029_left.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a265))).map Grid.toRows)
private def box36647_13_gram1030_run0 : Option (Grid 11) := box36647_13_gram1030_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1030_run0_eq : (box36647_13_gram1029_left.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a265)) = box36647_13_gram1030_run0 := by decide +kernel

private def box36647_13_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1030_run0.bind (run row36647Orientation.signs 1 0x5164))).map Grid.toRows)
private def box36647_13_gram1030_run8 : Option (Grid 11) := box36647_13_gram1030_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1030_run8_eq : (box36647_13_gram1030_run0.bind (run row36647Orientation.signs 1 0x5164)) = box36647_13_gram1030_run8 := by decide +kernel

private theorem box36647_13_gram1030_run : box36647_13_gram1029_left.bind (run row36647Orientation.signs 9 0x516461545462645261526542425142a6a265) = box36647_13_gram1030_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x516461545462645261526542425142a6a265 box36647_13_gram1030_run0_eq (box36647_13_gram1030_run8_eq)

def box36647_13_gram1030 : Tree 11 := .close 9 0x516461545462645261526542425142a6a265
private theorem box36647_13_gram1030_checked : box36647_13_gram1030.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1029_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1030_run (by decide +kernel)

private def box36647_13_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1029_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652))).map Grid.toRows)
private def box36647_13_gram1031_run0 : Option (Grid 11) := box36647_13_gram1031_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1031_run0_eq : (box36647_13_gram1029_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652)) = box36647_13_gram1031_run0 := by decide +kernel

private def box36647_13_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1031_run0.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_13_gram1031_run8 : Option (Grid 11) := box36647_13_gram1031_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1031_run8_eq : (box36647_13_gram1031_run0.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_13_gram1031_run8 := by decide +kernel

private theorem box36647_13_gram1031_run : box36647_13_gram1029_right.bind (run row36647Orientation.signs 10 0x429692764276746276424251429621a5a2657652) = box36647_13_gram1031_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692764276746276424251429621a5a2657652 box36647_13_gram1031_run0_eq (box36647_13_gram1031_run8_eq)

def box36647_13_gram1031 : Tree 11 := .close 10 0x429692764276746276424251429621a5a2657652
private theorem box36647_13_gram1031_checked : box36647_13_gram1031.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1029_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1031_run (by decide +kernel)

def box36647_13_gram1029 : Tree 11 := .split 3 0x619491549564 5 6 (150724620255937) box36647_13_gram1030 box36647_13_gram1031
private theorem box36647_13_gram1029_checked : box36647_13_gram1029.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1021_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1029_run box36647_13_gram1029_left_eq box36647_13_gram1029_right_eq box36647_13_gram1030_checked box36647_13_gram1031_checked

def box36647_13_gram1021 : Tree 11 := .split 0 0x0 4 6 (-51702171059240) box36647_13_gram1022 box36647_13_gram1029
private theorem box36647_13_gram1021_checked : box36647_13_gram1021.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1020_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1021_run box36647_13_gram1021_left_eq box36647_13_gram1021_right_eq box36647_13_gram1022_checked box36647_13_gram1029_checked

private def box36647_13_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1020_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051))).map Grid.toRows)
private def box36647_13_gram1032_run0 : Option (Grid 11) := box36647_13_gram1032_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1032_run0_eq : (box36647_13_gram1020_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051)) = box36647_13_gram1032_run0 := by decide +kernel

private def box36647_13_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1032_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram1032_run8 : Option (Grid 11) := box36647_13_gram1032_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1032_run8_eq : (box36647_13_gram1032_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram1032_run8 := by decide +kernel

private theorem box36647_13_gram1032_run : box36647_13_gram1020_right.bind (run row36647Orientation.signs 9 0x4251215050414051504140515041a4514051) = box36647_13_gram1032_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4251215050414051504140515041a4514051 box36647_13_gram1032_run0_eq (box36647_13_gram1032_run8_eq)

private def box36647_13_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1032_run8 0 0 4 6 (-51702171059240) false).map Grid.toRows)
private def box36647_13_gram1032_left : Option (Grid 11) := box36647_13_gram1032_leftRows.map Grid.ofRows
private theorem box36647_13_gram1032_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1032_run8 0 0 4 6 (-51702171059240) false = box36647_13_gram1032_left := by decide +kernel

private def box36647_13_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1032_run8 0 0 4 6 (-51702171059240) true).map Grid.toRows)
private def box36647_13_gram1032_right : Option (Grid 11) := box36647_13_gram1032_rightRows.map Grid.ofRows
private theorem box36647_13_gram1032_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1032_run8 0 0 4 6 (-51702171059240) true = box36647_13_gram1032_right := by decide +kernel

private def box36647_13_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1032_left.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_13_gram1033_run0 : Option (Grid 11) := box36647_13_gram1033_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1033_run0_eq : (box36647_13_gram1032_left.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_13_gram1033_run0 := by decide +kernel

private theorem box36647_13_gram1033_run : box36647_13_gram1032_left.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_13_gram1033_run0 :=
  box36647_13_gram1033_run0_eq

private def box36647_13_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1033_run0 0 0 5 6 (150724620255937) false).map Grid.toRows)
private def box36647_13_gram1033_left : Option (Grid 11) := box36647_13_gram1033_leftRows.map Grid.ofRows
private theorem box36647_13_gram1033_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1033_run0 0 0 5 6 (150724620255937) false = box36647_13_gram1033_left := by decide +kernel

private def box36647_13_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1033_run0 0 0 5 6 (150724620255937) true).map Grid.toRows)
private def box36647_13_gram1033_right : Option (Grid 11) := box36647_13_gram1033_rightRows.map Grid.ofRows
private theorem box36647_13_gram1033_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1033_run0 0 0 5 6 (150724620255937) true = box36647_13_gram1033_right := by decide +kernel

private def box36647_13_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1033_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_13_gram1034_run0 : Option (Grid 11) := box36647_13_gram1034_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1034_run0_eq : (box36647_13_gram1033_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_13_gram1034_run0 := by decide +kernel

private theorem box36647_13_gram1034_run : box36647_13_gram1033_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_13_gram1034_run0 :=
  box36647_13_gram1034_run0_eq

private def box36647_13_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1034_run0 0 0 4 5 (175480232555112) false).map Grid.toRows)
private def box36647_13_gram1034_left : Option (Grid 11) := box36647_13_gram1034_leftRows.map Grid.ofRows
private theorem box36647_13_gram1034_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1034_run0 0 0 4 5 (175480232555112) false = box36647_13_gram1034_left := by decide +kernel

private def box36647_13_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1034_run0 0 0 4 5 (175480232555112) true).map Grid.toRows)
private def box36647_13_gram1034_right : Option (Grid 11) := box36647_13_gram1034_rightRows.map Grid.ofRows
private theorem box36647_13_gram1034_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1034_run0 0 0 4 5 (175480232555112) true = box36647_13_gram1034_right := by decide +kernel

private def box36647_13_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1034_left.bind (run row36647Orientation.signs 8 0xa164a4626152425121a991a46194a96191a461949154))).map Grid.toRows)
private def box36647_13_gram1035_run0 : Option (Grid 11) := box36647_13_gram1035_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1035_run0_eq : (box36647_13_gram1034_left.bind (run row36647Orientation.signs 8 0xa164a4626152425121a991a46194a96191a461949154)) = box36647_13_gram1035_run0 := by decide +kernel

private def box36647_13_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1035_run0.bind (run row36647Orientation.signs 3 0xa164a4626152))).map Grid.toRows)
private def box36647_13_gram1035_run8 : Option (Grid 11) := box36647_13_gram1035_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1035_run8_eq : (box36647_13_gram1035_run0.bind (run row36647Orientation.signs 3 0xa164a4626152)) = box36647_13_gram1035_run8 := by decide +kernel

private theorem box36647_13_gram1035_run : box36647_13_gram1034_left.bind (run row36647Orientation.signs 11 0xa164a4626152425121a991a46194a96191a461949154) = box36647_13_gram1035_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa164a4626152425121a991a46194a96191a461949154 box36647_13_gram1035_run0_eq (box36647_13_gram1035_run8_eq)

def box36647_13_gram1035 : Tree 11 := .close 11 0xa164a4626152425121a991a46194a96191a461949154
private theorem box36647_13_gram1035_checked : box36647_13_gram1035.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1034_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1035_run (by decide +kernel)

private def box36647_13_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1034_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541))).map Grid.toRows)
private def box36647_13_gram1036_run0 : Option (Grid 11) := box36647_13_gram1036_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1036_run0_eq : (box36647_13_gram1034_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541)) = box36647_13_gram1036_run0 := by decide +kernel

private theorem box36647_13_gram1036_run : box36647_13_gram1034_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541) = box36647_13_gram1036_run0 :=
  box36647_13_gram1036_run0_eq

def box36647_13_gram1036 : Tree 11 := .close 8 0xa164615221a661a461949154a4519541
private theorem box36647_13_gram1036_checked : box36647_13_gram1036.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1034_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1036_run (by decide +kernel)

def box36647_13_gram1034 : Tree 11 := .split 3 0x42a6a2656152 4 5 (175480232555112) box36647_13_gram1035 box36647_13_gram1036
private theorem box36647_13_gram1034_checked : box36647_13_gram1034.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1033_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1034_run box36647_13_gram1034_left_eq box36647_13_gram1034_right_eq box36647_13_gram1035_checked box36647_13_gram1036_checked

private def box36647_13_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1033_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152))).map Grid.toRows)
private def box36647_13_gram1037_run0 : Option (Grid 11) := box36647_13_gram1037_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1037_run0_eq : (box36647_13_gram1033_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152)) = box36647_13_gram1037_run0 := by decide +kernel

private theorem box36647_13_gram1037_run : box36647_13_gram1033_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152) = box36647_13_gram1037_run0 :=
  box36647_13_gram1037_run0_eq

private def box36647_13_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1037_run0 0 0 4 5 (175480232555112) false).map Grid.toRows)
private def box36647_13_gram1037_left : Option (Grid 11) := box36647_13_gram1037_leftRows.map Grid.ofRows
private theorem box36647_13_gram1037_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1037_run0 0 0 4 5 (175480232555112) false = box36647_13_gram1037_left := by decide +kernel

private def box36647_13_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1037_run0 0 0 4 5 (175480232555112) true).map Grid.toRows)
private def box36647_13_gram1037_right : Option (Grid 11) := box36647_13_gram1037_rightRows.map Grid.ofRows
private theorem box36647_13_gram1037_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1037_run0 0 0 4 5 (175480232555112) true = box36647_13_gram1037_right := by decide +kernel

private def box36647_13_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1037_left.bind (run row36647Orientation.signs 8 0x3120321032a431a421a4a26443727462a452425121a4a2644251))).map Grid.toRows)
private def box36647_13_gram1038_run0 : Option (Grid 11) := box36647_13_gram1038_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1038_run0_eq : (box36647_13_gram1037_left.bind (run row36647Orientation.signs 8 0x3120321032a431a421a4a26443727462a452425121a4a2644251)) = box36647_13_gram1038_run0 := by decide +kernel

private def box36647_13_gram1038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1038_run0.bind (run row36647Orientation.signs 5 0x3120321032a431a421a4))).map Grid.toRows)
private def box36647_13_gram1038_run8 : Option (Grid 11) := box36647_13_gram1038_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1038_run8_eq : (box36647_13_gram1038_run0.bind (run row36647Orientation.signs 5 0x3120321032a431a421a4)) = box36647_13_gram1038_run8 := by decide +kernel

private theorem box36647_13_gram1038_run : box36647_13_gram1037_left.bind (run row36647Orientation.signs 13 0x3120321032a431a421a4a26443727462a452425121a4a2644251) = box36647_13_gram1038_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x3120321032a431a421a4a26443727462a452425121a4a2644251 box36647_13_gram1038_run0_eq (box36647_13_gram1038_run8_eq)

def box36647_13_gram1038 : Tree 11 := .close 13 0x3120321032a431a421a4a26443727462a452425121a4a2644251
private theorem box36647_13_gram1038_checked : box36647_13_gram1038.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1037_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1038_run (by decide +kernel)

private def box36647_13_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1037_right.bind (run row36647Orientation.signs 8 0xa46242a1a24142a5216561a421a461949154a4519541))).map Grid.toRows)
private def box36647_13_gram1039_run0 : Option (Grid 11) := box36647_13_gram1039_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1039_run0_eq : (box36647_13_gram1037_right.bind (run row36647Orientation.signs 8 0xa46242a1a24142a5216561a421a461949154a4519541)) = box36647_13_gram1039_run0 := by decide +kernel

private def box36647_13_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1039_run0.bind (run row36647Orientation.signs 3 0xa46242a1a241))).map Grid.toRows)
private def box36647_13_gram1039_run8 : Option (Grid 11) := box36647_13_gram1039_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1039_run8_eq : (box36647_13_gram1039_run0.bind (run row36647Orientation.signs 3 0xa46242a1a241)) = box36647_13_gram1039_run8 := by decide +kernel

private theorem box36647_13_gram1039_run : box36647_13_gram1037_right.bind (run row36647Orientation.signs 11 0xa46242a1a24142a5216561a421a461949154a4519541) = box36647_13_gram1039_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa46242a1a24142a5216561a421a461949154a4519541 box36647_13_gram1039_run0_eq (box36647_13_gram1039_run8_eq)

def box36647_13_gram1039 : Tree 11 := .close 11 0xa46242a1a24142a5216561a421a461949154a4519541
private theorem box36647_13_gram1039_checked : box36647_13_gram1039.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1037_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1039_run (by decide +kernel)

def box36647_13_gram1037 : Tree 11 := .split 6 0x427642a57465a26576526152 4 5 (175480232555112) box36647_13_gram1038 box36647_13_gram1039
private theorem box36647_13_gram1037_checked : box36647_13_gram1037.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1033_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1037_run box36647_13_gram1037_left_eq box36647_13_gram1037_right_eq box36647_13_gram1038_checked box36647_13_gram1039_checked

def box36647_13_gram1033 : Tree 11 := .split 2 0xa9649564 5 6 (150724620255937) box36647_13_gram1034 box36647_13_gram1037
private theorem box36647_13_gram1033_checked : box36647_13_gram1033.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1032_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1033_run box36647_13_gram1033_left_eq box36647_13_gram1033_right_eq box36647_13_gram1034_checked box36647_13_gram1037_checked

private def box36647_13_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1032_right.bind (run row36647Orientation.signs 6 0x954161949154954191549564))).map Grid.toRows)
private def box36647_13_gram1040_run0 : Option (Grid 11) := box36647_13_gram1040_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1040_run0_eq : (box36647_13_gram1032_right.bind (run row36647Orientation.signs 6 0x954161949154954191549564)) = box36647_13_gram1040_run0 := by decide +kernel

private theorem box36647_13_gram1040_run : box36647_13_gram1032_right.bind (run row36647Orientation.signs 6 0x954161949154954191549564) = box36647_13_gram1040_run0 :=
  box36647_13_gram1040_run0_eq

private def box36647_13_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1040_run0 0 0 5 6 (150724620255937) false).map Grid.toRows)
private def box36647_13_gram1040_left : Option (Grid 11) := box36647_13_gram1040_leftRows.map Grid.ofRows
private theorem box36647_13_gram1040_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1040_run0 0 0 5 6 (150724620255937) false = box36647_13_gram1040_left := by decide +kernel

private def box36647_13_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1040_run0 0 0 5 6 (150724620255937) true).map Grid.toRows)
private def box36647_13_gram1040_right : Option (Grid 11) := box36647_13_gram1040_rightRows.map Grid.ofRows
private theorem box36647_13_gram1040_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1040_run0 0 0 5 6 (150724620255937) true = box36647_13_gram1040_right := by decide +kernel

private def box36647_13_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1040_left.bind (run row36647Orientation.signs 8 0x954191a661a46194a964915454626452a46142a6a2656152))).map Grid.toRows)
private def box36647_13_gram1041_run0 : Option (Grid 11) := box36647_13_gram1041_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1041_run0_eq : (box36647_13_gram1040_left.bind (run row36647Orientation.signs 8 0x954191a661a46194a964915454626452a46142a6a2656152)) = box36647_13_gram1041_run0 := by decide +kernel

private def box36647_13_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1041_run0.bind (run row36647Orientation.signs 4 0x954191a661a46194))).map Grid.toRows)
private def box36647_13_gram1041_run8 : Option (Grid 11) := box36647_13_gram1041_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1041_run8_eq : (box36647_13_gram1041_run0.bind (run row36647Orientation.signs 4 0x954191a661a46194)) = box36647_13_gram1041_run8 := by decide +kernel

private theorem box36647_13_gram1041_run : box36647_13_gram1040_left.bind (run row36647Orientation.signs 12 0x954191a661a46194a964915454626452a46142a6a2656152) = box36647_13_gram1041_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x954191a661a46194a964915454626452a46142a6a2656152 box36647_13_gram1041_run0_eq (box36647_13_gram1041_run8_eq)

def box36647_13_gram1041 : Tree 11 := .close 12 0x954191a661a46194a964915454626452a46142a6a2656152
private theorem box36647_13_gram1041_checked : box36647_13_gram1041.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1040_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1041_run (by decide +kernel)

private def box36647_13_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1040_right.bind (run row36647Orientation.signs 8 0x7164715471a26472a762746261527642425142a521a5a26442a5a2657652))).map Grid.toRows)
private def box36647_13_gram1042_run0 : Option (Grid 11) := box36647_13_gram1042_run0Rows.map Grid.ofRows
private theorem box36647_13_gram1042_run0_eq : (box36647_13_gram1040_right.bind (run row36647Orientation.signs 8 0x7164715471a26472a762746261527642425142a521a5a26442a5a2657652)) = box36647_13_gram1042_run0 := by decide +kernel

private def box36647_13_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram1042_run0.bind (run row36647Orientation.signs 7 0x7164715471a26472a76274626152))).map Grid.toRows)
private def box36647_13_gram1042_run8 : Option (Grid 11) := box36647_13_gram1042_run8Rows.map Grid.ofRows
private theorem box36647_13_gram1042_run8_eq : (box36647_13_gram1042_run0.bind (run row36647Orientation.signs 7 0x7164715471a26472a76274626152)) = box36647_13_gram1042_run8 := by decide +kernel

private theorem box36647_13_gram1042_run : box36647_13_gram1040_right.bind (run row36647Orientation.signs 15 0x7164715471a26472a762746261527642425142a521a5a26442a5a2657652) = box36647_13_gram1042_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x7164715471a26472a762746261527642425142a521a5a26442a5a2657652 box36647_13_gram1042_run0_eq (box36647_13_gram1042_run8_eq)

def box36647_13_gram1042 : Tree 11 := .close 15 0x7164715471a26472a762746261527642425142a521a5a26442a5a2657652
private theorem box36647_13_gram1042_checked : box36647_13_gram1042.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1040_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram1042_run (by decide +kernel)

def box36647_13_gram1040 : Tree 11 := .split 6 0x954161949154954191549564 5 6 (150724620255937) box36647_13_gram1041 box36647_13_gram1042
private theorem box36647_13_gram1040_checked : box36647_13_gram1040.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1032_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1040_run box36647_13_gram1040_left_eq box36647_13_gram1040_right_eq box36647_13_gram1041_checked box36647_13_gram1042_checked

def box36647_13_gram1032 : Tree 11 := .split 9 0x4251215050414051504140515041a4514051 4 6 (-51702171059240) box36647_13_gram1033 box36647_13_gram1040
private theorem box36647_13_gram1032_checked : box36647_13_gram1032.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1020_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1032_run box36647_13_gram1032_left_eq box36647_13_gram1032_right_eq box36647_13_gram1033_checked box36647_13_gram1040_checked

def box36647_13_gram1020 : Tree 11 := .split 1 0x9276 4 5 (150724620255937) box36647_13_gram1021 box36647_13_gram1032
private theorem box36647_13_gram1020_checked : box36647_13_gram1020.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram1006_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1020_run box36647_13_gram1020_left_eq box36647_13_gram1020_right_eq box36647_13_gram1021_checked box36647_13_gram1032_checked

def box36647_13_gram1006 : Tree 11 := .split 0 0x0 5 6 (101213395657588) box36647_13_gram1007 box36647_13_gram1020
theorem box36647_13_gram1006_checked : box36647_13_gram1006.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram782_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram1006_run box36647_13_gram1006_left_eq box36647_13_gram1006_right_eq box36647_13_gram1007_checked box36647_13_gram1020_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
