module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box04.Bounds

/-! # Gram checks for row 27689 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram4_right.bind (run row27689Orientation.signs 1 0xb397))).map Grid.toRows)
private def box27689_4_gram50_run0 : Option (Grid 12) := box27689_4_gram50_run0Rows.map Grid.ofRows
private theorem box27689_4_gram50_run0_eq : (box27689_4_gram4_right.bind (run row27689Orientation.signs 1 0xb397)) = box27689_4_gram50_run0 := by decide +kernel

private theorem box27689_4_gram50_run : box27689_4_gram4_right.bind (run row27689Orientation.signs 1 0xb397) = box27689_4_gram50_run0 :=
  box27689_4_gram50_run0_eq

private def box27689_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram50_run0 0 0 1 7 (-64837470614227) false).map Grid.toRows)
private def box27689_4_gram50_left : Option (Grid 12) := box27689_4_gram50_leftRows.map Grid.ofRows
private theorem box27689_4_gram50_left_eq : splitChild? row27689Orientation.signs box27689_4_gram50_run0 0 0 1 7 (-64837470614227) false = box27689_4_gram50_left := by decide +kernel

private def box27689_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram50_run0 0 0 1 7 (-64837470614227) true).map Grid.toRows)
private def box27689_4_gram50_right : Option (Grid 12) := box27689_4_gram50_rightRows.map Grid.ofRows
private theorem box27689_4_gram50_right_eq : splitChild? row27689Orientation.signs box27689_4_gram50_run0 0 0 1 7 (-64837470614227) true = box27689_4_gram50_right := by decide +kernel

private def box27689_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram50_left.bind (run row27689Orientation.signs 16 0x827382535231732153212130321085a72130321075a885a752a3217332717531))).map Grid.toRows)
private def box27689_4_gram51_run0 : Option (Grid 12) := box27689_4_gram51_run0Rows.map Grid.ofRows
private theorem box27689_4_gram51_run0_eq : (box27689_4_gram50_left.bind (run row27689Orientation.signs 16 0x827382535231732153212130321085a72130321075a885a752a3217332717531)) = box27689_4_gram51_run0 := by decide +kernel

private theorem box27689_4_gram51_run : box27689_4_gram50_left.bind (run row27689Orientation.signs 16 0x827382535231732153212130321085a72130321075a885a752a3217332717531) = box27689_4_gram51_run0 :=
  box27689_4_gram51_run0_eq

def box27689_4_gram51 : Tree 12 := .close 16 0x827382535231732153212130321085a72130321075a885a752a3217332717531
private theorem box27689_4_gram51_checked : box27689_4_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram51_run (by decide +kernel)

private theorem box27689_4_gram52_run : box27689_4_gram50_right.bind (run row27689Orientation.signs 0 0x0) = box27689_4_gram50_right :=
  run_from_zero row27689Orientation.signs 0 box27689_4_gram50_right

private def box27689_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram50_right 0 0 3 7 (159850790940001) false).map Grid.toRows)
private def box27689_4_gram52_left : Option (Grid 12) := box27689_4_gram52_leftRows.map Grid.ofRows
private theorem box27689_4_gram52_left_eq : splitChild? row27689Orientation.signs box27689_4_gram50_right 0 0 3 7 (159850790940001) false = box27689_4_gram52_left := by decide +kernel

private def box27689_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram50_right 0 0 3 7 (159850790940001) true).map Grid.toRows)
private def box27689_4_gram52_right : Option (Grid 12) := box27689_4_gram52_rightRows.map Grid.ofRows
private theorem box27689_4_gram52_right_eq : splitChild? row27689Orientation.signs box27689_4_gram50_right 0 0 3 7 (159850790940001) true = box27689_4_gram52_right := by decide +kernel

private def box27689_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram52_left.bind (run row27689Orientation.signs 5 0xa387b193827391738073))).map Grid.toRows)
private def box27689_4_gram53_run0 : Option (Grid 12) := box27689_4_gram53_run0Rows.map Grid.ofRows
private theorem box27689_4_gram53_run0_eq : (box27689_4_gram52_left.bind (run row27689Orientation.signs 5 0xa387b193827391738073)) = box27689_4_gram53_run0 := by decide +kernel

private theorem box27689_4_gram53_run : box27689_4_gram52_left.bind (run row27689Orientation.signs 5 0xa387b193827391738073) = box27689_4_gram53_run0 :=
  box27689_4_gram53_run0_eq

private def box27689_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram53_run0 0 0 1 7 (-41371205271069) false).map Grid.toRows)
private def box27689_4_gram53_left : Option (Grid 12) := box27689_4_gram53_leftRows.map Grid.ofRows
private theorem box27689_4_gram53_left_eq : splitChild? row27689Orientation.signs box27689_4_gram53_run0 0 0 1 7 (-41371205271069) false = box27689_4_gram53_left := by decide +kernel

private def box27689_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram53_run0 0 0 1 7 (-41371205271069) true).map Grid.toRows)
private def box27689_4_gram53_right : Option (Grid 12) := box27689_4_gram53_rightRows.map Grid.ofRows
private theorem box27689_4_gram53_right_eq : splitChild? row27689Orientation.signs box27689_4_gram53_run0 0 0 1 7 (-41371205271069) true = box27689_4_gram53_right := by decide +kernel

private def box27689_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram53_left.bind (run row27689Orientation.signs 15 0x7385758385a775a37521213032102130321052a321303210213032717531))).map Grid.toRows)
private def box27689_4_gram54_run0 : Option (Grid 12) := box27689_4_gram54_run0Rows.map Grid.ofRows
private theorem box27689_4_gram54_run0_eq : (box27689_4_gram53_left.bind (run row27689Orientation.signs 15 0x7385758385a775a37521213032102130321052a321303210213032717531)) = box27689_4_gram54_run0 := by decide +kernel

private theorem box27689_4_gram54_run : box27689_4_gram53_left.bind (run row27689Orientation.signs 15 0x7385758385a775a37521213032102130321052a321303210213032717531) = box27689_4_gram54_run0 :=
  box27689_4_gram54_run0_eq

def box27689_4_gram54 : Tree 12 := .close 15 0x7385758385a775a37521213032102130321052a321303210213032717531
private theorem box27689_4_gram54_checked : box27689_4_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram54_run (by decide +kernel)

private def box27689_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram53_right.bind (run row27689Orientation.signs 32 0xa940a043a082827121808271a0514051503121805043827195415341218054a3914354a1a47182712180a175a97475a375a18271a4512180a1878174804354714371))).map Grid.toRows)
private def box27689_4_gram55_run0 : Option (Grid 12) := box27689_4_gram55_run0Rows.map Grid.ofRows
private theorem box27689_4_gram55_run0_eq : (box27689_4_gram53_right.bind (run row27689Orientation.signs 32 0xa940a043a082827121808271a0514051503121805043827195415341218054a3914354a1a47182712180a175a97475a375a18271a4512180a1878174804354714371)) = box27689_4_gram55_run0 := by decide +kernel

private def box27689_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram55_run0.bind (run row27689Orientation.signs 1 0xa940))).map Grid.toRows)
private def box27689_4_gram55_run32 : Option (Grid 12) := box27689_4_gram55_run32Rows.map Grid.ofRows
private theorem box27689_4_gram55_run32_eq : (box27689_4_gram55_run0.bind (run row27689Orientation.signs 1 0xa940)) = box27689_4_gram55_run32 := by decide +kernel

private theorem box27689_4_gram55_run : box27689_4_gram53_right.bind (run row27689Orientation.signs 33 0xa940a043a082827121808271a0514051503121805043827195415341218054a3914354a1a47182712180a175a97475a375a18271a4512180a1878174804354714371) = box27689_4_gram55_run32 :=
  run_from_eq row27689Orientation.signs 32 1 0xa940a043a082827121808271a0514051503121805043827195415341218054a3914354a1a47182712180a175a97475a375a18271a4512180a1878174804354714371 box27689_4_gram55_run0_eq (box27689_4_gram55_run32_eq)

private def box27689_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram55_run32 0 0 3 7 (136958655073413) false).map Grid.toRows)
private def box27689_4_gram55_left : Option (Grid 12) := box27689_4_gram55_leftRows.map Grid.ofRows
private theorem box27689_4_gram55_left_eq : splitChild? row27689Orientation.signs box27689_4_gram55_run32 0 0 3 7 (136958655073413) false = box27689_4_gram55_left := by decide +kernel

private def box27689_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram55_run32 0 0 3 7 (136958655073413) true).map Grid.toRows)
private def box27689_4_gram55_right : Option (Grid 12) := box27689_4_gram55_rightRows.map Grid.ofRows
private theorem box27689_4_gram55_right_eq : splitChild? row27689Orientation.signs box27689_4_gram55_run32 0 0 3 7 (136958655073413) true = box27689_4_gram55_right := by decide +kernel

private def box27689_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram55_left.bind (run row27689Orientation.signs 28 0xa15353a2a352a15232a052b6b2818271a0512180b597b197b175a17597a395a375a352a3b193957182712180a387a1878173807397537031))).map Grid.toRows)
private def box27689_4_gram56_run0 : Option (Grid 12) := box27689_4_gram56_run0Rows.map Grid.ofRows
private theorem box27689_4_gram56_run0_eq : (box27689_4_gram55_left.bind (run row27689Orientation.signs 28 0xa15353a2a352a15232a052b6b2818271a0512180b597b197b175a17597a395a375a352a3b193957182712180a387a1878173807397537031)) = box27689_4_gram56_run0 := by decide +kernel

private theorem box27689_4_gram56_run : box27689_4_gram55_left.bind (run row27689Orientation.signs 28 0xa15353a2a352a15232a052b6b2818271a0512180b597b197b175a17597a395a375a352a3b193957182712180a387a1878173807397537031) = box27689_4_gram56_run0 :=
  box27689_4_gram56_run0_eq

def box27689_4_gram56 : Tree 12 := .close 28 0xa15353a2a352a15232a052b6b2818271a0512180b597b197b175a17597a395a375a352a3b193957182712180a387a1878173807397537031
private theorem box27689_4_gram56_checked : box27689_4_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram56_run (by decide +kernel)

private def box27689_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram55_right.bind (run row27689Orientation.signs 12 0x52b652a3b571b27132a02180b197a387804380a243719731))).map Grid.toRows)
private def box27689_4_gram57_run0 : Option (Grid 12) := box27689_4_gram57_run0Rows.map Grid.ofRows
private theorem box27689_4_gram57_run0_eq : (box27689_4_gram55_right.bind (run row27689Orientation.signs 12 0x52b652a3b571b27132a02180b197a387804380a243719731)) = box27689_4_gram57_run0 := by decide +kernel

private theorem box27689_4_gram57_run : box27689_4_gram55_right.bind (run row27689Orientation.signs 12 0x52b652a3b571b27132a02180b197a387804380a243719731) = box27689_4_gram57_run0 :=
  box27689_4_gram57_run0_eq

def box27689_4_gram57 : Tree 12 := .close 12 0x52b652a3b571b27132a02180b197a387804380a243719731
private theorem box27689_4_gram57_checked : box27689_4_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram57_run (by decide +kernel)

def box27689_4_gram55 : Tree 12 := .split 33 0xa940a043a082827121808271a0514051503121805043827195415341218054a3914354a1a47182712180a175a97475a375a18271a4512180a1878174804354714371 3 7 (136958655073413) box27689_4_gram56 box27689_4_gram57
private theorem box27689_4_gram55_checked : box27689_4_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram53_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram55_run box27689_4_gram55_left_eq box27689_4_gram55_right_eq box27689_4_gram56_checked box27689_4_gram57_checked

def box27689_4_gram53 : Tree 12 := .split 5 0xa387b193827391738073 1 7 (-41371205271069) box27689_4_gram54 box27689_4_gram55
private theorem box27689_4_gram53_checked : box27689_4_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram52_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram53_run box27689_4_gram53_left_eq box27689_4_gram53_right_eq box27689_4_gram54_checked box27689_4_gram55_checked

private def box27689_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram52_right.bind (run row27689Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27689_4_gram58_run0 : Option (Grid 12) := box27689_4_gram58_run0Rows.map Grid.ofRows
private theorem box27689_4_gram58_run0_eq : (box27689_4_gram52_right.bind (run row27689Orientation.signs 1 0x7043)) = box27689_4_gram58_run0 := by decide +kernel

private theorem box27689_4_gram58_run : box27689_4_gram52_right.bind (run row27689Orientation.signs 1 0x7043) = box27689_4_gram58_run0 :=
  box27689_4_gram58_run0_eq

def box27689_4_gram58 : Tree 12 := .close 1 0x7043
private theorem box27689_4_gram58_checked : box27689_4_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram58_run (by decide +kernel)

def box27689_4_gram52 : Tree 12 := .split 0 0x0 3 7 (159850790940001) box27689_4_gram53 box27689_4_gram58
private theorem box27689_4_gram52_checked : box27689_4_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram52_run box27689_4_gram52_left_eq box27689_4_gram52_right_eq box27689_4_gram53_checked box27689_4_gram58_checked

def box27689_4_gram50 : Tree 12 := .split 1 0xb397 1 7 (-64837470614227) box27689_4_gram51 box27689_4_gram52
theorem box27689_4_gram50_checked : box27689_4_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram50_run box27689_4_gram50_left_eq box27689_4_gram50_right_eq box27689_4_gram51_checked box27689_4_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
