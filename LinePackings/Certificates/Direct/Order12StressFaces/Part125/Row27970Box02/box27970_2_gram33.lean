module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.Bounds

/-! # Gram checks for row 27970 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram1_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
private def box27970_2_gram33_run0 : Option (Grid 12) := box27970_2_gram33_run0Rows.map Grid.ofRows
private theorem box27970_2_gram33_run0_eq : (box27970_2_gram1_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_2_gram33_run0 := by decide +kernel

private theorem box27970_2_gram33_run : box27970_2_gram1_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_2_gram33_run0 :=
  box27970_2_gram33_run0_eq

private def box27970_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram33_run0 0 0 1 11 (63039195157742) false).map Grid.toRows)
private def box27970_2_gram33_left : Option (Grid 12) := box27970_2_gram33_leftRows.map Grid.ofRows
private theorem box27970_2_gram33_left_eq : splitChild? row27970Orientation.signs box27970_2_gram33_run0 0 0 1 11 (63039195157742) false = box27970_2_gram33_left := by decide +kernel

private def box27970_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram33_run0 0 0 1 11 (63039195157742) true).map Grid.toRows)
private def box27970_2_gram33_right : Option (Grid 12) := box27970_2_gram33_rightRows.map Grid.ofRows
private theorem box27970_2_gram33_right_eq : splitChild? row27970Orientation.signs box27970_2_gram33_run0 0 0 1 11 (63039195157742) true = box27970_2_gram33_right := by decide +kernel

private def box27970_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram33_left.bind (run row27970Orientation.signs 2 0xb781b451))).map Grid.toRows)
private def box27970_2_gram34_run0 : Option (Grid 12) := box27970_2_gram34_run0Rows.map Grid.ofRows
private theorem box27970_2_gram34_run0_eq : (box27970_2_gram33_left.bind (run row27970Orientation.signs 2 0xb781b451)) = box27970_2_gram34_run0 := by decide +kernel

private theorem box27970_2_gram34_run : box27970_2_gram33_left.bind (run row27970Orientation.signs 2 0xb781b451) = box27970_2_gram34_run0 :=
  box27970_2_gram34_run0_eq

private def box27970_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram34_run0 0 0 3 11 (-63039195157743) false).map Grid.toRows)
private def box27970_2_gram34_left : Option (Grid 12) := box27970_2_gram34_leftRows.map Grid.ofRows
private theorem box27970_2_gram34_left_eq : splitChild? row27970Orientation.signs box27970_2_gram34_run0 0 0 3 11 (-63039195157743) false = box27970_2_gram34_left := by decide +kernel

private def box27970_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram34_run0 0 0 3 11 (-63039195157743) true).map Grid.toRows)
private def box27970_2_gram34_right : Option (Grid 12) := box27970_2_gram34_rightRows.map Grid.ofRows
private theorem box27970_2_gram34_right_eq : splitChild? row27970Orientation.signs box27970_2_gram34_run0 0 0 3 11 (-63039195157743) true = box27970_2_gram34_right := by decide +kernel

private def box27970_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram34_left.bind (run row27970Orientation.signs 3 0x437198b373b1))).map Grid.toRows)
private def box27970_2_gram35_run0 : Option (Grid 12) := box27970_2_gram35_run0Rows.map Grid.ofRows
private theorem box27970_2_gram35_run0_eq : (box27970_2_gram34_left.bind (run row27970Orientation.signs 3 0x437198b373b1)) = box27970_2_gram35_run0 := by decide +kernel

private theorem box27970_2_gram35_run : box27970_2_gram34_left.bind (run row27970Orientation.signs 3 0x437198b373b1) = box27970_2_gram35_run0 :=
  box27970_2_gram35_run0_eq

private def box27970_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram35_run0 0 0 1 11 (39396362540814) false).map Grid.toRows)
private def box27970_2_gram35_left : Option (Grid 12) := box27970_2_gram35_leftRows.map Grid.ofRows
private theorem box27970_2_gram35_left_eq : splitChild? row27970Orientation.signs box27970_2_gram35_run0 0 0 1 11 (39396362540814) false = box27970_2_gram35_left := by decide +kernel

private def box27970_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram35_run0 0 0 1 11 (39396362540814) true).map Grid.toRows)
private def box27970_2_gram35_right : Option (Grid 12) := box27970_2_gram35_rightRows.map Grid.ofRows
private theorem box27970_2_gram35_right_eq : splitChild? row27970Orientation.signs box27970_2_gram35_run0 0 0 1 11 (39396362540814) true = box27970_2_gram35_right := by decide +kernel

private def box27970_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram35_left.bind (run row27970Orientation.signs 18 0xb78171b4b78171b4b45343b1b78171b4b45343b191b843b7a09573b150b1b781b451b031))).map Grid.toRows)
private def box27970_2_gram36_run0 : Option (Grid 12) := box27970_2_gram36_run0Rows.map Grid.ofRows
private theorem box27970_2_gram36_run0_eq : (box27970_2_gram35_left.bind (run row27970Orientation.signs 18 0xb78171b4b78171b4b45343b1b78171b4b45343b191b843b7a09573b150b1b781b451b031)) = box27970_2_gram36_run0 := by decide +kernel

private theorem box27970_2_gram36_run : box27970_2_gram35_left.bind (run row27970Orientation.signs 18 0xb78171b4b78171b4b45343b1b78171b4b45343b191b843b7a09573b150b1b781b451b031) = box27970_2_gram36_run0 :=
  box27970_2_gram36_run0_eq

private def box27970_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram36_run0 0 0 3 11 (-86682027774671) false).map Grid.toRows)
private def box27970_2_gram36_left : Option (Grid 12) := box27970_2_gram36_leftRows.map Grid.ofRows
private theorem box27970_2_gram36_left_eq : splitChild? row27970Orientation.signs box27970_2_gram36_run0 0 0 3 11 (-86682027774671) false = box27970_2_gram36_left := by decide +kernel

private def box27970_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram36_run0 0 0 3 11 (-86682027774671) true).map Grid.toRows)
private def box27970_2_gram36_right : Option (Grid 12) := box27970_2_gram36_rightRows.map Grid.ofRows
private theorem box27970_2_gram36_right_eq : splitChild? row27970Orientation.signs box27970_2_gram36_run0 0 0 3 11 (-86682027774671) true = box27970_2_gram36_right := by decide +kernel

private def box27970_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram36_left.bind (run row27970Orientation.signs 32 0x654363b143b1b46161b065a064a06430612063b960a9a0b69683a043607263b170b1b781768161b063b961b871b48193b453607243b170b1b781768161b061b896b471b498b394b391b381b3ba53b453b031))).map Grid.toRows)
private def box27970_2_gram37_run0 : Option (Grid 12) := box27970_2_gram37_run0Rows.map Grid.ofRows
private theorem box27970_2_gram37_run0_eq : (box27970_2_gram36_left.bind (run row27970Orientation.signs 32 0x654363b143b1b46161b065a064a06430612063b960a9a0b69683a043607263b170b1b781768161b063b961b871b48193b453607243b170b1b781768161b061b896b471b498b394b391b381b3ba53b453b031)) = box27970_2_gram37_run0 := by decide +kernel

private def box27970_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram37_run0.bind (run row27970Orientation.signs 9 0x654363b143b1b46161b065a064a064306120))).map Grid.toRows)
private def box27970_2_gram37_run32 : Option (Grid 12) := box27970_2_gram37_run32Rows.map Grid.ofRows
private theorem box27970_2_gram37_run32_eq : (box27970_2_gram37_run0.bind (run row27970Orientation.signs 9 0x654363b143b1b46161b065a064a064306120)) = box27970_2_gram37_run32 := by decide +kernel

private theorem box27970_2_gram37_run : box27970_2_gram36_left.bind (run row27970Orientation.signs 41 0x654363b143b1b46161b065a064a06430612063b960a9a0b69683a043607263b170b1b781768161b063b961b871b48193b453607243b170b1b781768161b061b896b471b498b394b391b381b3ba53b453b031) = box27970_2_gram37_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0x654363b143b1b46161b065a064a06430612063b960a9a0b69683a043607263b170b1b781768161b063b961b871b48193b453607243b170b1b781768161b061b896b471b498b394b391b381b3ba53b453b031 box27970_2_gram37_run0_eq (box27970_2_gram37_run32_eq)

def box27970_2_gram37 : Tree 12 := .close 41 0x654363b143b1b46161b065a064a06430612063b960a9a0b69683a043607263b170b1b781768161b063b961b871b48193b453607243b170b1b781768161b061b896b471b498b394b391b381b3ba53b453b031
private theorem box27970_2_gram37_checked : box27970_2_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram37_run (by decide +kernel)

private def box27970_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram36_right.bind (run row27970Orientation.signs 29 0xa082a072a28182712180a8b9a2b6a79571b481939783ba43a143a04375b173b143b170b1b781827121b0b21071b498b391b3b45343b180b1b031))).map Grid.toRows)
private def box27970_2_gram38_run0 : Option (Grid 12) := box27970_2_gram38_run0Rows.map Grid.ofRows
private theorem box27970_2_gram38_run0_eq : (box27970_2_gram36_right.bind (run row27970Orientation.signs 29 0xa082a072a28182712180a8b9a2b6a79571b481939783ba43a143a04375b173b143b170b1b781827121b0b21071b498b391b3b45343b180b1b031)) = box27970_2_gram38_run0 := by decide +kernel

private theorem box27970_2_gram38_run : box27970_2_gram36_right.bind (run row27970Orientation.signs 29 0xa082a072a28182712180a8b9a2b6a79571b481939783ba43a143a04375b173b143b170b1b781827121b0b21071b498b391b3b45343b180b1b031) = box27970_2_gram38_run0 :=
  box27970_2_gram38_run0_eq

def box27970_2_gram38 : Tree 12 := .close 29 0xa082a072a28182712180a8b9a2b6a79571b481939783ba43a143a04375b173b143b170b1b781827121b0b21071b498b391b3b45343b180b1b031
private theorem box27970_2_gram38_checked : box27970_2_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram38_run (by decide +kernel)

def box27970_2_gram36 : Tree 12 := .split 18 0xb78171b4b78171b4b45343b1b78171b4b45343b191b843b7a09573b150b1b781b451b031 3 11 (-86682027774671) box27970_2_gram37 box27970_2_gram38
private theorem box27970_2_gram36_checked : box27970_2_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram36_run box27970_2_gram36_left_eq box27970_2_gram36_right_eq box27970_2_gram37_checked box27970_2_gram38_checked

private def box27970_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram35_right.bind (run row27970Orientation.signs 10 0x71b4b78171b4b781a09575b471b4b04343b1b451))).map Grid.toRows)
private def box27970_2_gram39_run0 : Option (Grid 12) := box27970_2_gram39_run0Rows.map Grid.ofRows
private theorem box27970_2_gram39_run0_eq : (box27970_2_gram35_right.bind (run row27970Orientation.signs 10 0x71b4b78171b4b781a09575b471b4b04343b1b451)) = box27970_2_gram39_run0 := by decide +kernel

private theorem box27970_2_gram39_run : box27970_2_gram35_right.bind (run row27970Orientation.signs 10 0x71b4b78171b4b781a09575b471b4b04343b1b451) = box27970_2_gram39_run0 :=
  box27970_2_gram39_run0_eq

private def box27970_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram39_run0 0 0 3 11 (-86682027774671) false).map Grid.toRows)
private def box27970_2_gram39_left : Option (Grid 12) := box27970_2_gram39_leftRows.map Grid.ofRows
private theorem box27970_2_gram39_left_eq : splitChild? row27970Orientation.signs box27970_2_gram39_run0 0 0 3 11 (-86682027774671) false = box27970_2_gram39_left := by decide +kernel

private def box27970_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram39_run0 0 0 3 11 (-86682027774671) true).map Grid.toRows)
private def box27970_2_gram39_right : Option (Grid 12) := box27970_2_gram39_rightRows.map Grid.ofRows
private theorem box27970_2_gram39_right_eq : splitChild? row27970Orientation.signs box27970_2_gram39_run0 0 0 3 11 (-86682027774671) true = box27970_2_gram39_right := by decide +kernel

private def box27970_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram39_left.bind (run row27970Orientation.signs 31 0xa4304310a3b940a9a0b6ba43607270b1b781768161b0a3b971b48193ba43607270b1b781768161b0a3b991b861b898b394b391b381b3ba4343b140b1b031))).map Grid.toRows)
private def box27970_2_gram40_run0 : Option (Grid 12) := box27970_2_gram40_run0Rows.map Grid.ofRows
private theorem box27970_2_gram40_run0_eq : (box27970_2_gram39_left.bind (run row27970Orientation.signs 31 0xa4304310a3b940a9a0b6ba43607270b1b781768161b0a3b971b48193ba43607270b1b781768161b0a3b991b861b898b394b391b381b3ba4343b140b1b031)) = box27970_2_gram40_run0 := by decide +kernel

private theorem box27970_2_gram40_run : box27970_2_gram39_left.bind (run row27970Orientation.signs 31 0xa4304310a3b940a9a0b6ba43607270b1b781768161b0a3b971b48193ba43607270b1b781768161b0a3b991b861b898b394b391b381b3ba4343b140b1b031) = box27970_2_gram40_run0 :=
  box27970_2_gram40_run0_eq

def box27970_2_gram40 : Tree 12 := .close 31 0xa4304310a3b940a9a0b6ba43607270b1b781768161b0a3b971b48193ba43607270b1b781768161b0a3b991b861b898b394b391b381b3ba4343b140b1b031
private theorem box27970_2_gram40_checked : box27970_2_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram40_run (by decide +kernel)

private def box27970_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram39_right.bind (run row27970Orientation.signs 32 0x708380a2a072706270b1b781a7817681827161b021b0b21060a8a2b6a0b6b2a673b471b480b4a253ba43a043607270b1b7817681527161b021b0b2105210a8b9a3b961b871b498b384b381b3ba4375b143b150b1b781b031))).map Grid.toRows)
private def box27970_2_gram41_run0 : Option (Grid 12) := box27970_2_gram41_run0Rows.map Grid.ofRows
private theorem box27970_2_gram41_run0_eq : (box27970_2_gram39_right.bind (run row27970Orientation.signs 32 0x708380a2a072706270b1b781a7817681827161b021b0b21060a8a2b6a0b6b2a673b471b480b4a253ba43a043607270b1b7817681527161b021b0b2105210a8b9a3b961b871b498b384b381b3ba4375b143b150b1b781b031)) = box27970_2_gram41_run0 := by decide +kernel

private def box27970_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram41_run0.bind (run row27970Orientation.signs 12 0x708380a2a072706270b1b781a7817681827161b021b0b210))).map Grid.toRows)
private def box27970_2_gram41_run32 : Option (Grid 12) := box27970_2_gram41_run32Rows.map Grid.ofRows
private theorem box27970_2_gram41_run32_eq : (box27970_2_gram41_run0.bind (run row27970Orientation.signs 12 0x708380a2a072706270b1b781a7817681827161b021b0b210)) = box27970_2_gram41_run32 := by decide +kernel

private theorem box27970_2_gram41_run : box27970_2_gram39_right.bind (run row27970Orientation.signs 44 0x708380a2a072706270b1b781a7817681827161b021b0b21060a8a2b6a0b6b2a673b471b480b4a253ba43a043607270b1b7817681527161b021b0b2105210a8b9a3b961b871b498b384b381b3ba4375b143b150b1b781b031) = box27970_2_gram41_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0x708380a2a072706270b1b781a7817681827161b021b0b21060a8a2b6a0b6b2a673b471b480b4a253ba43a043607270b1b7817681527161b021b0b2105210a8b9a3b961b871b498b384b381b3ba4375b143b150b1b781b031 box27970_2_gram41_run0_eq (box27970_2_gram41_run32_eq)

def box27970_2_gram41 : Tree 12 := .close 44 0x708380a2a072706270b1b781a7817681827161b021b0b21060a8a2b6a0b6b2a673b471b480b4a253ba43a043607270b1b7817681527161b021b0b2105210a8b9a3b961b871b498b384b381b3ba4375b143b150b1b781b031
private theorem box27970_2_gram41_checked : box27970_2_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram41_run (by decide +kernel)

def box27970_2_gram39 : Tree 12 := .split 10 0x71b4b78171b4b781a09575b471b4b04343b1b451 3 11 (-86682027774671) box27970_2_gram40 box27970_2_gram41
private theorem box27970_2_gram39_checked : box27970_2_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram39_run box27970_2_gram39_left_eq box27970_2_gram39_right_eq box27970_2_gram40_checked box27970_2_gram41_checked

def box27970_2_gram35 : Tree 12 := .split 3 0x437198b373b1 1 11 (39396362540814) box27970_2_gram36 box27970_2_gram39
private theorem box27970_2_gram35_checked : box27970_2_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram35_run box27970_2_gram35_left_eq box27970_2_gram35_right_eq box27970_2_gram36_checked box27970_2_gram39_checked

private def box27970_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram34_right.bind (run row27970Orientation.signs 14 0xa25452a342a343b1a2b6b45343b14371b2105210ba5373b150b1b031))).map Grid.toRows)
private def box27970_2_gram42_run0 : Option (Grid 12) := box27970_2_gram42_run0Rows.map Grid.ofRows
private theorem box27970_2_gram42_run0_eq : (box27970_2_gram34_right.bind (run row27970Orientation.signs 14 0xa25452a342a343b1a2b6b45343b14371b2105210ba5373b150b1b031)) = box27970_2_gram42_run0 := by decide +kernel

private theorem box27970_2_gram42_run : box27970_2_gram34_right.bind (run row27970Orientation.signs 14 0xa25452a342a343b1a2b6b45343b14371b2105210ba5373b150b1b031) = box27970_2_gram42_run0 :=
  box27970_2_gram42_run0_eq

def box27970_2_gram42 : Tree 12 := .close 14 0xa25452a342a343b1a2b6b45343b14371b2105210ba5373b150b1b031
private theorem box27970_2_gram42_checked : box27970_2_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram42_run (by decide +kernel)

def box27970_2_gram34 : Tree 12 := .split 2 0xb781b451 3 11 (-63039195157743) box27970_2_gram35 box27970_2_gram42
private theorem box27970_2_gram34_checked : box27970_2_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram34_run box27970_2_gram34_left_eq box27970_2_gram34_right_eq box27970_2_gram35_checked box27970_2_gram42_checked

private def box27970_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram33_right.bind (run row27970Orientation.signs 2 0x75b4b451))).map Grid.toRows)
private def box27970_2_gram43_run0 : Option (Grid 12) := box27970_2_gram43_run0Rows.map Grid.ofRows
private theorem box27970_2_gram43_run0_eq : (box27970_2_gram33_right.bind (run row27970Orientation.signs 2 0x75b4b451)) = box27970_2_gram43_run0 := by decide +kernel

private theorem box27970_2_gram43_run : box27970_2_gram33_right.bind (run row27970Orientation.signs 2 0x75b4b451) = box27970_2_gram43_run0 :=
  box27970_2_gram43_run0_eq

private def box27970_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram43_run0 0 0 3 11 (-63039195157743) false).map Grid.toRows)
private def box27970_2_gram43_left : Option (Grid 12) := box27970_2_gram43_leftRows.map Grid.ofRows
private theorem box27970_2_gram43_left_eq : splitChild? row27970Orientation.signs box27970_2_gram43_run0 0 0 3 11 (-63039195157743) false = box27970_2_gram43_left := by decide +kernel

private def box27970_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram43_run0 0 0 3 11 (-63039195157743) true).map Grid.toRows)
private def box27970_2_gram43_right : Option (Grid 12) := box27970_2_gram43_rightRows.map Grid.ofRows
private theorem box27970_2_gram43_right_eq : splitChild? row27970Orientation.signs box27970_2_gram43_run0 0 0 3 11 (-63039195157743) true = box27970_2_gram43_right := by decide +kernel

private theorem box27970_2_gram44_run : box27970_2_gram43_left.bind (run row27970Orientation.signs 0 0x0) = box27970_2_gram43_left :=
  run_from_zero row27970Orientation.signs 0 box27970_2_gram43_left

private def box27970_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram43_left 0 0 1 11 (86682027774670) false).map Grid.toRows)
private def box27970_2_gram44_left : Option (Grid 12) := box27970_2_gram44_leftRows.map Grid.ofRows
private theorem box27970_2_gram44_left_eq : splitChild? row27970Orientation.signs box27970_2_gram43_left 0 0 1 11 (86682027774670) false = box27970_2_gram44_left := by decide +kernel

private def box27970_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram43_left 0 0 1 11 (86682027774670) true).map Grid.toRows)
private def box27970_2_gram44_right : Option (Grid 12) := box27970_2_gram44_rightRows.map Grid.ofRows
private theorem box27970_2_gram44_right_eq : splitChild? row27970Orientation.signs box27970_2_gram43_left 0 0 1 11 (86682027774670) true = box27970_2_gram44_right := by decide +kernel

private def box27970_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram44_left.bind (run row27970Orientation.signs 6 0x61b4b27475b1b781b451b031))).map Grid.toRows)
private def box27970_2_gram45_run0 : Option (Grid 12) := box27970_2_gram45_run0Rows.map Grid.ofRows
private theorem box27970_2_gram45_run0_eq : (box27970_2_gram44_left.bind (run row27970Orientation.signs 6 0x61b4b27475b1b781b451b031)) = box27970_2_gram45_run0 := by decide +kernel

private theorem box27970_2_gram45_run : box27970_2_gram44_left.bind (run row27970Orientation.signs 6 0x61b4b27475b1b781b451b031) = box27970_2_gram45_run0 :=
  box27970_2_gram45_run0_eq

private def box27970_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram45_run0 0 0 3 11 (-86682027774671) false).map Grid.toRows)
private def box27970_2_gram45_left : Option (Grid 12) := box27970_2_gram45_leftRows.map Grid.ofRows
private theorem box27970_2_gram45_left_eq : splitChild? row27970Orientation.signs box27970_2_gram45_run0 0 0 3 11 (-86682027774671) false = box27970_2_gram45_left := by decide +kernel

private def box27970_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram45_run0 0 0 3 11 (-86682027774671) true).map Grid.toRows)
private def box27970_2_gram45_right : Option (Grid 12) := box27970_2_gram45_rightRows.map Grid.ofRows
private theorem box27970_2_gram45_right_eq : splitChild? row27970Orientation.signs box27970_2_gram45_run0 0 0 3 11 (-86682027774671) true = box27970_2_gram45_right := by decide +kernel

private def box27970_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram45_left.bind (run row27970Orientation.signs 5 0xb04343b143b861b898b3))).map Grid.toRows)
private def box27970_2_gram46_run0 : Option (Grid 12) := box27970_2_gram46_run0Rows.map Grid.ofRows
private theorem box27970_2_gram46_run0_eq : (box27970_2_gram45_left.bind (run row27970Orientation.signs 5 0xb04343b143b861b898b3)) = box27970_2_gram46_run0 := by decide +kernel

private theorem box27970_2_gram46_run : box27970_2_gram45_left.bind (run row27970Orientation.signs 5 0xb04343b143b861b898b3) = box27970_2_gram46_run0 :=
  box27970_2_gram46_run0_eq

private def box27970_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram46_run0 0 0 1 11 (74860611466206) false).map Grid.toRows)
private def box27970_2_gram46_left : Option (Grid 12) := box27970_2_gram46_leftRows.map Grid.ofRows
private theorem box27970_2_gram46_left_eq : splitChild? row27970Orientation.signs box27970_2_gram46_run0 0 0 1 11 (74860611466206) false = box27970_2_gram46_left := by decide +kernel

private def box27970_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram46_run0 0 0 1 11 (74860611466206) true).map Grid.toRows)
private def box27970_2_gram46_right : Option (Grid 12) := box27970_2_gram46_rightRows.map Grid.ofRows
private theorem box27970_2_gram46_right_eq : splitChild? row27970Orientation.signs box27970_2_gram46_run0 0 0 1 11 (74860611466206) true = box27970_2_gram46_right := by decide +kernel

private def box27970_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram46_left.bind (run row27970Orientation.signs 22 0xb0a6a053607270b160b1b781768161b0ba40a3b961b8a0b681b3a053ba4353b143b160b150b140b1b451b031))).map Grid.toRows)
private def box27970_2_gram47_run0 : Option (Grid 12) := box27970_2_gram47_run0Rows.map Grid.ofRows
private theorem box27970_2_gram47_run0_eq : (box27970_2_gram46_left.bind (run row27970Orientation.signs 22 0xb0a6a053607270b160b1b781768161b0ba40a3b961b8a0b681b3a053ba4353b143b160b150b140b1b451b031)) = box27970_2_gram47_run0 := by decide +kernel

private theorem box27970_2_gram47_run : box27970_2_gram46_left.bind (run row27970Orientation.signs 22 0xb0a6a053607270b160b1b781768161b0ba40a3b961b8a0b681b3a053ba4353b143b160b150b140b1b451b031) = box27970_2_gram47_run0 :=
  box27970_2_gram47_run0_eq

def box27970_2_gram47 : Tree 12 := .close 22 0xb0a6a053607270b160b1b781768161b0ba40a3b961b8a0b681b3a053ba4353b143b160b150b140b1b451b031
private theorem box27970_2_gram47_checked : box27970_2_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram47_run (by decide +kernel)

private def box27970_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram46_right.bind (run row27970Orientation.signs 32 0x312032b921b792b6b2a6ba53a25352b19281b271827152b021b092303210b2a6a395ba53a2539053b78152717541534121b0a39596b471b4b27494b391b381b353b143b152b150b1b781b451b031))).map Grid.toRows)
private def box27970_2_gram48_run0 : Option (Grid 12) := box27970_2_gram48_run0Rows.map Grid.ofRows
private theorem box27970_2_gram48_run0_eq : (box27970_2_gram46_right.bind (run row27970Orientation.signs 32 0x312032b921b792b6b2a6ba53a25352b19281b271827152b021b092303210b2a6a395ba53a2539053b78152717541534121b0a39596b471b4b27494b391b381b353b143b152b150b1b781b451b031)) = box27970_2_gram48_run0 := by decide +kernel

private def box27970_2_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram48_run0.bind (run row27970Orientation.signs 7 0x312032b921b792b6b2a6ba53a253))).map Grid.toRows)
private def box27970_2_gram48_run32 : Option (Grid 12) := box27970_2_gram48_run32Rows.map Grid.ofRows
private theorem box27970_2_gram48_run32_eq : (box27970_2_gram48_run0.bind (run row27970Orientation.signs 7 0x312032b921b792b6b2a6ba53a253)) = box27970_2_gram48_run32 := by decide +kernel

private theorem box27970_2_gram48_run : box27970_2_gram46_right.bind (run row27970Orientation.signs 39 0x312032b921b792b6b2a6ba53a25352b19281b271827152b021b092303210b2a6a395ba53a2539053b78152717541534121b0a39596b471b4b27494b391b381b353b143b152b150b1b781b451b031) = box27970_2_gram48_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x312032b921b792b6b2a6ba53a25352b19281b271827152b021b092303210b2a6a395ba53a2539053b78152717541534121b0a39596b471b4b27494b391b381b353b143b152b150b1b781b451b031 box27970_2_gram48_run0_eq (box27970_2_gram48_run32_eq)

def box27970_2_gram48 : Tree 12 := .close 39 0x312032b921b792b6b2a6ba53a25352b19281b271827152b021b092303210b2a6a395ba53a2539053b78152717541534121b0a39596b471b4b27494b391b381b353b143b152b150b1b781b451b031
private theorem box27970_2_gram48_checked : box27970_2_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram48_run (by decide +kernel)

def box27970_2_gram46 : Tree 12 := .split 5 0xb04343b143b861b898b3 1 11 (74860611466206) box27970_2_gram47 box27970_2_gram48
private theorem box27970_2_gram46_checked : box27970_2_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram46_run box27970_2_gram46_left_eq box27970_2_gram46_right_eq box27970_2_gram47_checked box27970_2_gram48_checked

private def box27970_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram45_right.bind (run row27970Orientation.signs 21 0xb21021b7b2a6a25352b03210a3b9b2a6a253ba4350b1b7815271b03121b0521081b3b043504353b143b1))).map Grid.toRows)
private def box27970_2_gram49_run0 : Option (Grid 12) := box27970_2_gram49_run0Rows.map Grid.ofRows
private theorem box27970_2_gram49_run0_eq : (box27970_2_gram45_right.bind (run row27970Orientation.signs 21 0xb21021b7b2a6a25352b03210a3b9b2a6a253ba4350b1b7815271b03121b0521081b3b043504353b143b1)) = box27970_2_gram49_run0 := by decide +kernel

private theorem box27970_2_gram49_run : box27970_2_gram45_right.bind (run row27970Orientation.signs 21 0xb21021b7b2a6a25352b03210a3b9b2a6a253ba4350b1b7815271b03121b0521081b3b043504353b143b1) = box27970_2_gram49_run0 :=
  box27970_2_gram49_run0_eq

def box27970_2_gram49 : Tree 12 := .close 21 0xb21021b7b2a6a25352b03210a3b9b2a6a253ba4350b1b7815271b03121b0521081b3b043504353b143b1
private theorem box27970_2_gram49_checked : box27970_2_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram49_run (by decide +kernel)

def box27970_2_gram45 : Tree 12 := .split 6 0x61b4b27475b1b781b451b031 3 11 (-86682027774671) box27970_2_gram46 box27970_2_gram49
private theorem box27970_2_gram45_checked : box27970_2_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram45_run box27970_2_gram45_left_eq box27970_2_gram45_right_eq box27970_2_gram46_checked box27970_2_gram49_checked

private def box27970_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram44_right.bind (run row27970Orientation.signs 22 0x71b45274b154b781b451754171b4b154b781b45171b4b154b781b451b154b45171b4b15475b1b781b451b051))).map Grid.toRows)
private def box27970_2_gram50_run0 : Option (Grid 12) := box27970_2_gram50_run0Rows.map Grid.ofRows
private theorem box27970_2_gram50_run0_eq : (box27970_2_gram44_right.bind (run row27970Orientation.signs 22 0x71b45274b154b781b451754171b4b154b781b45171b4b154b781b451b154b45171b4b15475b1b781b451b051)) = box27970_2_gram50_run0 := by decide +kernel

private theorem box27970_2_gram50_run : box27970_2_gram44_right.bind (run row27970Orientation.signs 22 0x71b45274b154b781b451754171b4b154b781b45171b4b154b781b451b154b45171b4b15475b1b781b451b051) = box27970_2_gram50_run0 :=
  box27970_2_gram50_run0_eq

private def box27970_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram50_run0 0 0 3 11 (-86682027774671) false).map Grid.toRows)
private def box27970_2_gram50_left : Option (Grid 12) := box27970_2_gram50_leftRows.map Grid.ofRows
private theorem box27970_2_gram50_left_eq : splitChild? row27970Orientation.signs box27970_2_gram50_run0 0 0 3 11 (-86682027774671) false = box27970_2_gram50_left := by decide +kernel

private def box27970_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram50_run0 0 0 3 11 (-86682027774671) true).map Grid.toRows)
private def box27970_2_gram50_right : Option (Grid 12) := box27970_2_gram50_rightRows.map Grid.ofRows
private theorem box27970_2_gram50_right_eq : splitChild? row27970Orientation.signs box27970_2_gram50_run0 0 0 3 11 (-86682027774671) true = box27970_2_gram50_right := by decide +kernel

private def box27970_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram50_left.bind (run row27970Orientation.signs 19 0x5274b15484b152b1b451b74175415341b03143b871b4b15443b1b451b154b451b154b781b451))).map Grid.toRows)
private def box27970_2_gram51_run0 : Option (Grid 12) := box27970_2_gram51_run0Rows.map Grid.ofRows
private theorem box27970_2_gram51_run0_eq : (box27970_2_gram50_left.bind (run row27970Orientation.signs 19 0x5274b15484b152b1b451b74175415341b03143b871b4b15443b1b451b154b451b154b781b451)) = box27970_2_gram51_run0 := by decide +kernel

private theorem box27970_2_gram51_run : box27970_2_gram50_left.bind (run row27970Orientation.signs 19 0x5274b15484b152b1b451b74175415341b03143b871b4b15443b1b451b154b451b154b781b451) = box27970_2_gram51_run0 :=
  box27970_2_gram51_run0_eq

private def box27970_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram51_run0 0 0 3 11 (-98503444083135) false).map Grid.toRows)
private def box27970_2_gram51_left : Option (Grid 12) := box27970_2_gram51_leftRows.map Grid.ofRows
private theorem box27970_2_gram51_left_eq : splitChild? row27970Orientation.signs box27970_2_gram51_run0 0 0 3 11 (-98503444083135) false = box27970_2_gram51_left := by decide +kernel

private def box27970_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram51_run0 0 0 3 11 (-98503444083135) true).map Grid.toRows)
private def box27970_2_gram51_right : Option (Grid 12) := box27970_2_gram51_rightRows.map Grid.ofRows
private theorem box27970_2_gram51_right_eq : splitChild? row27970Orientation.signs box27970_2_gram51_run0 0 0 3 11 (-98503444083135) true = box27970_2_gram51_right := by decide +kernel

private def box27970_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram51_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a25392818271529092302130321092a632a55274a25342b0219092303210a3b9b2a692a65274ba53a253b05350b142b021b052b6b2a6527465a3a253b05350b142b0a3b952b6b2a665a39083ba53a253b05363b9a39595b3968380915341403163b997b843b863b498b352b391b343b150b1b031))).map Grid.toRows)
private def box27970_2_gram52_run0 : Option (Grid 12) := box27970_2_gram52_run0Rows.map Grid.ofRows
private theorem box27970_2_gram52_run0_eq : (box27970_2_gram51_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a25392818271529092302130321092a632a55274a25342b0219092303210a3b9b2a692a65274ba53a253b05350b142b021b052b6b2a6527465a3a253b05350b142b0a3b952b6b2a665a39083ba53a253b05363b9a39595b3968380915341403163b997b843b863b498b352b391b343b150b1b031)) = box27970_2_gram52_run0 := by decide +kernel

private def box27970_2_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram52_run0.bind (run row27970Orientation.signs 31 0x321032b92197b2a692a5a25392818271529092302130321092a632a55274a25342b0219092303210a3b9b2a692a65274ba53a253b05350b142b021b052b6))).map Grid.toRows)
private def box27970_2_gram52_run32 : Option (Grid 12) := box27970_2_gram52_run32Rows.map Grid.ofRows
private theorem box27970_2_gram52_run32_eq : (box27970_2_gram52_run0.bind (run row27970Orientation.signs 31 0x321032b92197b2a692a5a25392818271529092302130321092a632a55274a25342b0219092303210a3b9b2a692a65274ba53a253b05350b142b021b052b6)) = box27970_2_gram52_run32 := by decide +kernel

private theorem box27970_2_gram52_run : box27970_2_gram51_left.bind (run row27970Orientation.signs 63 0x321032b92197b2a692a5a25392818271529092302130321092a632a55274a25342b0219092303210a3b9b2a692a65274ba53a253b05350b142b021b052b6b2a6527465a3a253b05350b142b0a3b952b6b2a665a39083ba53a253b05363b9a39595b3968380915341403163b997b843b863b498b352b391b343b150b1b031) = box27970_2_gram52_run32 :=
  run_from_eq row27970Orientation.signs 32 31 0x321032b92197b2a692a5a25392818271529092302130321092a632a55274a25342b0219092303210a3b9b2a692a65274ba53a253b05350b142b021b052b6b2a6527465a3a253b05350b142b0a3b952b6b2a665a39083ba53a253b05363b9a39595b3968380915341403163b997b843b863b498b352b391b343b150b1b031 box27970_2_gram52_run0_eq (box27970_2_gram52_run32_eq)

def box27970_2_gram52 : Tree 12 := .close 63 0x321032b92197b2a692a5a25392818271529092302130321092a632a55274a25342b0219092303210a3b9b2a692a65274ba53a253b05350b142b021b052b6b2a6527465a3a253b05350b142b0a3b952b6b2a665a39083ba53a253b05363b9a39595b3968380915341403163b997b843b863b498b352b391b343b150b1b031
private theorem box27970_2_gram52_checked : box27970_2_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram51_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram52_run (by decide +kernel)

private def box27970_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram51_right.bind (run row27970Orientation.signs 32 0xb0a4a0b2b0a2ba62a062a281b271827121303210a8b9b2a632a5a1845274ba53a253a05352b152b042b021b0a8b9a3b9b2a6a1b3ba53a25360b150b140b1b031a3b961b3ba53b05350b15341a3b963b996b498b394b3ba5343b1))).map Grid.toRows)
private def box27970_2_gram53_run0 : Option (Grid 12) := box27970_2_gram53_run0Rows.map Grid.ofRows
private theorem box27970_2_gram53_run0_eq : (box27970_2_gram51_right.bind (run row27970Orientation.signs 32 0xb0a4a0b2b0a2ba62a062a281b271827121303210a8b9b2a632a5a1845274ba53a253a05352b152b042b021b0a8b9a3b9b2a6a1b3ba53a25360b150b140b1b031a3b961b3ba53b05350b15341a3b963b996b498b394b3ba5343b1)) = box27970_2_gram53_run0 := by decide +kernel

private def box27970_2_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram53_run0.bind (run row27970Orientation.signs 13 0xb0a4a0b2b0a2ba62a062a281b271827121303210a8b9b2a632a5))).map Grid.toRows)
private def box27970_2_gram53_run32 : Option (Grid 12) := box27970_2_gram53_run32Rows.map Grid.ofRows
private theorem box27970_2_gram53_run32_eq : (box27970_2_gram53_run0.bind (run row27970Orientation.signs 13 0xb0a4a0b2b0a2ba62a062a281b271827121303210a8b9b2a632a5)) = box27970_2_gram53_run32 := by decide +kernel

private theorem box27970_2_gram53_run : box27970_2_gram51_right.bind (run row27970Orientation.signs 45 0xb0a4a0b2b0a2ba62a062a281b271827121303210a8b9b2a632a5a1845274ba53a253a05352b152b042b021b0a8b9a3b9b2a6a1b3ba53a25360b150b140b1b031a3b961b3ba53b05350b15341a3b963b996b498b394b3ba5343b1) = box27970_2_gram53_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0xb0a4a0b2b0a2ba62a062a281b271827121303210a8b9b2a632a5a1845274ba53a253a05352b152b042b021b0a8b9a3b9b2a6a1b3ba53a25360b150b140b1b031a3b961b3ba53b05350b15341a3b963b996b498b394b3ba5343b1 box27970_2_gram53_run0_eq (box27970_2_gram53_run32_eq)

def box27970_2_gram53 : Tree 12 := .close 45 0xb0a4a0b2b0a2ba62a062a281b271827121303210a8b9b2a632a5a1845274ba53a253a05352b152b042b021b0a8b9a3b9b2a6a1b3ba53a25360b150b140b1b031a3b961b3ba53b05350b15341a3b963b996b498b394b3ba5343b1
private theorem box27970_2_gram53_checked : box27970_2_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram53_run (by decide +kernel)

def box27970_2_gram51 : Tree 12 := .split 19 0x5274b15484b152b1b451b74175415341b03143b871b4b15443b1b451b154b451b154b781b451 3 11 (-98503444083135) box27970_2_gram52 box27970_2_gram53
private theorem box27970_2_gram51_checked : box27970_2_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram51_run box27970_2_gram51_left_eq box27970_2_gram51_right_eq box27970_2_gram52_checked box27970_2_gram53_checked

private def box27970_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram50_right.bind (run row27970Orientation.signs 32 0x21b6618282b1b271827161b021303210b2a632a5a39571b4527452b160b1a2818271b7415341b03152b042b061b021b0a8b961b8b2a6a184b15481b3ba53a253a14384b143b152b150b140b1b4515341b03121b0a8b9b2a6a3955274b15498b3ba53a253b04353b143b152b1b4517541b031))).map Grid.toRows)
private def box27970_2_gram54_run0 : Option (Grid 12) := box27970_2_gram54_run0Rows.map Grid.ofRows
private theorem box27970_2_gram54_run0_eq : (box27970_2_gram50_right.bind (run row27970Orientation.signs 32 0x21b6618282b1b271827161b021303210b2a632a5a39571b4527452b160b1a2818271b7415341b03152b042b061b021b0a8b961b8b2a6a184b15481b3ba53a253a14384b143b152b150b140b1b4515341b03121b0a8b9b2a6a3955274b15498b3ba53a253b04353b143b152b1b4517541b031)) = box27970_2_gram54_run0 := by decide +kernel

private def box27970_2_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram54_run0.bind (run row27970Orientation.signs 25 0x21b6618282b1b271827161b021303210b2a632a5a39571b4527452b160b1a2818271b7415341b03152b042b061b021b0a8b9))).map Grid.toRows)
private def box27970_2_gram54_run32 : Option (Grid 12) := box27970_2_gram54_run32Rows.map Grid.ofRows
private theorem box27970_2_gram54_run32_eq : (box27970_2_gram54_run0.bind (run row27970Orientation.signs 25 0x21b6618282b1b271827161b021303210b2a632a5a39571b4527452b160b1a2818271b7415341b03152b042b061b021b0a8b9)) = box27970_2_gram54_run32 := by decide +kernel

private theorem box27970_2_gram54_run : box27970_2_gram50_right.bind (run row27970Orientation.signs 57 0x21b6618282b1b271827161b021303210b2a632a5a39571b4527452b160b1a2818271b7415341b03152b042b061b021b0a8b961b8b2a6a184b15481b3ba53a253a14384b143b152b150b140b1b4515341b03121b0a8b9b2a6a3955274b15498b3ba53a253b04353b143b152b1b4517541b031) = box27970_2_gram54_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0x21b6618282b1b271827161b021303210b2a632a5a39571b4527452b160b1a2818271b7415341b03152b042b061b021b0a8b961b8b2a6a184b15481b3ba53a253a14384b143b152b150b140b1b4515341b03121b0a8b9b2a6a3955274b15498b3ba53a253b04353b143b152b1b4517541b031 box27970_2_gram54_run0_eq (box27970_2_gram54_run32_eq)

def box27970_2_gram54 : Tree 12 := .close 57 0x21b6618282b1b271827161b021303210b2a632a5a39571b4527452b160b1a2818271b7415341b03152b042b061b021b0a8b961b8b2a6a184b15481b3ba53a253a14384b143b152b150b140b1b4515341b03121b0a8b9b2a6a3955274b15498b3ba53a253b04353b143b152b1b4517541b031
private theorem box27970_2_gram54_checked : box27970_2_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram54_run (by decide +kernel)

def box27970_2_gram50 : Tree 12 := .split 22 0x71b45274b154b781b451754171b4b154b781b45171b4b154b781b451b154b45171b4b15475b1b781b451b051 3 11 (-86682027774671) box27970_2_gram51 box27970_2_gram54
private theorem box27970_2_gram50_checked : box27970_2_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram44_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram50_run box27970_2_gram50_left_eq box27970_2_gram50_right_eq box27970_2_gram51_checked box27970_2_gram54_checked

def box27970_2_gram44 : Tree 12 := .split 0 0x0 1 11 (86682027774670) box27970_2_gram45 box27970_2_gram50
private theorem box27970_2_gram44_checked : box27970_2_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram43_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram44_run box27970_2_gram44_left_eq box27970_2_gram44_right_eq box27970_2_gram45_checked box27970_2_gram50_checked

private def box27970_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram43_right.bind (run row27970Orientation.signs 23 0xa8b9ba53a3b9b39898b3ba53b398a09598b3b39898b391b8b39898b381b361b38593b03163b8b39898b3b04343b1))).map Grid.toRows)
private def box27970_2_gram55_run0 : Option (Grid 12) := box27970_2_gram55_run0Rows.map Grid.ofRows
private theorem box27970_2_gram55_run0_eq : (box27970_2_gram43_right.bind (run row27970Orientation.signs 23 0xa8b9ba53a3b9b39898b3ba53b398a09598b3b39898b391b8b39898b381b361b38593b03163b8b39898b3b04343b1)) = box27970_2_gram55_run0 := by decide +kernel

private theorem box27970_2_gram55_run : box27970_2_gram43_right.bind (run row27970Orientation.signs 23 0xa8b9ba53a3b9b39898b3ba53b398a09598b3b39898b391b8b39898b381b361b38593b03163b8b39898b3b04343b1) = box27970_2_gram55_run0 :=
  box27970_2_gram55_run0_eq

private def box27970_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram55_run0 0 0 1 11 (86682027774670) false).map Grid.toRows)
private def box27970_2_gram55_left : Option (Grid 12) := box27970_2_gram55_leftRows.map Grid.ofRows
private theorem box27970_2_gram55_left_eq : splitChild? row27970Orientation.signs box27970_2_gram55_run0 0 0 1 11 (86682027774670) false = box27970_2_gram55_left := by decide +kernel

private def box27970_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram55_run0 0 0 1 11 (86682027774670) true).map Grid.toRows)
private def box27970_2_gram55_right : Option (Grid 12) := box27970_2_gram55_rightRows.map Grid.ofRows
private theorem box27970_2_gram55_right_eq : splitChild? row27970Orientation.signs box27970_2_gram55_run0 0 0 1 11 (86682027774670) true = box27970_2_gram55_right := by decide +kernel

private def box27970_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram55_left.bind (run row27970Orientation.signs 25 0xa53252b15281b261826161b021b0b21061a860a8a2b6a0b6b2a6a19485b394b391b381b380b3ba4353b143b1b451b031b210))).map Grid.toRows)
private def box27970_2_gram56_run0 : Option (Grid 12) := box27970_2_gram56_run0Rows.map Grid.ofRows
private theorem box27970_2_gram56_run0_eq : (box27970_2_gram55_left.bind (run row27970Orientation.signs 25 0xa53252b15281b261826161b021b0b21061a860a8a2b6a0b6b2a6a19485b394b391b381b380b3ba4353b143b1b451b031b210)) = box27970_2_gram56_run0 := by decide +kernel

private theorem box27970_2_gram56_run : box27970_2_gram55_left.bind (run row27970Orientation.signs 25 0xa53252b15281b261826161b021b0b21061a860a8a2b6a0b6b2a6a19485b394b391b381b380b3ba4353b143b1b451b031b210) = box27970_2_gram56_run0 :=
  box27970_2_gram56_run0_eq

def box27970_2_gram56 : Tree 12 := .close 25 0xa53252b15281b261826161b021b0b21061a860a8a2b6a0b6b2a6a19485b394b391b381b380b3ba4353b143b1b451b031b210
private theorem box27970_2_gram56_checked : box27970_2_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram55_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram56_run (by decide +kernel)

private def box27970_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram55_right.bind (run row27970Orientation.signs 24 0x706260b170919781768161b097b861a860a8a0b671b4a184b15491b381b380b3a05384b153b160b150b1b781b451b031))).map Grid.toRows)
private def box27970_2_gram57_run0 : Option (Grid 12) := box27970_2_gram57_run0Rows.map Grid.ofRows
private theorem box27970_2_gram57_run0_eq : (box27970_2_gram55_right.bind (run row27970Orientation.signs 24 0x706260b170919781768161b097b861a860a8a0b671b4a184b15491b381b380b3a05384b153b160b150b1b781b451b031)) = box27970_2_gram57_run0 := by decide +kernel

private theorem box27970_2_gram57_run : box27970_2_gram55_right.bind (run row27970Orientation.signs 24 0x706260b170919781768161b097b861a860a8a0b671b4a184b15491b381b380b3a05384b153b160b150b1b781b451b031) = box27970_2_gram57_run0 :=
  box27970_2_gram57_run0_eq

def box27970_2_gram57 : Tree 12 := .close 24 0x706260b170919781768161b097b861a860a8a0b671b4a184b15491b381b380b3a05384b153b160b150b1b781b451b031
private theorem box27970_2_gram57_checked : box27970_2_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram57_run (by decide +kernel)

def box27970_2_gram55 : Tree 12 := .split 23 0xa8b9ba53a3b9b39898b3ba53b398a09598b3b39898b391b8b39898b381b361b38593b03163b8b39898b3b04343b1 1 11 (86682027774670) box27970_2_gram56 box27970_2_gram57
private theorem box27970_2_gram55_checked : box27970_2_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram55_run box27970_2_gram55_left_eq box27970_2_gram55_right_eq box27970_2_gram56_checked box27970_2_gram57_checked

def box27970_2_gram43 : Tree 12 := .split 2 0x75b4b451 3 11 (-63039195157743) box27970_2_gram44 box27970_2_gram55
private theorem box27970_2_gram43_checked : box27970_2_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram43_run box27970_2_gram43_left_eq box27970_2_gram43_right_eq box27970_2_gram44_checked box27970_2_gram55_checked

def box27970_2_gram33 : Tree 12 := .split 1 0xb093 1 11 (63039195157742) box27970_2_gram34 box27970_2_gram43
theorem box27970_2_gram33_checked : box27970_2_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram33_run box27970_2_gram33_left_eq box27970_2_gram33_right_eq box27970_2_gram34_checked box27970_2_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
