module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.Bounds

/-! # Gram checks for row 27785 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram12_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_4_gram40_run0 : Option (Grid 12) := box27785_4_gram40_run0Rows.map Grid.ofRows
private theorem box27785_4_gram40_run0_eq : (box27785_4_gram12_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_4_gram40_run0 := by decide +kernel

private theorem box27785_4_gram40_run : box27785_4_gram12_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_4_gram40_run0 :=
  box27785_4_gram40_run0_eq

private def box27785_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram40_run0 0 0 4 8 (-62378605490624) false).map Grid.toRows)
private def box27785_4_gram40_left : Option (Grid 12) := box27785_4_gram40_leftRows.map Grid.ofRows
private theorem box27785_4_gram40_left_eq : splitChild? row27785Orientation.signs box27785_4_gram40_run0 0 0 4 8 (-62378605490624) false = box27785_4_gram40_left := by decide +kernel

private def box27785_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram40_run0 0 0 4 8 (-62378605490624) true).map Grid.toRows)
private def box27785_4_gram40_right : Option (Grid 12) := box27785_4_gram40_rightRows.map Grid.ofRows
private theorem box27785_4_gram40_right_eq : splitChild? row27785Orientation.signs box27785_4_gram40_run0 0 0 4 8 (-62378605490624) true = box27785_4_gram40_right := by decide +kernel

private def box27785_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram40_left.bind (run row27785Orientation.signs 3 0x534143b9b384))).map Grid.toRows)
private def box27785_4_gram41_run0 : Option (Grid 12) := box27785_4_gram41_run0Rows.map Grid.ofRows
private theorem box27785_4_gram41_run0_eq : (box27785_4_gram40_left.bind (run row27785Orientation.signs 3 0x534143b9b384)) = box27785_4_gram41_run0 := by decide +kernel

private theorem box27785_4_gram41_run : box27785_4_gram40_left.bind (run row27785Orientation.signs 3 0x534143b9b384) = box27785_4_gram41_run0 :=
  box27785_4_gram41_run0_eq

private def box27785_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram41_run0 0 0 4 8 (-84615438271981) false).map Grid.toRows)
private def box27785_4_gram41_left : Option (Grid 12) := box27785_4_gram41_leftRows.map Grid.ofRows
private theorem box27785_4_gram41_left_eq : splitChild? row27785Orientation.signs box27785_4_gram41_run0 0 0 4 8 (-84615438271981) false = box27785_4_gram41_left := by decide +kernel

private def box27785_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram41_run0 0 0 4 8 (-84615438271981) true).map Grid.toRows)
private def box27785_4_gram41_right : Option (Grid 12) := box27785_4_gram41_rightRows.map Grid.ofRows
private theorem box27785_4_gram41_right_eq : splitChild? row27785Orientation.signs box27785_4_gram41_run0 0 0 4 8 (-84615438271981) true = box27785_4_gram41_right := by decide +kernel

private def box27785_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram41_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_4_gram42_run0 : Option (Grid 12) := box27785_4_gram42_run0Rows.map Grid.ofRows
private theorem box27785_4_gram42_run0_eq : (box27785_4_gram41_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_4_gram42_run0 := by decide +kernel

private theorem box27785_4_gram42_run : box27785_4_gram41_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_4_gram42_run0 :=
  box27785_4_gram42_run0_eq

def box27785_4_gram42 : Tree 12 := .close 1 0x8043
private theorem box27785_4_gram42_checked : box27785_4_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram42_run (by decide +kernel)

private def box27785_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram41_right.bind (run row27785Orientation.signs 4 0xa184a287a187a784))).map Grid.toRows)
private def box27785_4_gram43_run0 : Option (Grid 12) := box27785_4_gram43_run0Rows.map Grid.ofRows
private theorem box27785_4_gram43_run0_eq : (box27785_4_gram41_right.bind (run row27785Orientation.signs 4 0xa184a287a187a784)) = box27785_4_gram43_run0 := by decide +kernel

private theorem box27785_4_gram43_run : box27785_4_gram41_right.bind (run row27785Orientation.signs 4 0xa184a287a187a784) = box27785_4_gram43_run0 :=
  box27785_4_gram43_run0_eq

private def box27785_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram43_run0 0 0 3 4 (143863453849942) false).map Grid.toRows)
private def box27785_4_gram43_left : Option (Grid 12) := box27785_4_gram43_leftRows.map Grid.ofRows
private theorem box27785_4_gram43_left_eq : splitChild? row27785Orientation.signs box27785_4_gram43_run0 0 0 3 4 (143863453849942) false = box27785_4_gram43_left := by decide +kernel

private def box27785_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram43_run0 0 0 3 4 (143863453849942) true).map Grid.toRows)
private def box27785_4_gram43_right : Option (Grid 12) := box27785_4_gram43_rightRows.map Grid.ofRows
private theorem box27785_4_gram43_right_eq : splitChild? row27785Orientation.signs box27785_4_gram43_run0 0 0 3 4 (143863453849942) true = box27785_4_gram43_right := by decide +kernel

private def box27785_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram43_left.bind (run row27785Orientation.signs 32 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394a273a2537532b571b27132a0b490ba40213052b652a3b193b083a273a2537532b27132a02130a3b852b6b394a2735273a253b57132a0b490ba4052b6719475a352a3b193b083a273b57132a0a3b897b475a4b394b194a27354a1ba90b4903270a94071a470a47384b184a084a1938193b08398439143a04390438043a0414031))).map Grid.toRows)
private def box27785_4_gram44_run0 : Option (Grid 12) := box27785_4_gram44_run0Rows.map Grid.ofRows
private theorem box27785_4_gram44_run0_eq : (box27785_4_gram43_left.bind (run row27785Orientation.signs 32 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394a273a2537532b571b27132a0b490ba40213052b652a3b193b083a273a2537532b27132a02130a3b852b6b394a2735273a253b57132a0b490ba4052b6719475a352a3b193b083a273b57132a0a3b897b475a4b394b194a27354a1ba90b4903270a94071a470a47384b184a084a1938193b08398439143a04390438043a0414031)) = box27785_4_gram44_run0 := by decide +kernel

private def box27785_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram44_run0.bind (run row27785Orientation.signs 32 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394a273a2537532b571b27132a0b490ba40213052b652a3b193b083a273a2537532b27132a02130a3b852b6b394a2735273a253b57132a0b490ba4052b6719475a3))).map Grid.toRows)
private def box27785_4_gram44_run32 : Option (Grid 12) := box27785_4_gram44_run32Rows.map Grid.ofRows
private theorem box27785_4_gram44_run32_eq : (box27785_4_gram44_run0.bind (run row27785Orientation.signs 32 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394a273a2537532b571b27132a0b490ba40213052b652a3b193b083a273a2537532b27132a02130a3b852b6b394a2735273a253b57132a0b490ba4052b6719475a3)) = box27785_4_gram44_run32 := by decide +kernel

private def box27785_4_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram44_run32.bind (run row27785Orientation.signs 27 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394))).map Grid.toRows)
private def box27785_4_gram44_run64 : Option (Grid 12) := box27785_4_gram44_run64Rows.map Grid.ofRows
private theorem box27785_4_gram44_run64_eq : (box27785_4_gram44_run32.bind (run row27785Orientation.signs 27 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394)) = box27785_4_gram44_run64 := by decide +kernel

private theorem box27785_4_gram44_run : box27785_4_gram43_left.bind (run row27785Orientation.signs 91 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394a273a2537532b571b27132a0b490ba40213052b652a3b193b083a273a2537532b27132a02130a3b852b6b394a2735273a253b57132a0b490ba4052b6719475a352a3b193b083a273b57132a0a3b897b475a4b394b194a27354a1ba90b4903270a94071a470a47384b184a084a1938193b08398439143a04390438043a0414031) = box27785_4_gram44_run64 :=
  run_from_eq row27785Orientation.signs 32 59 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394a273a2537532b571b27132a0b490ba40213052b652a3b193b083a273a2537532b27132a02130a3b852b6b394a2735273a253b57132a0b490ba4052b6719475a352a3b193b083a273b57132a0a3b897b475a4b394b194a27354a1ba90b4903270a94071a470a47384b184a084a1938193b08398439143a04390438043a0414031 box27785_4_gram44_run0_eq (run_from_eq row27785Orientation.signs 32 27 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394a273a2537532b571b27132a0b490ba40213052b652a3b193b083a273a2537532b27132a02130a3b852b6b394a2735273a253b57132a0b490ba4052b6719475a3 box27785_4_gram44_run32_eq (box27785_4_gram44_run64_eq))

def box27785_4_gram44 : Tree 12 := .close 91 0x32b732a7b26552a3a273a25353a2b5627352b571b27152b6b175b26575a352a3b193a273a2537532b571b27132a02130a3b852b6b394a273a2537532b571b27132a0b490ba40213052b652a3b193b083a273a2537532b27132a02130a3b852b6b394a2735273a253b57132a0b490ba4052b6719475a352a3b193b083a273b57132a0a3b897b475a4b394b194a27354a1ba90b4903270a94071a470a47384b184a084a1938193b08398439143a04390438043a0414031
private theorem box27785_4_gram44_checked : box27785_4_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram44_run (by decide +kernel)

private def box27785_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram43_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_4_gram45_run0 : Option (Grid 12) := box27785_4_gram45_run0Rows.map Grid.ofRows
private theorem box27785_4_gram45_run0_eq : (box27785_4_gram43_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_4_gram45_run0 := by decide +kernel

private theorem box27785_4_gram45_run : box27785_4_gram43_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_4_gram45_run0 :=
  box27785_4_gram45_run0_eq

def box27785_4_gram45 : Tree 12 := .close 1 0x8043
private theorem box27785_4_gram45_checked : box27785_4_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram45_run (by decide +kernel)

def box27785_4_gram43 : Tree 12 := .split 4 0xa184a287a187a784 3 4 (143863453849942) box27785_4_gram44 box27785_4_gram45
private theorem box27785_4_gram43_checked : box27785_4_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram43_run box27785_4_gram43_left_eq box27785_4_gram43_right_eq box27785_4_gram44_checked box27785_4_gram45_checked

def box27785_4_gram41 : Tree 12 := .split 3 0x534143b9b384 4 8 (-84615438271981) box27785_4_gram42 box27785_4_gram43
private theorem box27785_4_gram41_checked : box27785_4_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram41_run box27785_4_gram41_left_eq box27785_4_gram41_right_eq box27785_4_gram42_checked box27785_4_gram43_checked

private def box27785_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram40_right.bind (run row27785Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27785_4_gram46_run0 : Option (Grid 12) := box27785_4_gram46_run0Rows.map Grid.ofRows
private theorem box27785_4_gram46_run0_eq : (box27785_4_gram40_right.bind (run row27785Orientation.signs 3 0xa78484a7a784)) = box27785_4_gram46_run0 := by decide +kernel

private theorem box27785_4_gram46_run : box27785_4_gram40_right.bind (run row27785Orientation.signs 3 0xa78484a7a784) = box27785_4_gram46_run0 :=
  box27785_4_gram46_run0_eq

def box27785_4_gram46 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27785_4_gram46_checked : box27785_4_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram46_run (by decide +kernel)

def box27785_4_gram40 : Tree 12 := .split 1 0x54a3 4 8 (-62378605490624) box27785_4_gram41 box27785_4_gram46
theorem box27785_4_gram40_checked : box27785_4_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram40_run box27785_4_gram40_left_eq box27785_4_gram40_right_eq box27785_4_gram41_checked box27785_4_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
