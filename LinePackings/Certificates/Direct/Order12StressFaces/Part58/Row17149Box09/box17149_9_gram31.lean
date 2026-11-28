module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.Bounds

/-! # Gram checks for row 17149 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_9_gram31_run : box17149_9_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_9_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_9_gram3_right

private def box17149_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram3_right 0 0 5 6 (146966862270340) false).map Grid.toRows)
private def box17149_9_gram31_left : Option (Grid 12) := box17149_9_gram31_leftRows.map Grid.ofRows
private theorem box17149_9_gram31_left_eq : splitChild? row17149Orientation.signs box17149_9_gram3_right 0 0 5 6 (146966862270340) false = box17149_9_gram31_left := by decide +kernel

private def box17149_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram3_right 0 0 5 6 (146966862270340) true).map Grid.toRows)
private def box17149_9_gram31_right : Option (Grid 12) := box17149_9_gram31_rightRows.map Grid.ofRows
private theorem box17149_9_gram31_right_eq : splitChild? row17149Orientation.signs box17149_9_gram3_right 0 0 5 6 (146966862270340) true = box17149_9_gram31_right := by decide +kernel

private def box17149_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram31_left.bind (run row17149Orientation.signs 2 0x50969265))).map Grid.toRows)
private def box17149_9_gram32_run0 : Option (Grid 12) := box17149_9_gram32_run0Rows.map Grid.ofRows
private theorem box17149_9_gram32_run0_eq : (box17149_9_gram31_left.bind (run row17149Orientation.signs 2 0x50969265)) = box17149_9_gram32_run0 := by decide +kernel

private theorem box17149_9_gram32_run : box17149_9_gram31_left.bind (run row17149Orientation.signs 2 0x50969265) = box17149_9_gram32_run0 :=
  box17149_9_gram32_run0_eq

private def box17149_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram32_run0 0 0 4 5 (92379220116636) false).map Grid.toRows)
private def box17149_9_gram32_left : Option (Grid 12) := box17149_9_gram32_leftRows.map Grid.ofRows
private theorem box17149_9_gram32_left_eq : splitChild? row17149Orientation.signs box17149_9_gram32_run0 0 0 4 5 (92379220116636) false = box17149_9_gram32_left := by decide +kernel

private def box17149_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram32_run0 0 0 4 5 (92379220116636) true).map Grid.toRows)
private def box17149_9_gram32_right : Option (Grid 12) := box17149_9_gram32_rightRows.map Grid.ofRows
private theorem box17149_9_gram32_right_eq : splitChild? row17149Orientation.signs box17149_9_gram32_run0 0 0 4 5 (92379220116636) true = box17149_9_gram32_right := by decide +kernel

private def box17149_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram32_left.bind (run row17149Orientation.signs 5 0x74a5a562a2949465a564))).map Grid.toRows)
private def box17149_9_gram33_run0 : Option (Grid 12) := box17149_9_gram33_run0Rows.map Grid.ofRows
private theorem box17149_9_gram33_run0_eq : (box17149_9_gram32_left.bind (run row17149Orientation.signs 5 0x74a5a562a2949465a564)) = box17149_9_gram33_run0 := by decide +kernel

private theorem box17149_9_gram33_run : box17149_9_gram32_left.bind (run row17149Orientation.signs 5 0x74a5a562a2949465a564) = box17149_9_gram33_run0 :=
  box17149_9_gram33_run0_eq

private def box17149_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram33_run0 0 0 5 6 (134198776668791) false).map Grid.toRows)
private def box17149_9_gram33_left : Option (Grid 12) := box17149_9_gram33_leftRows.map Grid.ofRows
private theorem box17149_9_gram33_left_eq : splitChild? row17149Orientation.signs box17149_9_gram33_run0 0 0 5 6 (134198776668791) false = box17149_9_gram33_left := by decide +kernel

private def box17149_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram33_run0 0 0 5 6 (134198776668791) true).map Grid.toRows)
private def box17149_9_gram33_right : Option (Grid 12) := box17149_9_gram33_rightRows.map Grid.ofRows
private theorem box17149_9_gram33_right_eq : splitChild? row17149Orientation.signs box17149_9_gram33_run0 0 0 5 6 (134198776668791) true = box17149_9_gram33_right := by decide +kernel

private def box17149_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram33_left.bind (run row17149Orientation.signs 32 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364974340319460431040727562734240314310507674a576a4a0724072a562756240314310429674a576a4a29432744072a562756297427342403194606340431074a576a4a2944072a562403194604310429674a5a2944072a562403194604310429674a5a2944072a5623290946074a642965096a29594659265706576a47652))).map Grid.toRows)
private def box17149_9_gram34_run0 : Option (Grid 12) := box17149_9_gram34_run0Rows.map Grid.ofRows
private theorem box17149_9_gram34_run0_eq : (box17149_9_gram33_left.bind (run row17149Orientation.signs 32 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364974340319460431040727562734240314310507674a576a4a0724072a562756240314310429674a576a4a29432744072a562756297427342403194606340431074a576a4a2944072a562403194604310429674a5a2944072a562403194604310429674a5a2944072a5623290946074a642965096a29594659265706576a47652)) = box17149_9_gram34_run0 := by decide +kernel

private def box17149_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram34_run0.bind (run row17149Orientation.signs 32 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364974340319460431040727562734240314310507674a576a4a0724072a562756240314310429674a576a4a29432744072a5627562974273424031946063404310))).map Grid.toRows)
private def box17149_9_gram34_run32 : Option (Grid 12) := box17149_9_gram34_run32Rows.map Grid.ofRows
private theorem box17149_9_gram34_run32_eq : (box17149_9_gram34_run0.bind (run row17149Orientation.signs 32 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364974340319460431040727562734240314310507674a576a4a0724072a562756240314310429674a576a4a29432744072a5627562974273424031946063404310)) = box17149_9_gram34_run32 := by decide +kernel

private def box17149_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram34_run32.bind (run row17149Orientation.signs 29 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364))).map Grid.toRows)
private def box17149_9_gram34_run64 : Option (Grid 12) := box17149_9_gram34_run64Rows.map Grid.ofRows
private theorem box17149_9_gram34_run64_eq : (box17149_9_gram34_run32.bind (run row17149Orientation.signs 29 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364)) = box17149_9_gram34_run64 := by decide +kernel

private theorem box17149_9_gram34_run : box17149_9_gram33_left.bind (run row17149Orientation.signs 93 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364974340319460431040727562734240314310507674a576a4a0724072a562756240314310429674a576a4a29432744072a562756297427342403194606340431074a576a4a2944072a562403194604310429674a5a2944072a562403194604310429674a5a2944072a5623290946074a642965096a29594659265706576a47652) = box17149_9_gram34_run64 :=
  run_from_eq row17149Orientation.signs 32 61 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364974340319460431040727562734240314310507674a576a4a0724072a562756240314310429674a576a4a29432744072a562756297427342403194606340431074a576a4a2944072a562403194604310429674a5a2944072a562403194604310429674a5a2944072a5623290946074a642965096a29594659265706576a47652 box17149_9_gram34_run0_eq (run_from_eq row17149Orientation.signs 32 29 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364974340319460431040727562734240314310507674a576a4a0724072a562756240314310429674a576a4a29432744072a5627562974273424031946063404310 box17149_9_gram34_run32_eq (box17149_9_gram34_run64_eq))

private def box17149_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram34_run64 0 0 4 5 (80868917907515) false).map Grid.toRows)
private def box17149_9_gram34_left : Option (Grid 12) := box17149_9_gram34_leftRows.map Grid.ofRows
private theorem box17149_9_gram34_left_eq : splitChild? row17149Orientation.signs box17149_9_gram34_run64 0 0 4 5 (80868917907515) false = box17149_9_gram34_left := by decide +kernel

private def box17149_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram34_run64 0 0 4 5 (80868917907515) true).map Grid.toRows)
private def box17149_9_gram34_right : Option (Grid 12) := box17149_9_gram34_rightRows.map Grid.ofRows
private theorem box17149_9_gram34_right_eq : splitChild? row17149Orientation.signs box17149_9_gram34_run64 0 0 4 5 (80868917907515) true = box17149_9_gram34_right := by decide +kernel

private def box17149_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram34_left.bind (run row17149Orientation.signs 3 0x30a1a031a130))).map Grid.toRows)
private def box17149_9_gram35_run0 : Option (Grid 12) := box17149_9_gram35_run0Rows.map Grid.ofRows
private theorem box17149_9_gram35_run0_eq : (box17149_9_gram34_left.bind (run row17149Orientation.signs 3 0x30a1a031a130)) = box17149_9_gram35_run0 := by decide +kernel

private theorem box17149_9_gram35_run : box17149_9_gram34_left.bind (run row17149Orientation.signs 3 0x30a1a031a130) = box17149_9_gram35_run0 :=
  box17149_9_gram35_run0_eq

def box17149_9_gram35 : Tree 12 := .close 3 0x30a1a031a130
private theorem box17149_9_gram35_checked : box17149_9_gram35.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box17149_9_gram35_run (by decide +kernel)

private def box17149_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram34_right.bind (run row17149Orientation.signs 3 0x30a1a031a130))).map Grid.toRows)
private def box17149_9_gram36_run0 : Option (Grid 12) := box17149_9_gram36_run0Rows.map Grid.ofRows
private theorem box17149_9_gram36_run0_eq : (box17149_9_gram34_right.bind (run row17149Orientation.signs 3 0x30a1a031a130)) = box17149_9_gram36_run0 := by decide +kernel

private theorem box17149_9_gram36_run : box17149_9_gram34_right.bind (run row17149Orientation.signs 3 0x30a1a031a130) = box17149_9_gram36_run0 :=
  box17149_9_gram36_run0_eq

def box17149_9_gram36 : Tree 12 := .close 3 0x30a1a031a130
private theorem box17149_9_gram36_checked : box17149_9_gram36.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram36_run (by decide +kernel)

def box17149_9_gram34 : Tree 12 := .split 93 0xa387a82121404287843282712140713071a55142704240317130431051a974a540727562403191a04310a097429674a59765706576a4a094a364974340319460431040727562734240314310507674a576a4a0724072a562756240314310429674a576a4a29432744072a562756297427342403194606340431074a576a4a2944072a562403194604310429674a5a2944072a562403194604310429674a5a2944072a5623290946074a642965096a29594659265706576a47652 4 5 (80868917907515) box17149_9_gram35 box17149_9_gram36
private theorem box17149_9_gram34_checked : box17149_9_gram34.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram34_run box17149_9_gram34_left_eq box17149_9_gram34_right_eq box17149_9_gram35_checked box17149_9_gram36_checked

private def box17149_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram33_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_9_gram37_run0 : Option (Grid 12) := box17149_9_gram37_run0Rows.map Grid.ofRows
private theorem box17149_9_gram37_run0_eq : (box17149_9_gram33_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_9_gram37_run0 := by decide +kernel

private theorem box17149_9_gram37_run : box17149_9_gram33_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_9_gram37_run0 :=
  box17149_9_gram37_run0_eq

def box17149_9_gram37 : Tree 12 := .close 1 0x6054
private theorem box17149_9_gram37_checked : box17149_9_gram37.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram37_run (by decide +kernel)

def box17149_9_gram33 : Tree 12 := .split 5 0x74a5a562a2949465a564 5 6 (134198776668791) box17149_9_gram34 box17149_9_gram37
private theorem box17149_9_gram33_checked : box17149_9_gram33.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram33_run box17149_9_gram33_left_eq box17149_9_gram33_right_eq box17149_9_gram34_checked box17149_9_gram37_checked

private def box17149_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram32_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_9_gram38_run0 : Option (Grid 12) := box17149_9_gram38_run0Rows.map Grid.ofRows
private theorem box17149_9_gram38_run0_eq : (box17149_9_gram32_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_9_gram38_run0 := by decide +kernel

private theorem box17149_9_gram38_run : box17149_9_gram32_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_9_gram38_run0 :=
  box17149_9_gram38_run0_eq

def box17149_9_gram38 : Tree 12 := .close 1 0x6054
private theorem box17149_9_gram38_checked : box17149_9_gram38.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram38_run (by decide +kernel)

def box17149_9_gram32 : Tree 12 := .split 2 0x50969265 4 5 (92379220116636) box17149_9_gram33 box17149_9_gram38
private theorem box17149_9_gram32_checked : box17149_9_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram32_run box17149_9_gram32_left_eq box17149_9_gram32_right_eq box17149_9_gram33_checked box17149_9_gram38_checked

private def box17149_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram31_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_9_gram39_run0 : Option (Grid 12) := box17149_9_gram39_run0Rows.map Grid.ofRows
private theorem box17149_9_gram39_run0_eq : (box17149_9_gram31_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_9_gram39_run0 := by decide +kernel

private theorem box17149_9_gram39_run : box17149_9_gram31_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_9_gram39_run0 :=
  box17149_9_gram39_run0_eq

def box17149_9_gram39 : Tree 12 := .close 1 0x6054
private theorem box17149_9_gram39_checked : box17149_9_gram39.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram39_run (by decide +kernel)

def box17149_9_gram31 : Tree 12 := .split 0 0x0 5 6 (146966862270340) box17149_9_gram32 box17149_9_gram39
theorem box17149_9_gram31_checked : box17149_9_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_9_gram31_run box17149_9_gram31_left_eq box17149_9_gram31_right_eq box17149_9_gram32_checked box17149_9_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
